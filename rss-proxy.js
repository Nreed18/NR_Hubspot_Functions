'use strict';

/**
 * rss-proxy.js — HubSpot developer-platform serverless function (2026.03).
 *
 * Public GET endpoint: /hs/serverless/api/rss-proxy?feedUrl=...&limit=...
 * Fetches an arbitrary podcast RSS feed server-side (bypasses browser CORS),
 * parses it, and returns { episodes, count } for the podcast-player client.
 *
 * 2026.03 contract notes:
 *  - Handler is `exports.main = async (context) => result` (single arg, returns).
 *  - Query params come from `context.query`. HubSpot's scalar-vs-array behaviour
 *    for query values is [UNRESOLVED at build time] so we read them
 *    array-tolerantly (accept both `"x"` and `["x"]`).
 *  - We keep returning `{ statusCode, headers, body }` (assumed to control HTTP
 *    status + custom headers). VERIFY at deploy-time smoke test.
 *  - Outbound HTTP uses node core `https`/`http` (+ `zlib`). If the runtime
 *    rejects these requires, the contingency is `hubspot.fetch` (NOT done here).
 */

const https = require('https');
const http = require('http');
const zlib = require('zlib');

// DNS resolution for SSRF hardening (resolve -> validate-all -> pin).
// `require('dns')` is a node core module; the 2026.03 runtime *should* permit
// it (same class as https/http/zlib, see D2). If it is rejected as an unknown
// require (R8-class), we fall back to literal-only validation (existing
// behavior) and warn ONCE — we never break feed fetching over a missing dns.
let dnsLookup = null;
try {
  // dns.promises.lookup(host, { all: true }) -> [{ address, family }, ...]
  dnsLookup = require('dns').promises.lookup;
} catch {
  dnsLookup = null;
}
let _dnsUnavailableWarned = false;
function warnDnsUnavailableOnce() {
  if (_dnsUnavailableWarned) return;
  _dnsUnavailableWarned = true;
  // eslint-disable-next-line no-console
  console.warn(
    'RSS Proxy: require("dns") unavailable in this runtime; falling back to ' +
      'literal-only SSRF validation (DNS-rebinding not mitigated this request).'
  );
}

// In-handler upstream timeout, kept well under the 15s platform limit so a
// slow/hung upstream returns a clean 5xx instead of being killed by the platform.
const UPSTREAM_TIMEOUT_MS = 12000;
const MAX_REDIRECTS = 5;

// This endpoint is unauthenticated and fetches caller-supplied URLs, so it is
// reachable as a bandwidth and CPU relay. The SSRF guard stops it reaching
// internal hosts; these caps stop a single request consuming unbounded memory
// via a huge feed or a compression bomb. Real podcast feeds are well under 1 MB.
const MAX_COMPRESSED_BYTES = 3 * 1024 * 1024; // on the wire, pre-inflate
const MAX_DECOMPRESSED_BYTES = 10 * 1024 * 1024; // after gzip/deflate

// ---------------------------------------------------------------------------
// Feed registry (KI-7).
//
// This endpoint used to fetch ANY URL a caller supplied, which made it usable
// as an open bandwidth/CPU relay by anyone who found it. The SSRF guard stopped
// it reaching internal hosts, and the size caps bound a single request, but
// neither stopped it proxying arbitrary public URLs.
//
// The site already has a server-side registry of legitimate feeds: the HubDB
// table behind podcast-player.module (`hubdb_table_row(149300293, ...)` in
// module.html). Resolving against that table means only feeds an editor has
// actually configured can be fetched, and editors can keep adding podcasts
// without a code change - which a hardcoded host allowlist would not allow
// (the 23 rows currently span 18 distinct hosts).
//
// The reserved PRIVATE_APP_ACCESS_TOKEN is only injected once the app is
// INSTALLED in the account; it is absent otherwise, regardless of the `hubdb`
// scope. Verified on a throwaway app before touching this one.
// ---------------------------------------------------------------------------
const PODCAST_TABLE_ID = '149300293';
const REGISTRY_TTL_MS = 5 * 60 * 1000;
const REGISTRY_TIMEOUT_MS = 5000;
const FEED_COLUMNS = ['podcast_rss_feed', 'comment_rss_feed'];
const REGISTRY_PAGE_SIZE = 500;
const REGISTRY_MAX_PAGES = 20; // 10k rows; guards against a bad paging cursor
const FORCED_REFRESH_COOLDOWN_MS = 30 * 1000;

let lastForcedRefreshAt = 0;
// Concurrent invocations in one warm container would otherwise each issue their
// own HubDB request. On a cold burst that turns N public requests into N API
// calls, which is an amplifier against the account's quota. Callers share one
// in-flight load instead.
let registryLoadPromise = null;
// Remember a failed lookup briefly so a burst during a HubDB outage does not
// retry on every single request.
let registryErrorUntil = 0;
const REGISTRY_ERROR_COOLDOWN_MS = 10 * 1000;
const DEFAULT_EPISODE_LIMIT = 10;
const MAX_EPISODE_LIMIT = 100;

let registryCache = null; // { urls: Set, byRowId: Map, fetchedAt: number }

// Build-time snapshot of the registry, used ONLY when HubDB is unreachable and
// the runtime cache is cold. Without it, losing HubDB (an outage, or the app
// being uninstalled and the token disappearing) would take the podcast player
// down entirely — the registry lookup turned an external dependency into a hard
// one. The snapshot keeps the endpoint closed to unconfigured URLs while staying
// available. It holds URLs only, so a podcastId cannot be resolved from it.
let snapshotUrls = null;
try {
  const snapshot = require('./feed-registry-snapshot.json');
  snapshotUrls = new Set((snapshot && snapshot.urls) || []);
} catch (e) {
  snapshotUrls = new Set();
}

function normalizeFeedUrl(raw) {
  if (!raw) return null;
  try {
    const u = new URL(String(raw).trim());
    u.hash = '';
    return u.href;
  } catch (e) {
    return null;
  }
}

async function loadRegistry({ force = false } = {}) {
  const fresh = registryCache && Date.now() - registryCache.fetchedAt < REGISTRY_TTL_MS;
  if (fresh && !force) return registryCache;

  // Share one in-flight request across concurrent callers.
  if (registryLoadPromise) return registryLoadPromise;

  if (!force && Date.now() < registryErrorUntil) {
    const err = new Error('Feed registry lookup recently failed');
    err.registryUnavailable = true;
    throw err;
  }

  registryLoadPromise = fetchRegistry().finally(() => {
    registryLoadPromise = null;
  });
  try {
    return await registryLoadPromise;
  } catch (e) {
    registryErrorUntil = Date.now() + REGISTRY_ERROR_COOLDOWN_MS;
    throw e;
  }
}

async function fetchRegistry() {
  const token = process.env.PRIVATE_APP_ACCESS_TOKEN;
  if (!token) {
    const err = new Error('Feed registry unavailable: no access token');
    err.registryUnavailable = true;
    throw err;
  }

  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), REGISTRY_TIMEOUT_MS);
  try {
    const urls = new Set();
    const byRowId = new Map();
    // HubDB paginates. Reading only the first page would silently drop feeds
    // past the page size, and a dropped feed looks exactly like an unconfigured
    // one: a 403 on a podcast that is in fact configured. Follow paging.next
    // until exhausted, with a hard page cap so a malformed cursor cannot loop.
    let after = null;
    let pages = 0;
    do {
      const url = new URL(
        `https://api.hubapi.com/cms/v3/hubdb/tables/${PODCAST_TABLE_ID}/rows`
      );
      url.searchParams.set('limit', String(REGISTRY_PAGE_SIZE));
      if (after) url.searchParams.set('after', after);

      const res = await fetch(url.href, {
        headers: { Authorization: `Bearer ${token}` },
        signal: controller.signal,
      });
      if (!res.ok) {
        const err = new Error(`Feed registry lookup failed: HTTP ${res.status}`);
        err.registryUnavailable = true;
        throw err;
      }
      const body = await res.json();
      for (const row of body.results || []) {
        const values = row.values || {};
        const forRow = [];
        for (const col of FEED_COLUMNS) {
          const norm = normalizeFeedUrl(values[col]);
          if (norm) {
            urls.add(norm);
            forRow.push(norm);
          }
        }
        if (row.id != null && forRow.length) byRowId.set(String(row.id), forRow[0]);
      }
      after = (body.paging && body.paging.next && body.paging.next.after) || null;
      pages += 1;
    } while (after && pages < REGISTRY_MAX_PAGES);

    // Publish the new registry only once it is fully built. Assigning
    // incrementally, or clearing the cache before fetching, would let a
    // concurrent invocation in the same warm container observe a partial or
    // empty registry and wrongly refuse a configured feed.
    registryCache = { urls, byRowId, fetchedAt: Date.now() };
    return registryCache;
  } finally {
    clearTimeout(timer);
  }
}

/**
 * Resolve the feed to fetch. `podcastId` (a HubDB row id) is preferred and is
 * what the module already renders as data-podcast-id. A `feedUrl` is accepted
 * only when it appears in the registry, so the previously published client
 * keeps working without leaving the proxy open.
 *
 * If HubDB cannot be reached we fail CLOSED, falling back to a stale cache when
 * one exists. Failing open would reinstate exactly the hole this closes.
 */
async function resolveFeedUrl(podcastId, requestedUrl) {
  const norm = normalizeFeedUrl(requestedUrl);
  let registry = null;
  let registryError = null;

  try {
    registry = await loadRegistry();
  } catch (e) {
    registryError = e;
    if (registryCache) {
      console.warn('Feed registry refresh failed, using stale cache:', e.message);
      registry = registryCache;
    }
  }

  if (registry) {
    if (podcastId) {
      const fromRow = registry.byRowId.get(String(podcastId));
      if (fromRow) return fromRow;
    } else if (norm && registry.urls.has(norm)) {
      return norm;
    }

    // A miss against a CACHED registry may just mean an editor added the
    // podcast within the TTL. Force one refresh before refusing, so a new feed
    // works immediately instead of after up to five minutes.
    // Rate-limit this. Without a cooldown every miss triggers a HubDB call, so
    // spamming unconfigured URLs turns this endpoint into an amplifier against
    // the account's API quota — and the resulting rate-limiting would 503
    // legitimate traffic. One forced refresh per cooldown window is enough to
    // pick up a newly added podcast promptly.
    const cooldownPassed = Date.now() - lastForcedRefreshAt > FORCED_REFRESH_COOLDOWN_MS;
    if (cooldownPassed) {
      lastForcedRefreshAt = Date.now();
      try {
        const fresh = await loadRegistry({ force: true });
        if (podcastId) {
          const fromRow = fresh.byRowId.get(String(podcastId));
          if (fromRow) return fromRow;
        } else if (norm && fresh.urls.has(norm)) {
          return norm;
        }
      } catch (e) {
        console.warn('Forced registry refresh failed:', e.message);
      }
    }
  }

  // Last resort: the committed snapshot — but ONLY when the live registry could
  // not be read at all. Consulting it after a SUCCESSFUL lookup would mean a
  // feed an editor deleted from HubDB stayed fetchable until someone
  // regenerated the file, silently defeating revocation. The snapshot exists to
  // survive an outage, not to extend authorization.
  if (!registry && registryError && norm && snapshotUrls && snapshotUrls.has(norm)) {
    console.warn('Serving from the build-time registry snapshot:', registryError.message);
    return norm;
  }

  if (!registry && registryError) {
    throw registryError;
  }

  const err = new Error(
    podcastId ? 'Unknown podcast id' : 'Requested feed is not in the registry'
  );
  err.notInRegistry = true;
  throw err;
}

function tooLarge() {
  const err = new Error('Upstream response exceeded the size limit');
  err.tooLarge = true;
  return err;
}

/**
 * Reject private/loopback/metadata IPv4 literals (also reused for IPv4-mapped
 * IPv6 and for resolved A-record addresses). Module scope so both the sync
 * literal guard and the async resolved-address guard share one source of truth.
 */
function isPrivateIpv4(addr) {
  const m = addr.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
  if (!m) return false;
  const o = m.slice(1).map((n) => parseInt(n, 10));
  if (o.some((n) => n > 255)) return true; // malformed octet -> treat as unsafe
  const [a, b, c] = o;
  if (a === 127) return true; // loopback
  if (a === 100 && b >= 64 && b <= 127) return true; // 100.64.0.0/10 CGNAT
  if (a === 198 && (b === 18 || b === 19)) return true; // 198.18.0.0/15 benchmarking
  if (a === 192 && b === 0 && c === 0) return true; // 192.0.0.0/24 IETF protocol
  if (a === 192 && b === 0 && c === 2) return true; // TEST-NET-1
  if (a === 198 && b === 51 && c === 100) return true; // TEST-NET-2
  if (a === 203 && b === 0 && c === 113) return true; // TEST-NET-3
  if (a >= 224) return true; // multicast/reserved/broadcast (224.0.0.0/3)
  if (a === 10) return true; // private 10.0.0.0/8
  if (a === 0) return true; // "this" network 0.0.0.0/8
  if (a === 169 && b === 254) return true; // link-local + cloud metadata 169.254.169.254
  if (a === 172 && b >= 16 && b <= 31) return true; // private 172.16.0.0/12
  if (a === 192 && b === 168) return true; // private 192.168.0.0/16
  return false;
}

// Decode the trailing 32 bits of an IPv4-mapped/IPv4-embedded IPv6 host to a
// dotted-quad string, or return null if the host has no embedded IPv4.
// Handles both forms WHATWG `URL` may produce:
//  - dotted tail   `::ffff:127.0.0.1`        -> "127.0.0.1"
//  - hex tail       `::ffff:7f00:1`           -> "127.0.0.1"
//  - hex, 2 groups  `::ffff:a9fe:a9fe`        -> "169.254.169.254"
// Only the `::`/`::ffff:` IPv4-mapped & IPv4-compatible prefixes are decoded.
function embeddedMappedIpv4(h) {
  // Already a dotted quad embedded in the host (rare post-normalization).
  const dotted = h.match(/(\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3})$/);
  if (dotted) return dotted[1];

  // IPv4-mapped (::ffff:H:H) or IPv4-compatible (::H:H) with a HEX tail.
  // Require a leading "::" so we only touch the compressed-zero forms that
  // carry an embedded v4; a full 8-group address is not treated as mapped.
  let m = h.match(/^::ffff:([0-9a-f]{1,4}):([0-9a-f]{1,4})$/);
  if (!m) {
    m = h.match(/^::([0-9a-f]{1,4}):([0-9a-f]{1,4})$/);
  }
  if (!m) return null;

  const high = parseInt(m[1], 16);
  const low = parseInt(m[2], 16);
  if (!Number.isFinite(high) || !Number.isFinite(low)) return null;
  return [
    (high >> 8) & 0xff,
    high & 0xff,
    (low >> 8) & 0xff,
    low & 0xff,
  ].join('.');
}

/**
 * Unified private-address check for a RESOLVED address string (from
 * dns.lookup). Handles BOTH IPv4 and IPv6 resolved forms:
 *  - empty/unknown        -> unsafe (true)
 *  - IPv4 string          -> isPrivateIpv4
 *  - IPv4-mapped ::ffff:*  -> decode + IPv4 check
 *  - loopback ::1          -> unsafe
 *  - unspecified ::        -> unsafe
 *  - link-local fe80::/10  -> unsafe (fe8/fe9/fea/feb prefixes)
 *  - ULA fc00::/7          -> unsafe (fc/fd prefixes)
 * Returns true when the address is private/internal (must NOT be fetched).
 */
function isPrivateIp(addr) {
  if (!addr || typeof addr !== 'string') return true; // unknown -> unsafe
  let host = addr.toLowerCase();
  if (host.startsWith('[') && host.endsWith(']')) {
    host = host.slice(1, -1);
  }
  const zoneIdx = host.indexOf('%');
  if (zoneIdx !== -1) host = host.slice(0, zoneIdx);

  if (host.includes(':')) {
    // IPv6 resolved address.
    if (host === '::' || host === '::1' || host === '0:0:0:0:0:0:0:0' || host === '0:0:0:0:0:0:0:1') {
      return true;
    }
    if (host.startsWith('fe8') || host.startsWith('fe9') || host.startsWith('fea') ||
        host.startsWith('feb') || host.startsWith('fc') || host.startsWith('fd')) {
      return true;
    }
    const embeddedV4 = embeddedMappedIpv4(host);
    if (embeddedV4 && isPrivateIpv4(embeddedV4)) return true;
    return false; // public IPv6
  }

  // IPv4 resolved address.
  return isPrivateIpv4(host);
}

/**
 * Resolve `host` and validate EVERY returned address. Closes DNS-rebinding /
 * TOCTOU by returning the concrete validated address list so the caller can
 * PIN the socket to a checked IP.
 *  - dns unavailable (require rejected) -> returns null ("skipped"); caller
 *    falls back to the default lookup (literal-only guard already ran).
 *  - any resolved address is private/internal -> throw (reject the fetch).
 *  - otherwise -> resolved address list [{ address, family }, ...].
 */
async function resolvePublicAddresses(host) {
  if (!dnsLookup) {
    warnDnsUnavailableOnce();
    return null; // signal: skipped, use default lookup
  }
  const addrs = await dnsLookup(host, { all: true });
  const list = Array.isArray(addrs) ? addrs : [addrs];
  if (!list.length) {
    throw new Error('DNS resolution returned no addresses');
  }
  for (const a of list) {
    if (isPrivateIp(a && a.address)) {
      // Tagged so the handler maps it to a 4xx client error (disallowed input),
      // consistent with the sync literal guard — not an upstream 5xx.
      const err = new Error('Resolved to a disallowed internal address');
      err.ssrfBlocked = true;
      throw err;
    }
  }
  return list;
}

/**
 * Read a query value array-tolerantly: returns the first element of an array,
 * the value itself if scalar, or undefined.
 */
function firstParam(value) {
  if (Array.isArray(value)) return value.length ? value[0] : undefined;
  return value;
}

/**
 * SSRF guard. Reject anything that is not a public http(s) URL.
 * - Only http: / https: schemes (blocks file:, gopher:, ftp:, data:, etc.).
 * - Blocks link-local, loopback, private, and cloud-metadata hosts.
 * Returns true when the URL is safe to fetch.
 */
function isSafePublicUrl(rawUrl) {
  let parsed;
  try {
    parsed = new URL(rawUrl);
  } catch {
    return false;
  }

  if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') {
    return false;
  }

  // Normalize the host BEFORE any internal-address check:
  //  - lowercase (IPv6 hex / scheme-insensitive comparisons),
  //  - strip the surrounding brackets that `URL.hostname` keeps for IPv6
  //    literals (`new URL('http://[::1]/x').hostname` === '[::1]'). Without
  //    this, every IPv6 string check below silently misses (SSRF bypass).
  let host = parsed.hostname.toLowerCase();
  if (host.startsWith('[') && host.endsWith(']')) {
    host = host.slice(1, -1);
  }
  // Drop any IPv6 zone-id suffix (e.g. `fe80::1%eth0`) before matching.
  const zoneIdx = host.indexOf('%');
  if (zoneIdx !== -1) {
    host = host.slice(0, zoneIdx);
  }

  // Reject obvious internal names.
  if (host === 'localhost' || host.endsWith('.localhost') || host === '' || host.endsWith('.local')) {
    return false;
  }

  // IPv6 literal checks (brackets already stripped above).
  if (host.includes(':')) {
    // Unspecified (::) and loopback (::1).
    if (host === '::' || host === '::1' || host === '0:0:0:0:0:0:0:0' || host === '0:0:0:0:0:0:0:1') {
      return false;
    }
    // Link-local fe80::/10 and unique-local fc00::/7 (fc/fd prefixes).
    if (host.startsWith('fe80:') || host.startsWith('fe8') || host.startsWith('fe9') ||
        host.startsWith('fea') || host.startsWith('feb') ||
        host.startsWith('fc') || host.startsWith('fd')) {
      return false;
    }
    // IPv4-mapped / IPv4-compatible IPv6.
    // WHATWG `URL` normalizes the embedded IPv4 to HEX at parse time, e.g.
    // `[::ffff:127.0.0.1]` and `[0:0:0:0:0:ffff:127.0.0.1]` BOTH become
    // `[::ffff:7f00:1]`. So a trailing dotted-quad almost never survives to
    // runtime — decode the trailing 32 bits (whatever form) to a dotted quad
    // and apply the IPv4 ruleset. Covers `::ffff:7f00:1` (loopback) and
    // `::ffff:a9fe:a9fe` (169.254.169.254 cloud-metadata).
    const embeddedV4 = embeddedMappedIpv4(host);
    if (embeddedV4 && isPrivateIpv4(embeddedV4)) {
      return false;
    }
    return true;
  }

  // IPv4 literal checks (link-local, loopback, private ranges, metadata).
  if (isPrivateIpv4(host)) {
    return false;
  }

  return true;
}

exports.main = async (context = {}) => {
  try {
    // Verified against the live 2026.03 runtime on 2026-08-28: a public app
    // function receives query parameters on `context.params`, with ARRAY values
    // (`{ feedUrl: ["https://..."] }`) — the same shape 2025.1 used. The
    // published reference documents `context.query`, but no such key exists on
    // the real context object, so reading it silently yields no parameters and
    // every request 400s. `context.query` is kept only as a forward-compatible
    // fallback in case a later platform version introduces it. `firstParam`
    // tolerates both the array and scalar forms.
    const query = context.params || context.query || {};
    const requestedUrl = firstParam(query.feedUrl);
    const podcastId = firstParam(query.podcastId);
    const rawLimit = firstParam(query.limit);
    const parsedLimit = rawLimit != null ? parseInt(rawLimit, 10) : NaN;
    // Clamp. This is a public endpoint, so an unbounded caller-supplied limit
    // lets someone force parsing and serialising every item of a large feed
    // (?limit=2147483647) to burn CPU and inflate the response.
    const limit =
      Number.isFinite(parsedLimit) && parsedLimit > 0
        ? Math.min(parsedLimit, MAX_EPISODE_LIMIT)
        : DEFAULT_EPISODE_LIMIT;

    if (!requestedUrl && !podcastId) {
      return jsonResult(400, { error: 'Missing required parameter: feedUrl' });
    }

    // Resolve against the HubDB registry FIRST. Only feeds an editor has
    // configured are fetchable, so this is no longer an open proxy.
    const feedUrl = await resolveFeedUrl(podcastId, requestedUrl);

    // SSRF guard still runs. The registry is editor-controlled data, not a
    // trust boundary: a mistyped or hostile row must not reach internal hosts.
    if (!isSafePublicUrl(feedUrl)) {
      return jsonResult(400, { error: 'Invalid or disallowed feedUrl' });
    }

    // Pass the limit down so the fetch can stop once it has enough items.
    // Large archive feeds (Revive Our Hearts) exceed the size caps in full,
    // but the newest N items sit at the top of the file.
    const rssContent = await fetchRssFeed(feedUrl, 0, limit);
    const parsed = parseRssFeed(rssContent, limit);

    return {
      statusCode: 200,
      headers: {
        'Content-Type': 'application/json',
        'Cache-Control': 'public, max-age=300', // Cache for 5 minutes
      },
      body: parsed,
    };
  } catch (error) {
    // Log full detail server-side ONLY; never leak stack/path to the client.
    console.error('RSS Proxy Error:', error && error.message ? error.message : error);
    // SSRF rejections (host resolved/redirected to an internal address) are
    // disallowed-input errors -> 4xx, consistent with the sync literal guard.
    if (error && error.ssrfBlocked) {
      return jsonResult(400, { error: 'Invalid or disallowed feedUrl' });
    }
    // Oversized upstream bodies are a property of the requested feed, not a
    // proxy failure, so report them distinctly rather than as a generic 502.
    if (error && error.tooLarge) {
      return jsonResult(413, { error: 'Feed exceeds the maximum supported size' });
    }
    // Not a configured feed -> refuse. This is the check that stops the endpoint
    // being used as a general-purpose relay.
    if (error && error.notInRegistry) {
      return jsonResult(403, { error: 'Requested feed is not configured' });
    }
    // Registry unreachable and no cache: fail closed rather than fall back to
    // fetching whatever was asked for.
    if (error && error.registryUnavailable) {
      return jsonResult(503, { error: 'Feed registry temporarily unavailable' });
    }
    return jsonResult(502, { error: 'Failed to fetch or parse RSS feed' });
  }
};

function jsonResult(statusCode, body) {
  return {
    statusCode,
    headers: { 'Content-Type': 'application/json' },
    body,
  };
}

/**
 * Fetch the feed with full SSRF hardening, per hop:
 *  (a) redirect-count cap;
 *  (b) sync literal guard (isSafePublicUrl);
 *  (c) async resolve-and-validate-ALL resolved addresses (DNS rebinding);
 *  (d) dispatch the request PINNING the socket to the validated address
 *      (closes the TOCTOU between the check and the connect);
 *  (e) on 3xx, recurse into fetchRssFeed(location, n+1) which re-runs (a)-(d)
 *      — every redirect target is re-resolved, re-validated, and re-pinned.
 */
async function fetchRssFeed(url, redirectCount = 0, maxItems = 0) {
  if (redirectCount > MAX_REDIRECTS) {
    throw new Error('Too many redirects');
  }

  // (b) Re-validate every hop (redirect targets are also attacker-influenced).
  if (!isSafePublicUrl(url)) {
    const err = new Error('Redirect to a disallowed URL');
    err.ssrfBlocked = true;
    throw err;
  }

  const parsedUrl = new URL(url);

  // (c) Resolve the hostname and reject if ANY resolved address is internal.
  // `addrs` is null only when require('dns') was unavailable (fallback path),
  // in which case we keep the default lookup (literal guard already ran).
  let host = parsedUrl.hostname;
  if (host.startsWith('[') && host.endsWith(']')) {
    host = host.slice(1, -1); // unbracket IPv6 literal for dns.lookup
  }
  const addrs = await resolvePublicAddresses(host);

  return dispatchRequest(parsedUrl, addrs, redirectCount, maxItems);
}

/**
 * Promise-returning request core. Pins the connection to the pre-validated
 * resolved address (`addrs[0]`) via the `lookup` option so the socket connects
 * to the IP we checked — a DNS rebind between check and connect cannot redirect
 * it. `hostname` stays the real host so the Host header + TLS SNI/cert
 * validation continue to use the true hostname. When `addrs` is null (dns
 * unavailable) the default lookup is used (graceful fallback).
 */
function dispatchRequest(parsedUrl, addrs, redirectCount, maxItems = 0) {
  return new Promise((resolve, reject) => {
    const requester = parsedUrl.protocol === 'https:' ? https : http;

    const options = {
      hostname: parsedUrl.hostname,
      port: parsedUrl.port || (parsedUrl.protocol === 'https:' ? 443 : 80),
      path: parsedUrl.pathname + parsedUrl.search,
      method: 'GET',
      headers: {
        // Browser-like User-Agent is required by some feed providers (e.g. FeedBurner).
        'User-Agent': 'Mozilla/5.0 (compatible; FamilyRadioPodcast/1.0)',
        'Accept': 'application/rss+xml, application/xml, text/xml, */*',
        'Accept-Encoding': 'gzip, deflate',
      },
    };

    // PIN the validated IP. The socket connects to the exact address we checked,
    // closing the DNS-rebinding TOCTOU window.
    if (addrs && addrs.length) {
      const pinned = addrs[0];
      // Node >=20 turns on autoSelectFamily (Happy Eyeballs), which calls a
      // custom lookup with `{ all: true }` and expects an ARRAY of
      // { address, family } back. Returning the 3-arg scalar form in that case
      // makes socket setup throw, which surfaces as a 502 on every real feed.
      // That is exactly what sank the earlier 2025.1 attempt (build #12), and
      // it reproduced identically on 2026.03. Honour the flag both ways.
      options.lookup = (h, o, cb) => {
        if (o && o.all) {
          return cb(null, [{ address: pinned.address, family: pinned.family }]);
        }
        return cb(null, pinned.address, pinned.family);
      };
      // Preserve TLS cert/SNI validation against the real hostname.
      if (parsedUrl.protocol === 'https:' && options.servername == null) {
        options.servername = parsedUrl.hostname;
      }
    }

    let settled = false;
    const finish = (fn, arg) => {
      if (settled) return;
      settled = true;
      fn(arg);
    };

    // In-handler timeout guard so a hung upstream resolves to a clean 5xx
    // well under the 15s platform limit.
    const timer = setTimeout(() => {
      try {
        req.destroy(new Error('Upstream request timed out'));
      } catch {
        /* no-op */
      }
      finish(reject, new Error('Upstream request timed out'));
    }, UPSTREAM_TIMEOUT_MS);

    const req = requester.request(options, (res) => {
      // Handle redirects (3xx).
      if (res.statusCode >= 300 && res.statusCode < 400 && res.headers.location) {
        // Location is frequently relative ("/new-feed.xml"). Treating it as an
        // absolute URL makes new URL() throw and turns an ordinary redirect into
        // a 400 on a perfectly good feed. Resolve against the current URL.
        let nextUrl;
        try {
          nextUrl = new URL(res.headers.location, parsedUrl).href;
        } catch (e) {
          clearTimeout(timer);
          res.on('error', () => {});
          try { res.destroy(); } catch (e2) { /* already gone */ }
          finish(reject, new Error('Invalid redirect location'));
          return;
        }
        clearTimeout(timer);
        // Destroy rather than drain: the redirect body is attacker-influenced
        // and we have no use for it.
        res.on('error', () => {});
        try { res.destroy(); } catch (e) { /* already gone */ }
        fetchRssFeed(nextUrl, redirectCount + 1, maxItems)
          .then((d) => finish(resolve, d))
          .catch((e) => finish(reject, e));
        return;
      }

      if (res.statusCode !== 200) {
        clearTimeout(timer);
        finish(reject, new Error(`HTTP ${res.statusCode}: ${res.statusMessage}`));
        return;
      }

      // One abort path for every oversize case. Rejecting FIRST and destroying
      // afterwards matters: destroying the source emits an 'error' on a stream
      // that may have no listener yet, and an unhandled 'error' takes the whole
      // invocation down instead of returning 413.
      let aborted = false;
      const abortTooLarge = () => {
        if (aborted) return;
        aborted = true;
        clearTimeout(timer);
        finish(reject, tooLarge());
        // Swallow the teardown errors these destroys provoke.
        res.on('error', () => {});
        try { req.destroy(); } catch (e) { /* already gone */ }
        try { res.destroy(); } catch (e) { /* already gone */ }
      };

      // Reject obviously oversized bodies without reading them. `res.resume()`
      // would DRAIN the body rather than abort it, so an upstream declaring
      // 10 GB would still be downloaded in full after we had already decided to
      // refuse it. Destroy instead.
      // Skipped when maxItems is set: a large archive feed is still usable
      // because we stop reading after the first N items, and the streaming
      // byte caps below still bound how much is ever read.
      const declaredLength = parseInt(res.headers['content-length'], 10);
      if (!maxItems && Number.isFinite(declaredLength) && declaredLength > MAX_COMPRESSED_BYTES) {
        abortTooLarge();
        return;
      }

      // Count bytes as they arrive on the wire, before any decompression. A
      // compression bomb is small here and enormous after inflating, so the
      // wire-side cap is what stops us from ever feeding it to zlib.
      let compressedBytes = 0;
      res.on('data', (chunk) => {
        compressedBytes += chunk.length;
        if (compressedBytes > MAX_COMPRESSED_BYTES) abortTooLarge();
      });
      // The source needs its own error listener whether or not a zlib transform
      // sits downstream; pipe() does not forward source errors.
      res.on('error', (err) => {
        if (aborted) return;
        clearTimeout(timer);
        finish(reject, err);
      });

      const encoding = res.headers['content-encoding'];
      let stream = res;
      // maxOutputLength makes zlib itself abort past the cap, so the guard holds
      // even if a chunk handler is somehow not reached first.
      const zlibOpts = { maxOutputLength: MAX_DECOMPRESSED_BYTES };
      if (encoding === 'gzip') {
        stream = res.pipe(zlib.createGunzip(zlibOpts));
      } else if (encoding === 'deflate') {
        stream = res.pipe(zlib.createInflate(zlibOpts));
      }

      // Collect Buffers rather than concatenating onto a string: `data += chunk`
      // measures UTF-16 code units, not bytes, so it cannot enforce a byte cap
      // and it corrupts multi-byte characters split across chunk boundaries.
      const chunks = [];
      let decompressedBytes = 0;

      // Early stop: once maxItems complete <item> elements have arrived, stop
      // downloading and parse what we have. Tags are ASCII, so scanning a
      // latin1 view of each chunk is safe; a 6-char tail catches a closing tag
      // split across chunks without ever counting one twice.
      let itemsSeen = 0;
      let scanTail = '';
      const finishEarly = () => {
        if (aborted) return;
        aborted = true; // stops the 'end' and size-cap paths from firing
        clearTimeout(timer);
        finish(resolve, Buffer.concat(chunks).toString('utf8'));
        res.on('error', () => {});
        if (stream !== res) {
          stream.on('error', () => {});
          try { stream.destroy(); } catch (e) { /* already gone */ }
        }
        try { req.destroy(); } catch (e) { /* already gone */ }
        try { res.destroy(); } catch (e) { /* already gone */ }
      };

      stream.on('data', (chunk) => {
        if (aborted) return;
        decompressedBytes += chunk.length;
        if (decompressedBytes > MAX_DECOMPRESSED_BYTES) {
          if (stream !== res) {
            stream.on('error', () => {});
            try { stream.destroy(); } catch (e) { /* already gone */ }
          }
          abortTooLarge();
          return;
        }
        chunks.push(chunk);
        if (maxItems > 0) {
          const text = scanTail + chunk.toString('latin1');
          const closes = text.match(/<\/item>/gi);
          if (closes) itemsSeen += closes.length;
          scanTail = text.slice(-6);
          if (itemsSeen >= maxItems) finishEarly();
        }
      });
      stream.on('end', () => {
        if (aborted) return; // never resolve a truncated body as if it were whole
        clearTimeout(timer);
        finish(resolve, Buffer.concat(chunks).toString('utf8'));
      });
      stream.on('error', (err) => {
        clearTimeout(timer);
        finish(reject, err);
      });
    });

    req.on('error', (err) => {
      clearTimeout(timer);
      finish(reject, err);
    });

    req.end();
  });
}

function stripHtml(html) {
  if (!html) return '';

  // First decode common HTML entities.
  let decoded = html
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/&amp;/g, '&')
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'")
    .replace(/&nbsp;/g, ' ');

  // Then strip all HTML tags.
  decoded = decoded.replace(/<[^>]*>/g, '');

  // Clean up extra whitespace.
  decoded = decoded.replace(/\s+/g, ' ').trim();

  return decoded;
}

function parseRssFeed(xmlContent, maxEpisodes) {
  const episodes = [];

  const itemMatches = xmlContent.matchAll(/<item[^>]*>([\s\S]*?)<\/item>/gi);

  let count = 0;
  for (const match of itemMatches) {
    if (count >= maxEpisodes) break;

    const itemContent = match[1];

    const titleMatch = itemContent.match(/<title[^>]*>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?<\/title>/i);
    const title = titleMatch ? titleMatch[1].trim() : 'Untitled';

    const descMatch = itemContent.match(/<description[^>]*>(?:<!\[CDATA\[)?([\s\S]*?)(?:\]\]>)?<\/description>/i);
    const description = descMatch ? descMatch[1].trim() : '';

    const subtitleMatch = itemContent.match(/<itunes:subtitle[^>]*>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?<\/itunes:subtitle>/i);
    const subtitle = subtitleMatch ? subtitleMatch[1].trim() : '';

    const pubDateMatch = itemContent.match(/<pubDate[^>]*>(.*?)<\/pubDate>/i);
    const pubDate = pubDateMatch ? pubDateMatch[1].trim() : '';

    const enclosureTag = itemContent.match(/<enclosure[^>]*>/i);
    let enclosure = null;
    if (enclosureTag) {
      const urlMatch = enclosureTag[0].match(/url=["']([^"']+)["']/i);
      const typeMatch = enclosureTag[0].match(/type=["']([^"']+)["']/i);
      const lengthMatch = enclosureTag[0].match(/length=["']([^"']+)["']/i);

      if (urlMatch) {
        enclosure = {
          url: urlMatch[1],
          type: typeMatch ? typeMatch[1] : 'audio/mpeg',
          length: lengthMatch ? lengthMatch[1] : '0',
        };
      }
    }

    const durationMatch = itemContent.match(/<itunes:duration[^>]*>(.*?)<\/itunes:duration>/i);
    const duration = durationMatch ? durationMatch[1].trim() : '';

    const imageMatch = itemContent.match(/<itunes:image[^>]*href=["']([^"']+)["']/i);
    const image = imageMatch ? imageMatch[1] : '';

    const linkMatch = itemContent.match(/<link[^>]*>(.*?)<\/link>/i);
    const link = linkMatch ? linkMatch[1].trim() : '';

    const guidMatch = itemContent.match(/<guid[^>]*>(.*?)<\/guid>/i);
    const guid = guidMatch ? guidMatch[1].trim() : '';

    episodes.push({
      title,
      description: stripHtml(description || subtitle),
      pubDate,
      enclosure,
      duration,
      image,
      link,
      guid,
    });

    count++;
  }

  return {
    episodes,
    count: episodes.length,
  };
}
