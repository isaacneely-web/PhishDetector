"use strict";

const scanForm = document.querySelector("#scan-form");
const urlInput = document.querySelector("#url-input");
const scanButton = document.querySelector("#scan-button");
const inputError = document.querySelector("#input-error");
const resultPanel = document.querySelector("#result-panel");
const historyList = document.querySelector("#history-list");
const clearHistoryButton = document.querySelector("#clear-history");
const downloadReportButton = document.querySelector("#download-report");
const reportStatus = document.querySelector("#report-status");
const checkedCount = document.querySelector("#checked-count");
const highRiskCount = document.querySelector("#high-risk-count");
const suspiciousCount = document.querySelector("#suspicious-count");
const qrImageInput = document.querySelector("#qr-image");
const qrStatus = document.querySelector("#qr-status");

const SHORTENERS = new Set([
  "amzn.to", "bit.ly", "buff.ly", "cutt.ly", "forms.gle", "goo.gl",
  "is.gd", "lnkd.in", "ow.ly", "rb.gy", "rebrand.ly", "short.io",
  "shorturl.at", "s.id", "t.co", "t.ly", "tiny.cc", "tinyurl.com",
  "v.gd", "youtu.be"
]);
const REDIRECT_PARAMETERS = new Set([
  "continue", "continue_url", "dest", "destination", "goto", "link",
  "next", "out", "r", "redir", "redirect", "redirect_uri",
  "redirect_url", "return", "return_to", "target", "to", "u", "url"
]);
const BRANDS = [
  { name: "PayPal", domains: ["paypal.com"] },
  { name: "Google", domains: ["google.com", "google.co.uk"] },
  { name: "Microsoft", domains: ["microsoft.com"] },
  { name: "Apple", domains: ["apple.com"] },
  { name: "Amazon", domains: ["amazon.com"] },
  { name: "Netflix", domains: ["netflix.com"] },
  { name: "Facebook", domains: ["facebook.com"] },
  { name: "Instagram", domains: ["instagram.com"] },
  { name: "LinkedIn", domains: ["linkedin.com"] },
  { name: "Chase", domains: ["chase.com"] },
  { name: "DHL", domains: ["dhl.com"] },
  { name: "eBay", domains: ["ebay.com"] },
  { name: "Adobe", domains: ["adobe.com"] },
  { name: "Dropbox", domains: ["dropbox.com"] },
  { name: "Spotify", domains: ["spotify.com"] },
  { name: "Steam", domains: ["steampowered.com", "steamcommunity.com"] },
  { name: "Discord", domains: ["discord.com"] },
  { name: "TikTok", domains: ["tiktok.com"] },
  { name: "Yahoo", domains: ["yahoo.com"] },
  { name: "X", domains: ["x.com", "twitter.com"] },
  { name: "FedEx", domains: ["fedex.com"] },
  { name: "UPS", domains: ["ups.com"] },
  { name: "Coinbase", domains: ["coinbase.com"] },
  { name: "Salesforce", domains: ["salesforce.com"] },
  { name: "Bank of America", domains: ["bankofamerica.com"] },
  { name: "Shopify", domains: ["shopify.com"] }
];
const SUSPICIOUS_SUBDOMAIN_TERMS = new Set([
  "account", "accounts", "auth", "billing", "confirm", "login",
  "password", "recover", "reset", "secure", "security", "signin",
  "update", "verify", "verification", "customer", "help", "official",
  "service", "support"
]);
const COMMON_IMPERSONATION_WORDS = [
  "account", "billing", "delivery", "payment", "secure", "support", "verify"
];
const ENGINE_VERSION = "3.1.0";
const MAX_URL_LENGTH = 4096;
const MAX_HISTORY_ITEMS = 25;
const MAX_NESTED_URL_REDACTIONS = 3;
const SENSITIVE_PARAMETER_NAMES = new Set([
  "password", "passwd", "pwd", "token", "securitytoken", "secret", "key",
  "auth", "authorization", "session", "sessionid", "credential",
  "credentials", "code", "signature", "sig", "jwt", "verifier", "nonce",
  "state"
]);
const SENSITIVE_PATH_MARKERS = new Set(["reset", "verify", "verification"]);
const scanHistory = [];
let totalScans = 0;
let highRiskScans = 0;
let suspiciousScans = 0;
let lowRiskScans = 0;
let cumulativeRiskScore = 0;

function normalizeInput(value) {
  const trimmed = value.trim();
  if (!trimmed) return null;
  if (/^[a-zA-Z][a-zA-Z\d+.-]*:\/\//.test(trimmed)) return trimmed;
  if (/^(?:https?|javascript|data|file|ftp|mailto|blob):/i.test(trimmed)) return trimmed;
  return `https://${trimmed}`;
}

function isIPv4(hostname) {
  const parts = hostname.split(".");
  return parts.length === 4 && parts.every((part) => {
    if (!/^\d{1,3}$/.test(part)) return false;
    const number = Number(part);
    return number >= 0 && number <= 255;
  });
}

function levenshteinDistance(first, second) {
  const previous = Array.from({ length: second.length + 1 }, (_, index) => index);
  for (let row = 1; row <= first.length; row += 1) {
    let diagonal = previous[0];
    previous[0] = row;
    for (let column = 1; column <= second.length; column += 1) {
      const above = previous[column];
      const substitutionCost = first[row - 1] === second[column - 1] ? 0 : 1;
      previous[column] = Math.min(
        previous[column] + 1,
        previous[column - 1] + 1,
        diagonal + substitutionCost
      );
      diagonal = above;
    }
  }
  return previous[second.length];
}

function estimateEntropy(value) {
  const frequencies = new Map();
  for (const character of value) {
    frequencies.set(character, (frequencies.get(character) || 0) + 1);
  }
  let entropy = 0;
  for (const count of frequencies.values()) {
    const probability = count / value.length;
    entropy -= probability * Math.log2(probability);
  }
  return entropy;
}

function looksRandom(value) {
  const letters = value.replace(/[^a-z]/g, "");
  if (letters.length < 12) return false;
  const vowelRatio = (letters.match(/[aeiou]/g) || []).length / letters.length;
  return estimateEntropy(letters) >= 3.65 && vowelRatio < 0.28;
}

function isSensitiveParameterName(key) {
  const normalized = key.toLowerCase().replace(/[^a-z0-9]/g, "");
  return SENSITIVE_PARAMETER_NAMES.has(normalized) ||
    /(?:password|passwd|pwd|token|secret|auth|credential|session|signature|jwt|nonce)/.test(normalized) ||
    /(?:api|access|client|consumer|public|private|secret|signing|encryption|account)key$/.test(normalized);
}

function nestedUrlCandidate(value) {
  let candidate = value;
  for (let attempt = 0; attempt < MAX_NESTED_URL_REDACTIONS; attempt += 1) {
    if (/^(?:https?:\/\/|\/\/|\/|\.{1,2}\/|\?|#)/i.test(candidate)) return candidate;
    try {
      const decoded = decodeURIComponent(candidate);
      if (decoded === candidate) break;
      candidate = decoded;
    } catch {
      break;
    }
  }
  return /^(?:https?:\/\/|\/\/|\/|\.{1,2}\/|\?|#)/i.test(candidate) ? candidate : null;
}

function sanitizeNestedUrl(value, baseUrl, depth) {
  if (depth >= MAX_NESTED_URL_REDACTIONS) return value;
  const candidate = nestedUrlCandidate(value);
  if (!candidate) return value;

  const isAbsolute = /^https?:\/\//i.test(candidate) || candidate.startsWith("//");
  try {
    const nestedUrl = new URL(candidate, baseUrl.origin);
    if (nestedUrl.protocol !== "http:" && nestedUrl.protocol !== "https:") return value;
    const sanitizedUrl = new URL(redactUrl(nestedUrl, depth + 1));
    if (isAbsolute) return sanitizedUrl.href;
    if (candidate.startsWith("?")) return `${sanitizedUrl.search}${sanitizedUrl.hash}`;
    if (candidate.startsWith("#")) return sanitizedUrl.hash;
    return `${sanitizedUrl.pathname}${sanitizedUrl.search}${sanitizedUrl.hash}`;
  } catch {
    return value;
  }
}

function redactPath(url, depth) {
  const segments = url.pathname.split("/");
  let redactNextSegment = false;
  const safeSegments = segments.map((segment) => {
    if (!segment) return segment;
    if (redactNextSegment) {
      redactNextSegment = false;
      return "[REDACTED]";
    }

    let decodedSegment = segment;
    try {
      decodedSegment = decodeURIComponent(segment);
    } catch {
      decodedSegment = segment;
    }
    const separatorIndex = decodedSegment.indexOf("=");
    if (separatorIndex >= 0 &&
        isSensitiveParameterName(decodedSegment.slice(0, separatorIndex))) {
      return "[REDACTED]";
    }
    const normalizedSegment = decodedSegment.toLowerCase().replace(/[^a-z0-9]/g, "");
    if (isSensitiveParameterName(decodedSegment) || SENSITIVE_PATH_MARKERS.has(normalizedSegment)) {
      redactNextSegment = true;
      return segment;
    }
    if (/^[a-z0-9_-]{10,}\.[a-z0-9_-]{10,}\.[a-z0-9_-]{10,}$/i.test(decodedSegment)) {
      return "[REDACTED]";
    }
    return sanitizeNestedUrl(segment, url, depth);
  });
  url.pathname = safeSegments.join("/");
}

function redactUrl(url, depth = 0) {
  const safeUrl = new URL(url.href);
  safeUrl.username = "";
  safeUrl.password = "";
  redactPath(safeUrl, depth);

  const redactParameters = (parameters) => {
    let changed = false;
    for (const [key, value] of [...parameters.entries()]) {
      if (isSensitiveParameterName(key)) {
        parameters.set(key, "[REDACTED]");
        changed = true;
        continue;
      }
      const safeValue = sanitizeNestedUrl(value, safeUrl, depth);
      if (safeValue !== value) {
        parameters.set(key, safeValue);
        changed = true;
      }
    }
    return changed;
  };
  redactParameters(safeUrl.searchParams);

  if (safeUrl.hash) {
    const fragment = safeUrl.hash.slice(1);
    const safeFragment = sanitizeNestedUrl(fragment, safeUrl, depth);
    if (safeFragment !== fragment) {
      safeUrl.hash = `#${safeFragment}`;
    } else {
      const queryIndex = fragment.indexOf("?");
      const prefix = queryIndex >= 0 ? fragment.slice(0, queryIndex + 1) : "";
      const fragmentParameters = new URLSearchParams(
        queryIndex >= 0 ? fragment.slice(queryIndex + 1) : fragment
      );
      if (redactParameters(fragmentParameters)) {
        safeUrl.hash = `#${prefix}${fragmentParameters.toString()}`;
      }
    }
  }
  return safeUrl.href;
}

function analyzeUrl(rawInput) {
  if (typeof rawInput !== "string" || rawInput.length > MAX_URL_LENGTH) {
    return { error: `Enter a URL shorter than ${MAX_URL_LENGTH + 1} characters.` };
  }
  const normalized = normalizeInput(rawInput);
  if (!normalized) return { error: "Enter a website address to scan." };

  let parsed;
  try {
    parsed = new URL(normalized);
  } catch {
    return { error: "That address doesn't look valid. Check it and try again." };
  }

  if (parsed.protocol !== "http:" && parsed.protocol !== "https:") {
    return { error: "Only HTTP and HTTPS website addresses can be checked." };
  }
  if (!parsed.hostname) {
    return { error: "Enter a complete website address, such as example.com." };
  }

  if (!window.tldts || typeof window.tldts.parse !== "function") {
    return { error: "The local Public Suffix List parser did not load. Reload the page and try again." };
  }

  let domainInfo;
  try {
    domainInfo = window.tldts.parse(parsed.hostname, {
      allowPrivateDomains: true,
      detectSpecialUse: true
    });
  } catch {
    return { error: "The address could not be analyzed. Check its format and try again." };
  }

  const hostname = (domainInfo.hostname || parsed.hostname).toLowerCase().replace(/\.$/, "");
  const labels = hostname.split(".");
  const isIpAddress = domainInfo.isIp === true || isIPv4(hostname) || hostname.includes(":");
  if (!hostname || (!isIpAddress && !domainInfo.domain)) {
    return { error: "Enter a complete website address, such as example.com." };
  }

  const registeredDomain = isIpAddress ? hostname : domainInfo.domain.toLowerCase();
  const registeredLabel = isIpAddress ? "" : (domainInfo.domainWithoutSuffix || "").toLowerCase();
  const publicSuffix = isIpAddress ? "" : (domainInfo.publicSuffix || "").toLowerCase();
  const subdomainLabels = isIpAddress || !domainInfo.subdomain
    ? []
    : domainInfo.subdomain.toLowerCase().split(".").filter(Boolean);
  const subdomains = subdomainLabels.filter((label) => label !== "www");

  const findings = [];
  const findingKeys = new Set();
  const scoreGroups = new Map();
  const groupCaps = {
    impersonation: 40,
    structure: 35,
    lexical: 24,
    behavior: 38,
    suffix: 10,
    transport: 10
  };
  const addFinding = (key, points, text, group = key) => {
    if (findingKeys.has(key)) return;
    findingKeys.add(key);
    scoreGroups.set(group, (scoreGroups.get(group) || 0) + points);
    findings.push(text);
  };

  if (isIpAddress) {
    addFinding("ip-address", 30, "The address uses a raw IP address instead of a recognizable registered domain. IP-hosted sites are not necessarily malicious, but the destination is harder to validate by its name.", "structure");
  }

  if (subdomains.length >= 4) {
    addFinding("excessive-subdomains", 20, `The hostname has ${subdomains.length} subdomains before the PSL-identified registered domain (${registeredDomain}), an unusually large number that can obscure the actual destination.`, "structure");
  } else if (subdomains.length >= 3) {
    addFinding("excessive-subdomains", 12, `The hostname has ${subdomains.length} subdomains before the PSL-identified registered domain (${registeredDomain}); check carefully which domain is the actual destination.`, "structure");
  }

  const subdomainTokens = subdomains.flatMap((label) => label.split(/[^a-z0-9]+/).filter(Boolean));
  const registeredTokens = registeredLabel.split(/[^a-z0-9]+/).filter(Boolean);
  const normalizedToken = (token) => token.replace(/[01357]/g, (digit) => ({
    "0": "o", "1": "l", "3": "e", "5": "s", "7": "t"
  })[digit]);
  const brandTokens = (brand) => [...new Set(brand.domains.map((domain) => domain.split(".")[0]))];
  const officialBrandRoot = BRANDS.some((brand) =>
    brand.domains.includes(registeredDomain)
  );

  let brandDomainBait = null;
  if (!isIpAddress) {
    brandDomainBait = BRANDS.find((brand) => brand.domains.some((domain) => {
      const domainLabels = domain.split(".");
      for (let start = 0; start + domainLabels.length <= subdomainLabels.length; start += 1) {
        if (domainLabels.every((label, offset) => labels[start + offset] === label)) return true;
      }
      return false;
    }));
  }
  if (brandDomainBait) {
    const baitDomain = brandDomainBait.domains.find((domain) => {
      const domainLabels = domain.split(".");
      for (let start = 0; start + domainLabels.length <= subdomainLabels.length; start += 1) {
        if (domainLabels.every((label, offset) => labels[start + offset] === label)) return true;
      }
      return false;
    });
    addFinding("brand-domain-in-subdomain", 40, `The hostname places "${baitDomain}" in subdomain text, but the PSL-identified registered domain is ${registeredDomain}. The apparent brand address is not the actual site domain.`, "impersonation");
  } else if (!isIpAddress) {
    const subdomainBrand = BRANDS.find((brand) =>
      brandTokens(brand).some((token) => subdomainTokens.includes(token))
    );
    if (subdomainBrand) {
      addFinding("brand-in-subdomain", 28, `${subdomainBrand.name} appears in a subdomain, while the PSL-identified registered domain is ${registeredDomain}. A brand name before that domain does not make the destination official.`, "impersonation");
    }

    const modifiedRootBrand = BRANDS.find((brand) =>
      brandTokens(brand).some((token) =>
        !brand.domains.includes(registeredDomain) &&
        (registeredTokens.includes(token) || [...SUSPICIOUS_SUBDOMAIN_TERMS].some((term) =>
          registeredLabel.includes(`${token}${term}`) ||
          registeredLabel.includes(`${term}${token}`)
        ))
      )
    );
    if (modifiedRootBrand) {
      addFinding("brand-in-modified-domain", 30, `The registered domain "${registeredDomain}" contains ${modifiedRootBrand.name}'s name but does not match an official domain (${modifiedRootBrand.domains.join(", ")}).`, "impersonation");
    } else {
      const candidateTokens = [...subdomainTokens, ...registeredTokens].filter((token) => token.length >= 4);
      const misspelledBrand = BRANDS.find((brand) => {
        return brandTokens(brand).some((expectedToken) =>
          expectedToken.length >= 4 && candidateTokens.some((candidate) =>
            candidate !== expectedToken &&
            levenshteinDistance(normalizedToken(candidate), normalizedToken(expectedToken)) <= 1
          )
        );
      });
      if (misspelledBrand) {
        addFinding("misspelled-brand", 30, `A hostname label closely resembles ${misspelledBrand.name}, but the registered domain is ${registeredDomain}, not ${misspelledBrand.domains[0]}. Look-alike spellings are commonly used to imitate trusted services.`, "impersonation");
      }
    }
  }

  if (parsed.username || parsed.password) {
    addFinding("at-sign-or-credentials", 28, "The URL contains an @ sign or embedded login information, which can disguise the destination hostname.", "structure");
  }
  if (labels.some((label) => label.startsWith("xn--"))) {
    addFinding("punycode-hostname", 18, "The hostname contains a Punycode label (xn--), used for internationalized names. It can be legitimate, but look-alike Unicode characters can make the destination harder to recognize.", "lexical");
  }
  if (/%[0-9a-f]{2}/i.test(parsed.pathname + parsed.search)) {
    addFinding("encoded-path", 6, "The path or query contains percent-encoded characters, which can make parts of the address less readable.", "lexical");
  }
  if (/%25[0-9a-f]{2}/i.test(parsed.pathname + parsed.search)) {
    addFinding("double-encoded-path", 8, "The path or query appears to contain double-encoded characters, which can conceal its interpreted content.", "lexical");
  }
  if (/[\\\u0000-\u001f\u007f]/.test(rawInput)) {
    addFinding("unusual-url-characters", 8, "The submitted address contains a backslash or control character, which can make URL parsing and visual inspection less predictable.", "lexical");
  }
  if (hostname.includes("--") || labels.some((label) => label.startsWith("-") || label.endsWith("-"))) {
    addFinding("unusual-hyphens", 7, "The hostname uses unusual hyphen placement, a pattern sometimes used in imitation domains.", "lexical");
  }
  if (hostname.length > 45) {
    addFinding("long-hostname", 7, "The hostname is unusually long, which can make the real destination harder to recognize.", "lexical");
  }
  const unicodeScripts = [
    /[a-z]/i.test(hostname),
    /[\u0370-\u03ff]/.test(parsed.hostname),
    /[\u0400-\u052f]/.test(parsed.hostname),
    /[\u4e00-\u9fff]/.test(parsed.hostname)
  ].filter(Boolean).length;
  if (unicodeScripts > 1) {
    addFinding("mixed-script-hostname", 15, "The hostname mixes writing systems. Mixed-script domain labels can use visually similar characters to imitate another name; legitimate internationalized domains can also use multiple scripts.", "lexical");
  }
  if (looksRandom(registeredLabel)) {
    addFinding("random-looking-domain", 10, "The registered domain label has an unusually random-looking letter pattern. This is a weak clue only; generated and technical domain names can be legitimate.", "lexical");
  }
  const embeddedDigitSubstitution = /[a-z][013457][a-z]/i.test(registeredLabel);
  if (embeddedDigitSubstitution) {
    addFinding("digit-substitution-domain", 8, "The registered domain places digits inside an alphabetic label, a character-substitution pattern sometimes used in look-alike addresses.", "lexical");
  }
  const misspelledCommonWord = registeredTokens.find((token) =>
    token.length >= 5 && COMMON_IMPERSONATION_WORDS.some((word) =>
      token !== word && levenshteinDistance(token, word) === 1
    )
  );
  if (misspelledCommonWord) {
    addFinding("misspelled-common-word", 8, `The registered domain contains "${misspelledCommonWord}", which is one character away from common account, payment, or trust wording. This weak lexical clue does not establish impersonation by itself.`, "lexical");
  }
  const hyphenCount = (registeredLabel.match(/-/g) || []).length;
  if (hyphenCount >= 3) {
    addFinding("many-domain-hyphens", 7, "The registered domain contains several hyphens, which can make its words harder to distinguish. This pattern is not proof of maliciousness.", "lexical");
  }
  if (rawInput.length > 200) {
    addFinding("long-url", rawInput.length > 500 ? 10 : 6, "The URL is unusually long, which can hide its meaningful destination or behavior among many components.", "lexical");
  }

  const subdomainTerms = [...new Set(subdomainTokens.filter((token) =>
    SUSPICIOUS_SUBDOMAIN_TERMS.has(token)
  ))];
  if (!officialBrandRoot && subdomainTerms.length > 0) {
    addFinding("suspicious-subdomain-terms", 12, `Subdomain text contains security or account terms (${subdomainTerms.join(", ")}). These words can make a link look like an urgent sign-in or verification page, but the registered domain is ${registeredDomain}.`, "behavior");
  }

  const authPathTerms = [...new Set(
    `${parsed.pathname} ${parsed.search}`.toLowerCase().match(/\b(?:login|log-in|signin|sign-in|auth|account|verify|verification|confirm|secure|security|password|reset|recover|billing|payment)\b/g) || []
  )];
  if (!officialBrandRoot && authPathTerms.length > 0) {
    addFinding("suspicious-auth-path", 14, `The path or query includes ${authPathTerms.join(", ")} wording. Phishing pages often use sign-in or verification language to prompt action; legitimate sites can use these paths too, so treat this as a clue rather than proof.`, "behavior");
  }

  const tld = publicSuffix.split(".").pop();
  if (tld && (tld.length > 12 || /\d/.test(tld))) {
    addFinding("unusual-tld", 6, `The .${tld} public suffix has an unusual form. Domain extensions alone are weak context and do not establish maliciousness.`, "suffix");
  } else if (!isIpAddress && domainInfo.isIcann === false && domainInfo.isSpecialUse === true) {
    addFinding("special-use-domain", 6, `The hostname uses a special-use suffix (${publicSuffix}), not an ordinary public website suffix.`, "suffix");
  } else if (!isIpAddress && domainInfo.isIcann === false && domainInfo.isPrivate === false) {
    addFinding("unlisted-public-suffix", 5, `The public suffix (${publicSuffix}) is not recognized in the bundled Public Suffix List. Newly added or private suffixes may be missing from the list.`, "suffix");
  }
  if (SHORTENERS.has(registeredDomain)) {
    addFinding("url-shortener", 20, `The registered domain (${registeredDomain}) is a URL-shortening service. The final destination is hidden until the link is expanded.`, "structure");
  }

  const sensitiveQueryKeys = [...parsed.searchParams.keys()].filter((key) =>
    isSensitiveParameterName(key) ||
    /(?:card|cvv|ssn|email|username|user.?id|iban|routing.?number|account.?number)/i.test(key)
  );
  const behaviorText = `${parsed.pathname} ${parsed.search}`.toLowerCase();
  const credentialWords = /\b(?:login|log-in|signin|sign-in|auth|account|password|passwd|verify|verification|recover|reset|credential)\b/.test(behaviorText);
  const paymentWords = /\b(?:payment|billing|invoice|checkout|card|wallet|refund|payout)\b/.test(behaviorText);
  const urgencyWords = /\b(?:urgent|expires?|suspended|locked|immediately|action-required)\b/.test(behaviorText);
  if (credentialWords && sensitiveQueryKeys.length > 0) {
    addFinding("credential-collection-combination", 22, "The URL combines account or sign-in wording with a sensitive-looking query parameter. That combination can indicate a credential collection flow, although legitimate integrations may also use it.", "behavior");
  }
  if (paymentWords && (sensitiveQueryKeys.length > 0 || urgencyWords)) {
    addFinding("payment-scam-combination", 30, "The URL combines payment-related wording with a sensitive parameter or urgency language. Evaluate the destination independently before entering payment details.", "behavior");
  }
  if (credentialWords && urgencyWords) {
    addFinding("urgent-account-combination", 18, "The URL combines account-access wording with urgency or account-pressure language, a common social-engineering pattern.", "behavior");
  }

  const redirectKeys = [];
  const externalRedirectHosts = new Set();
  const unsafeRedirectSchemes = new Set();
  for (const [rawKey, rawValue] of parsed.searchParams) {
    const key = rawKey.toLowerCase().replace(/[-\s]/g, "_");
    if (!REDIRECT_PARAMETERS.has(key) || !rawValue) continue;
    redirectKeys.push(key);

    let targetValue = rawValue;
    try {
      targetValue = decodeURIComponent(rawValue);
    } catch {
      targetValue = rawValue;
    }

    const schemeMatch = targetValue.match(/^([a-z][a-z\d+.-]*):/i);
    if (schemeMatch && !/^https?$/i.test(schemeMatch[1])) {
      unsafeRedirectSchemes.add(schemeMatch[1].toLowerCase());
      continue;
    }

    try {
      const redirectTarget = new URL(targetValue, parsed.origin);
      if ((redirectTarget.protocol === "http:" || redirectTarget.protocol === "https:") &&
          redirectTarget.origin !== parsed.origin) {
        const targetInfo = window.tldts.parse(redirectTarget.hostname, { allowPrivateDomains: true });
        externalRedirectHosts.add(targetInfo.domain || redirectTarget.hostname);
      }
    } catch {
      addFinding("malformed-redirect-target", 8, `A redirect-style query parameter (${key}) contains a destination that could not be parsed as a normal web address.`, "behavior");
    }
  }

  if (redirectKeys.length > 0) {
    addFinding("redirect-parameter", 8, `The query contains redirect-style parameter${redirectKeys.length > 1 ? "s" : ""} (${[...new Set(redirectKeys)].join(", ")}). These can control where a browser is sent; their presence alone does not prove malicious behavior.`, "behavior");
  }
  if (externalRedirectHosts.size > 0) {
    addFinding("external-redirect-target", 22, `A redirect-style parameter points to a different registered domain (${[...externalRedirectHosts].join(", ")}). This can be used to hide a phishing destination behind a trusted-looking URL.`, "behavior");
  }
  if (unsafeRedirectSchemes.size > 0) {
    addFinding("unsafe-redirect-scheme", 22, `A redirect-style parameter contains a non-HTTP scheme (${[...unsafeRedirectSchemes].join(", ")}), which is unusual and may bypass ordinary destination checks.`, "behavior");
  }
  if (parsed.protocol === "http:") {
    addFinding("http-connection", 10, "This address uses HTTP instead of HTTPS, so the connection is not encrypted in transit.", "transport");
  }
  if (parsed.port && !["80", "443"].includes(parsed.port)) {
    addFinding("nonstandard-port", 8, `The URL uses a non-standard port (${parsed.port}), which is uncommon for an ordinary public website.`, "structure");
  }

  const score = [...scoreGroups.entries()].reduce((total, [group, points]) =>
    total + Math.min(points, groupCaps[group] || 100), 0);
  const riskScore = Math.min(100, score);
  const level = riskScore >= 60 ? "high" : riskScore >= 30 ? "medium" : "low";
  if (findings.length === 0) {
    findings.push("No common warning signs were detected by these basic checks. This does not confirm that the website is safe.");
  }

  return {
    url: redactUrl(parsed),
    hostname: domainInfo.hostname || parsed.hostname,
    registeredDomain,
    publicSuffix,
    analysisMode: "heuristic-only",
    threatIntelligence: { queried: false, providers: [], results: [] },
    domainAge: { available: false, reason: "No reliable domain-age source is configured." },
    riskScore,
    level,
    verdict: level === "high" ? "STRONG WARNING SIGNALS" : level === "medium" ? "REVIEW RECOMMENDED" : "NO COMMON FLAGS",
    findings
  };
}

function escapeHtml(value) {
  return value.replace(/[&<>"']/g, (character) => ({
    "&": "&amp;",
    "<": "&lt;",
    ">": "&gt;",
    '"': "&quot;",
    "'": "&#39;"
  })[character]);
}

function renderResult(result) {
  const findingsMarkup = result.findings.map((finding) =>
    `<li class="finding-item${result.riskScore === 0 ? " is-clear" : ""}"><span class="finding-bullet"></span><span>${escapeHtml(finding)}</span></li>`
  ).join("");
  const scoreClass = result.level === "high" ? "score-high" : result.level === "medium" ? "score-medium" : "score-low";
  const verdictClass = result.level === "high" ? "verdict-high" : result.level === "medium" ? "verdict-medium" : "verdict-low";

  resultPanel.innerHTML = `
    <div class="result-top">
      <div><div class="result-url-label">SCANNED ADDRESS</div><div class="result-url">${escapeHtml(result.url)}</div><div class="result-domain">Registered domain: ${escapeHtml(result.registeredDomain || "IP address")} · Public suffix: ${escapeHtml(result.publicSuffix || "none")}</div></div>
      <div class="result-verdict ${verdictClass}"><strong>${result.verdict}</strong><span>Heuristic result</span></div>
    </div>
    <div class="result-score-row"><span class="score-label">Heuristic signal score</span><div class="score-track" role="meter" aria-label="Heuristic signal score, not a probability" aria-valuemin="0" aria-valuemax="100" aria-valuenow="${result.riskScore}"><div class="score-fill ${scoreClass}" style="width: ${result.riskScore}%"></div></div><span class="score-number">${result.riskScore}<small>/100</small></span></div>
    <hr class="result-divider">
    <div class="findings-heading"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 3 21 20H3L12 3Z"/><path d="M12 9v5m0 3h.01"/></svg> ${result.riskScore === 0 ? "CHECK RESULTS" : `WARNING SIGNS DETECTED (${result.findings.length})`}</div>
    <ul class="findings-list">${findingsMarkup}</ul>
    <p class="result-footnote">Heuristic-only analysis; no threat-intelligence service was queried. A low score or no common flags is not a safety verdict. Never enter sensitive information based only on this result.</p>`;
  resultPanel.hidden = false;
}

function renderHistoryItem(result, time) {
  const item = document.createElement("div");
  item.className = "history-item";
  const hostname = document.createElement("div");
  const hostText = document.createElement("div");
  hostText.className = "history-host";
  hostText.textContent = result.hostname;
  const timeText = document.createElement("div");
  timeText.className = "history-time";
  timeText.textContent = time;
  hostname.append(hostText, timeText);

  const status = document.createElement("span");
  status.className = `history-status ${result.level}`;
  status.textContent = `${result.verdict} · ${result.riskScore}`;
  item.append(hostname, status);
  return item;
}

function updateHistory(result) {
  const now = new Date();
  const time = now.toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
  scanHistory.unshift({ result, time, timestamp: now.toISOString() });
  if (scanHistory.length > MAX_HISTORY_ITEMS) scanHistory.pop();

  historyList.replaceChildren(...scanHistory.map(({ result: entry, time: entryTime }) =>
    renderHistoryItem(entry, entryTime)
  ));
  clearHistoryButton.disabled = false;
  downloadReportButton.disabled = false;
  totalScans += 1;
  if (result.level === "high") highRiskScans += 1;
  else if (result.level === "medium") suspiciousScans += 1;
  else lowRiskScans += 1;
  cumulativeRiskScore += result.riskScore;
  checkedCount.textContent = String(totalScans);
  highRiskCount.textContent = String(highRiskScans);
  suspiciousCount.textContent = String(suspiciousScans);
  reportStatus.textContent = "";
}

scanForm.addEventListener("submit", (event) => {
  event.preventDefault();
  inputError.textContent = "";
  let result;
  try {
    result = analyzeUrl(urlInput.value);
  } catch (error) {
    console.error("PhishDetector could not analyze the submitted address.", error);
    inputError.textContent = "The scan could not be completed. Reload the page and try again.";
    urlInput.setAttribute("aria-invalid", "true");
    return;
  }
  if (result.error) {
    inputError.textContent = result.error;
    urlInput.setAttribute("aria-invalid", "true");
    urlInput.focus();
    return;
  }

  urlInput.removeAttribute("aria-invalid");
  scanButton.disabled = true;
  scanButton.querySelector("span").textContent = "Analyzing…";
  window.setTimeout(() => {
    try {
      renderResult(result);
      updateHistory(result);
      urlInput.value = result.url;
    } catch (error) {
      console.error("PhishDetector could not display the scan result.", error);
      inputError.textContent = "The result could not be displayed. Reload the page and try again.";
    } finally {
      scanButton.disabled = false;
      scanButton.querySelector("span").textContent = "Scan URL";
    }
  }, 240);
});

if (qrImageInput && qrStatus) {
  qrImageInput.addEventListener("change", async () => {
    const file = qrImageInput.files && qrImageInput.files[0];
    if (!file) return;

    if (!file.type.startsWith("image/")) {
      qrStatus.textContent = "Choose an image file containing a QR code.";
      qrImageInput.value = "";
      return;
    }
    if (file.size > 10 * 1024 * 1024) {
      qrStatus.textContent = "That image is larger than 10 MB. Choose a smaller image.";
      qrImageInput.value = "";
      return;
    }
    if (typeof window.jsQR !== "function" || typeof window.createImageBitmap !== "function") {
      qrStatus.textContent = "Local QR decoding is unavailable in this browser. Paste the link into the URL scanner instead.";
      qrImageInput.value = "";
      return;
    }

    qrStatus.textContent = "Decoding the image locally…";
    try {
      const bitmap = await window.createImageBitmap(file);
      let decoded;
      try {
        const maxDimension = 1600;
        const scale = Math.min(1, maxDimension / Math.max(bitmap.width, bitmap.height));
        const canvas = document.createElement("canvas");
        canvas.width = Math.max(1, Math.round(bitmap.width * scale));
        canvas.height = Math.max(1, Math.round(bitmap.height * scale));
        const context = canvas.getContext("2d", { willReadFrequently: true });
        if (!context) throw new Error("Could not prepare the image for local QR decoding.");
        context.drawImage(bitmap, 0, 0, canvas.width, canvas.height);
        const image = context.getImageData(0, 0, canvas.width, canvas.height);
        decoded = window.jsQR(image.data, image.width, image.height, {
          inversionAttempts: "attemptBoth"
        });
      } finally {
        bitmap.close();
      }

      if (!decoded) {
        qrStatus.textContent = "No QR code was found. Try a clearer, well-lit image with the full code in frame.";
        return;
      }
      if (decoded.data.length > MAX_URL_LENGTH) {
        qrStatus.textContent = `The decoded content exceeds the scanner limit of ${MAX_URL_LENGTH} characters.`;
        return;
      }

      urlInput.value = decoded.data;
      inputError.textContent = "";
      urlInput.removeAttribute("aria-invalid");
      qrStatus.textContent = "Decoded locally. Review the destination above, then scan it—PhishDetector will not open it.";
      urlInput.scrollIntoView({ behavior: "smooth", block: "center" });
      urlInput.focus({ preventScroll: true });
    } catch (error) {
      console.error("PhishDetector could not decode the selected QR image.", error);
      qrStatus.textContent = "The image could not be decoded. Try another QR image or paste the link into the URL scanner.";
    } finally {
      qrImageInput.value = "";
    }
  });
}

urlInput.addEventListener("input", () => {
  inputError.textContent = "";
  urlInput.removeAttribute("aria-invalid");
});

document.querySelectorAll(".example-chip").forEach((button) => {
  button.addEventListener("click", () => {
    urlInput.value = button.dataset.example;
    urlInput.focus();
  });
});

downloadReportButton.addEventListener("click", () => {
  reportStatus.textContent = "";
  try {
    const report = {
      product: "PhishDetector",
      engineVersion: ENGINE_VERSION,
      generatedAt: new Date().toISOString(),
      analysisMode: "heuristic-only",
      threatIntelligence: { queried: false, providers: [], results: [] },
      privacy: "Embedded URL usernames/passwords, secret-like values in paths, queries, and fragments, and nested URL credentials are redacted. The scanner does not open URLs or submit them to a service.",
      sessionStatistics: {
        totalScans,
        highRiskScans,
        suspiciousScans,
        lowRiskScans,
        averageRiskScore: totalScans ? Number((cumulativeRiskScore / totalScans).toFixed(1)) : 0
      },
      recentHistoryCount: scanHistory.length,
      maximumRetainedHistory: MAX_HISTORY_ITEMS,
      scans: scanHistory.map(({ result, timestamp }) => ({
        timestamp,
        url: result.url,
        hostname: result.hostname,
        registeredDomain: result.registeredDomain,
        publicSuffix: result.publicSuffix,
        domainAge: result.domainAge,
        riskScore: result.riskScore,
        riskLevel: result.level,
        verdict: result.verdict,
        findings: result.findings
      }))
    };
    const reportBlob = new Blob([JSON.stringify(report, null, 2)], {
      type: "application/json"
    });
    const downloadUrl = URL.createObjectURL(reportBlob);
    const downloadLink = document.createElement("a");
    downloadLink.href = downloadUrl;
    downloadLink.download = `phishdetector-report-${new Date().toISOString().slice(0, 10)}.json`;
    document.body.append(downloadLink);
    downloadLink.click();
    downloadLink.remove();
    window.setTimeout(() => URL.revokeObjectURL(downloadUrl), 0);
    reportStatus.textContent = "Report downloaded. It includes recent scan results and session totals.";
  } catch (error) {
    console.error("PhishDetector could not create the scan report.", error);
    reportStatus.textContent = "The report could not be created. Try again or check browser download permissions.";
  }
});

clearHistoryButton.addEventListener("click", () => {
  scanHistory.length = 0;
  historyList.replaceChildren();
  const emptyState = document.createElement("div");
  emptyState.className = "empty-state";
  emptyState.innerHTML = `<span class="empty-icon"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M3 12a9 9 0 1 0 2.64-6.36L3 8"/><path d="M3 3v5h5m4-1v5l3 2"/></svg></span><strong>No scans yet</strong><span>Your recent URL checks will appear here.</span>`;
  historyList.append(emptyState);
  clearHistoryButton.disabled = true;
  downloadReportButton.disabled = true;
  reportStatus.textContent = "Recent scan details cleared from memory. Session totals remain until you close or reload this page.";
});

document.querySelectorAll(".nav-link").forEach((link) => {
  link.addEventListener("click", () => {
    document.querySelectorAll(".nav-link").forEach((item) => item.classList.remove("active"));
    link.classList.add("active");
  });
});