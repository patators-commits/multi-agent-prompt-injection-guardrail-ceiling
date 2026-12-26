# Compositional Guardrail Impossibility Wall and Sharp Subspace Taint-Memory Threshold for Multi-Agent Prompt-Injection Defense

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25659664.svg)](https://doi.org/10.5281/zenodo.25659664)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization establishing:
1. `AICyberGuardrail.totalBenignPairs_eq`: exactly $2^{2n-1} + 2^{n-1}$ two-stage context pairs are benign;
2. `AICyberGuardrail.zero_bypass_provenance_ceiling`: any zero-bypass runtime monitor transmitting $M$ taint/provenance states across an agent boundary permits at most $M \cdot 2^n$ pairs (proving stateless local guardrails $M=1$ suffer exponential false lockouts);
3. `AICyberGuardrail.subspace_provenance_sharp_achievability`: an explicit $k$-bit ($M=2^k$) $\mathbb{F}_2$-subspace provenance monitor permits $(2^k + 1) \cdot 2^{n-1}$ benign pairs with zero bypasses.
