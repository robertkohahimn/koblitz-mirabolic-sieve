# A Mirabolic Fixed-Field Sieve for Koblitz's Conjecture

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.05006v1`](https://hexagonmath.org/abs/2612.05006)

## Headline Results (Pure Dedekind-Zeta ERH — Zero Artin Holomorphy, Zero Symmetric-Power RH)
1. **Mirabolic Fixed-Field Identity & Level $\theta = 1/4$ (Theorem 1.3):** Doubles the 25-year non-CM GRH level of distribution from $\theta = 1/8$ (and beats GRH+AHC's $\theta = 1/5$) to $\theta = 1/4$ via exact $|G_{d_2}|$-cancellation on mirabolic fixed fields $F_\ell = \mathbb{Q}(P_\ell)$.
2. **Sharp Koblitz Upper Bound, $P_6$ & $\omega \le 5$ (Theorem 1.4):** $\pi_E^{\mathrm{Kob}}(x) \le (8 + o(1)) C_E x/(\log x)^2$ (halving $16 C_E$); $P_6$ with exact closed-form constant $4\log 2 = 2.772588\dots$ (+50% margin); $\omega(\#E(\mathbb{F}_p)) \le 5$ with $c_\omega > 3.458$.
3. **World-Record $P_5$ Almost-Primes with Multiplicity (Theorem 1.5):** Smashes David–Wu's (2012) 14-year GRH record ($P_8 \to P_5$) with exact closed-form constant
   $$c_5 = \frac{8}{10315}(-63728\log 2 + 1859\log 3 + 45000\log 5 - 13440\log 7 - 1560\log 13) = 0.10841638\dots > 0.1084.$$
4. **Explicit Serre Cyclicity (Theorem 1.6):** $\pi_{\mathrm{cyc}}(x; E) = c_E \operatorname{Li}(x) + O_E(x^{5/6})$ with uniform least cyclic prime $p_{\mathrm{cyc}}(E) \ll (\log N_E)^4(\log\log(3N_E))^6$.

## Repository Layout & Verification
- `main.tex` — Complete single-pass `amsart` manuscript.
- `anc/verify_koblitz_mirabolic.py` — Pure standard-library 70-digit Python verification suite (**50,444 checks, 0 failures**). Run: `python3 anc/verify_koblitz_mirabolic.py`
- `lean/KoblitzMirabolic.lean` & `lean/lean-toolchain` — Standalone core Lean 4.33.1 formalization (**21 audited theorems**, 8 axiom-free, zero `sorry`, zero external imports, standard axioms only). Run: `cd lean && lean KoblitzMirabolic.lean`
