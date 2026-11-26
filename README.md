# Exact Dilogarithm Higher-Loop Collapse, All-Moments Gravitational-Clock Tauberian Law, and Matter-Content Sign Barrier in Null-Cone Quantum Gravity

**Author:** Lluis Eriksson  
**Target Preprint:** V. Chandrasekaran, *An algebraic quantization of gravity from the null cone* ([arXiv:2611.34924v1](https://arxiv.org/abs/2611.34924))  
**Licenses:** MIT (code, Lean 4 formalization, tests, certificates) / CC-BY-4.0 (manuscript & figures)  
**AI Disclosure:** Authored by Lluis Eriksson with AI-assisted formal verification, exact-arithmetic software generation, and mathematical drafting (Google Antigravity).

## Main Results

1. **Theorem 1 — Exact Higher-Loop Collapse, Planckian Cusps, Clausen–Bernoulli Brackets, and UV Cutoff Matching (Eqs. 4.33–4.34):**
   - For $s = A/(4G_N\hbar) \ge 1/\pi$, $\operatorname{Re}\mathcal{A}(s) = \frac{\pi^2}{12s^2} - \frac{\pi}{2s^3} + \frac{1}{2s^4}$ **identically** (zero perturbative corrections at $O(G_N^5)$ and above).
   - At every Planckian resonance $s_m = 1/(\pi m)$ ($m \ge 1$), $\operatorname{Re}\mathcal{A}(s)$ exhibits a $C^0$ cusp with exact first-derivative jump $-\pi^5 m^4$.
   - For $\operatorname{Im}\mathcal{A}(s)$, a strictly negative convergent Clausen–Bernoulli remainder series gives certified non-asymptotic two-sided rational brackets across all $s > 1/\pi$, and matching to Eq. (4.34) yields the exact UV mode cutoff $N_{\mathrm{eff}}(s) = \frac{1}{2}e^{1-\gamma_E} s \approx 0.7631026\,s$.
2. **Theorem 2 — All-Moments $\mathrm{Beta}(\alpha,1)$ Clock Law, Golden-Ratio Variance Ceiling, Finite-$\ell$ Envelope, and Matter-Content Sign Barrier (Eqs. 5.56–5.69 & Footnote 23):**
   - Generalizes Footnote 23 ($p=2$) to all real moments $p > 0$: $\mu_p = \alpha/(\alpha+p)$ ($\alpha = q/(1-q)$).
   - Proves the universal clock-variance ceiling $\operatorname{Var}_\infty(\hat{\bar{u}}_*/\ell) \le \varphi^{-5} = (5\sqrt{5}-11)/2 \approx 0.090170$ (unique maximum at $\alpha_* = \varphi^{-1}$).
   - Upgrades $o(\log\langle\hat{s}\rangle)$ to an explicit non-asymptotic finite-$\ell$ two-sided entropy envelope.
   - Audits pure 4D gravity ($q = 257/302$, $x^2 = 257/347$, $\operatorname{Var} = 520425/31647788$) and proves a sharp **Matter-Content Sign Barrier**: any 4D theory with $c_{\mathrm{mass}} \le -1/2$ (including pure Einstein–Yang--Mills for all $n_V \ge 20$, such as $SU(5)$, $SO(10)$, and $E_8$) cannot admit a power-law clock trace with $q \in (0,1)$.
3. **Theorem 3 — Optimal Focusing Entropy Prefactor, Sharpened Symplectic-Area Bound, and Exponential Shear-Correlator UV Bounds (Eqs. 5.76–5.77 & Appendix D.3):**
   - Optimizes the focusing entropy prefactor from linear $1 + \frac{\pi^4}{15}C$ to $\frac{4\pi}{3\cdot 5^{1/4}}C^{1/4}$ ($2.68\times$ sharper at $C=1$, $73.4\times$ at $C=100$).
   - Strictly tightens the symplectic-area bound from $e(1+\log R)$ to $R$ ($1 \le R \le e$) and $e\log R$ ($R > e$).
   - Proves exact exponential UV-cutoff error bounds on the two-sided shear and Raychaudhuri area-fluctuation correlators.

## Reproducibility

```bash
# 1. Constructive Lean 4.35.0 formalization (18 theorems, 0 sorry, 0 Classical.choice)
cd lean && lake build

# 2. AST-audited zero-float exact rational verifier (16 SHA-256 certificates)
python verification/verify_paper103.py

# 3. Adversarial & certificate integrity test suite (66 tests)
pytest -q tests/test_verify_paper103.py

# 4. Regenerate 300-DPI figures & compile manuscript
python scripts/generate_figures.py
cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```
