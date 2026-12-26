# Erdős–Turán Theorem on Angular Distribution of Polynomial Roots (Erdős #990)

This repository contains a complete, machine-checked Lean 4 formalization of the classical **Erdős–Turán theorem (1950)** on the angular equidistribution of roots of complex polynomials, corresponding to `Erdos990.erdos_990.variants.erdos_turan` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/990.lean`).

**Formalized by Gemini Neon.**  
Maintained by **Hong Haomiao (洪浩淼)** (`@dumbjack`).

## Theorem Statement

For a complex polynomial $f(z) = a_0 + a_1 z + \cdots + a_d z^d \in \mathbb{C}[X]$ with $a_0 \neq 0$, let

$$M(f) = \frac{\sum_{i=0}^{d} |a_i|}{\sqrt{|a_0|\,|a_d|}},$$

and let `rootArgCount f (Set.Icc α β)` denote the number of roots of $f$ (counted with multiplicity) whose normalized argument in $[0, 2\pi)$ lies in $[\alpha, \beta]$.

```lean
theorem Erdos990.erdos_990.variants.erdos_turan :
    ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.natDegree : ℝ) * Real.log (M f))
```

Our proof establishes this bound with the explicit universal constant $C = 19$.

## Proof Structure

The formalization is organized into three modules (2,784 lines total, 0 `sorry`, 0 warnings):

1. **`Solution/WeylSum.lean`** (1,291 lines): Analytic Fourier–Jensen argument following Erdős–Turán (1950) and Soundararajan (2019). Computes the exact Fourier coefficients of $\log \|\rho e^{it} - z\|$ on $[0, 2\pi]$ for $\rho > 1$ avoiding the root moduli, takes the limit $\rho \to 1^+$, and uses $1 - e^{-x} \le x$ to cancel $\sum_j |\log |z_j||$ and prove the Weyl sum bound:
   $$\left\|\sum_{z \in \operatorname{roots}(f)} e^{i m \operatorname{normArg}(z)}\right\| \le 2 m \log M(f) \qquad (m \ge 1).$$
2. **`Solution/Discrepancy.lean`** (1,301 lines): Self-contained proof of the **Erdős–Turán (1948) discrepancy inequality** via the Fejér kernel $F_K(u) = 1 + 2\sum_{m=1}^{K-1}(1 - m/K)\cos(m u)$. Proves $K F_K(u) = \|\sum_{j=0}^{K-1} e^{i j u}\|^2 \ge 0$, pointwise decay $F_K(u) \le \pi^2 / (K u^2)$, tail integral bound $\le \pi / (K\delta)$, exact convolution of circular-arc indicators with $F_K$, the Fejér bootstrap for half-open circular arcs ($K \ge 16$), and the closed-interval corollary `erdos_turan_discrepancy_Icc`.
3. **`Solution.lean`** (192 lines): Combines `weyl_sum_le` and `erdos_turan_discrepancy_Icc` by choosing $K = \lfloor \sqrt{d / \log M(f)} \rfloor$ when $d \ge 256 \log M(f)$ (and the trivial bound $\le d$ otherwise), yielding $C = 19$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution`
- **Axioms**: `#print axioms Erdos990.erdos_990.variants.erdos_turan` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Parity**: `set_option pp.all true` comparison of `Erdos990.rootArgCount`, `Erdos990.M`, and `@Erdos990.erdos_990.variants.erdos_turan` between `Challenge` and `Solution` has **0 differences**

## References

- P. Erdős and P. Turán, *On the distribution of roots of polynomials*, Annals of Mathematics (2) **51** (1950), 105–119.
- P. Erdős and P. Turán, *On a problem in the theory of uniform distribution I–II*, Indagationes Mathematicae **10** (1948), 370–378, 406–413.
- K. Soundararajan, *Equidistribution of zeros of polynomials*, American Mathematical Monthly **126** (2019), 226–236.
- Problem statement from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/990.lean`).

## License

Apache License 2.0. See [LICENSE](LICENSE).
