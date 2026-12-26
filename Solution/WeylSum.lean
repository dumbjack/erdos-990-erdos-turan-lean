/-
Copyright 2026 Hong Haomiao (dumbjack) & Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Polynomial Finset Filter Topology

open scoped Real

namespace Erdos990

open scoped Classical in
/--
The number of roots of `f`, counted with multiplicity, whose argument lies in `I`. The argument
is normalised to `[0, 2π)`.
-/
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

/--
For $f = a_0 + \cdots + a_dx^d$, the quantity
$M=\frac{\lvert a_0\rvert+\cdots +\lvert a_d\rvert}{(\lvert a_0\rvert\lvert a_d\rvert)^{1/2}}$.
-/
noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

/-- Argument of a complex number normalized to `[0, 2π)`. -/
noncomputable def normArg (z : ℂ) : ℝ :=
  if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z

lemma normArg_nonneg (z : ℂ) : 0 ≤ normArg z := by
  unfold normArg
  split_ifs with h
  · linarith [Complex.neg_pi_lt_arg z]
  · linarith

lemma normArg_lt_two_pi (z : ℂ) : normArg z < 2 * π := by
  unfold normArg
  split_ifs with h
  · linarith
  · linarith [Complex.arg_le_pi z, Real.pi_pos]

lemma exp_normArg_mul_I (z : ℂ) :
    Complex.exp ((normArg z : ℂ) * Complex.I) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  unfold normArg
  split_ifs with h
  · push_cast
    rw [add_mul, Complex.exp_add]
    have h2pi : Complex.exp ((2 * (π : ℂ)) * Complex.I) = 1 := by
      simpa [mul_assoc] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  · rfl

lemma norm_mul_exp_normArg_eq (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) = z := by
  rw [exp_normArg_mul_I]
  exact Complex.norm_mul_exp_arg_mul_I z

/-! ### Elementary Fourier integrals of `log ‖1 - a e^{i(t - θ)}‖` -/

/-- Orthogonality of `e^{i k t}` on `[0, 2π]` for nonzero integers `k`. -/
lemma integral_exp_int_mul_I_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) = 0 := by
  have hc : ((k : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hrew : (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
      (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ))) := by
    ext t; congr 1; ring
  rw [hrew, integral_exp_mul_complex hc]
  have h2pi : Complex.exp (((k : ℂ) * Complex.I) * (2 * (π : ℂ))) = 1 := by
    have : ((k : ℂ) * Complex.I) * (2 * (π : ℂ)) = (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  push_cast
  simp [h2pi]

/-- Integral of `cos(n * (t - θ)) * e^{-i m t}` over `[0, 2π]` for `n ≥ 1`, `m : ℕ`. -/
lemma integral_cos_mul_exp_neg_I (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (θ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π),
      (Real.cos ((n : ℝ) * (t - θ)) : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
    if n = m then (π : ℂ) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) else 0 := by
  have hfun : ∀ t : ℝ,
      (Real.cos ((n : ℝ) * (t - θ)) : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (((-((n : ℤ) + (m : ℤ)) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
    intro t
    have hcos : (Real.cos ((n : ℝ) * (t - θ)) : ℂ) =
        (Complex.exp (((n : ℂ) * ((t : ℂ) - (θ : ℂ))) * Complex.I) +
         Complex.exp (-(((n : ℂ) * ((t : ℂ) - (θ : ℂ))) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    rw [hcos, add_div, add_mul]
    congr 1
    · rw [div_eq_mul_inv, mul_comm _ (2⁻¹ : ℂ), mul_assoc, ← Complex.exp_add]
      have h1 : (1 / 2 : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) =
          (2 : ℂ)⁻¹ * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I) +
            (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
        rw [Complex.exp_add]; ring
      rw [h1]
      congr 2
      push_cast
      ring
    · rw [div_eq_mul_inv, mul_comm _ (2⁻¹ : ℂ), mul_assoc, ← Complex.exp_add]
      have h2 : (1 / 2 : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (((-((n : ℤ) + (m : ℤ)) : ℤ) : ℂ) * (t : ℂ) * Complex.I) =
          (2 : ℂ)⁻¹ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I +
            ((-((n : ℤ) + (m : ℤ)) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
        rw [Complex.exp_add]; ring
      rw [h2]
      congr 2
      push_cast
      ring
  simp_rw [hfun]
  have hint1 : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp (((-((n : ℤ) + (m : ℤ)) : ℤ) : ℂ) * (t : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * π) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_ne : (-((n : ℤ) + (m : ℤ)) : ℤ) ≠ 0 := by omega
  rw [integral_exp_int_mul_I_eq_zero hsum_ne, mul_zero, add_zero]
  split_ifs with hnm
  · subst hnm
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    ring
  · have hdiff_ne : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
    rw [integral_exp_int_mul_I_eq_zero hdiff_ne, mul_zero]

/-- Series identity: for `0 ≤ a < 1`, `-log ‖1 - a e^{i φ}‖ = ∑_{k=0}^∞ (a^{k+1}/(k+1)) cos((k+1)φ)`. -/
lemma hasSum_cos_neg_log_norm_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (φ : ℝ) :
    HasSum (fun k : ℕ => a ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * φ))
      (-Real.log ‖1 - (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖) := by
  set z : ℂ := (a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ha1
  have hsum := Complex.hasSum_taylorSeries_neg_log' hz
  have hre := Complex.reCLM.hasSum hsum
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at hre
  convert hre using 1
  ext k
  have hpow : z ^ (k + 1) =
      ((a ^ (k + 1) : ℝ) : ℂ) * Complex.exp ((((k + 1 : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [hpow, show ((k : ℂ) + 1) = (((k + 1 : ℝ) : ℂ)) by push_cast; rfl,
    mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Exact Fourier integral of `log ‖1 - a e^{i(t - θ)}‖ * e^{-i m t}` on `[0, 2π]` for `0 ≤ a < 1`. -/
lemma integral_log_norm_one_sub_mul_exp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (m : ℕ) (θ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π),
      (Real.log ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
        Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
    if 1 ≤ m then
      -(π : ℂ) * ((a : ℂ) ^ m / (m : ℂ)) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
    else 0 := by
  -- Use partial sums of the uniformly convergent series for `log ‖1 - a e^{i(t - θ)}‖`
  set F : ℝ → ℂ := fun t =>
    (Real.log ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
      Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))
  set g : ℕ → ℝ → ℂ := fun k t =>
    -((a ^ (k + 1) / (k + 1 : ℝ) : ℝ) : ℂ) *
      ((Real.cos ((k + 1 : ℝ) * (t - θ)) : ℂ) *
        Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
  set S : ℕ → ℝ → ℂ := fun N t => ∑ k ∈ Finset.range N, g k t
  have hF_cont : Continuous F := by
    have hne : ∀ t : ℝ, 1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro t h0
      have h1 : ‖(1 : ℂ)‖ = ‖(a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp h0]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    have hnorm_ne : ∀ t : ℝ,
        ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ ≠ 0 :=
      fun t => norm_ne_zero_iff.mpr (hne t)
    exact (Complex.continuous_ofReal.comp
      ((continuous_norm.comp (by fun_prop)).log hnorm_ne)).mul (by fun_prop)
  -- Partial sum integral stabilizes for `N > m`
  have hS_int : ∀ N : ℕ, m < N →
      (∫ t in (0 : ℝ)..(2 * π), S N t) =
      if 1 ≤ m then
        -(π : ℂ) * ((a : ℂ) ^ m / (m : ℂ)) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
      else 0 := by
    intro N hN
    have hsum_int : ∀ s : Finset ℕ,
        (∫ t in (0 : ℝ)..(2 * π), ∑ k ∈ s, g k t) =
        ∑ k ∈ s, ∫ t in (0 : ℝ)..(2 * π), g k t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : IntervalIntegrable (g a) MeasureTheory.volume 0 (2 * π) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have h2 : IntervalIntegrable (fun t => ∑ k ∈ s, g k t) MeasureTheory.volume 0 (2 * π) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        rw [intervalIntegral.integral_add h1 h2, ih]
    simp only [S]
    rw [hsum_int]
    have hterm : ∀ k ∈ Finset.range N,
        (∫ t in (0 : ℝ)..(2 * π), g k t) =
        if k + 1 = m then
          -(π : ℂ) * ((a : ℂ) ^ m / (m : ℂ)) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
        else 0 := by
      intro k _
      simp only [g]
      have hkm_int := integral_cos_mul_exp_neg_I (k + 1) (by omega) m θ
      simp only [Nat.cast_add, Nat.cast_one] at hkm_int
      rw [intervalIntegral.integral_const_mul, hkm_int]
      split_ifs with hkm
      · subst hkm
        push_cast
        ring
      · ring
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hm
    · rw [Finset.sum_eq_single (m - 1)]
      · have : m - 1 + 1 = m := by omega
        simp [this]
      · intro k _ hk
        have : k + 1 ≠ m := by omega
        simp [this]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega
    · apply Finset.sum_eq_zero
      intro k _
      have : k + 1 ≠ m := by omega
      simp [this]
  -- Uniform error bound: `‖F t - S N t‖ ≤ a ^ (N + 1) / (1 - a)`
  have herr : ∀ N : ℕ, ∀ t : ℝ, ‖F t - S N t‖ ≤ a ^ (N + 1) / (1 - a) := by
    intro N t
    have hsum := (hasSum_cos_neg_log_norm_one_sub ha0 ha1 (t - θ)).neg
    rw [neg_neg] at hsum
    have htail : HasSum (fun j : ℕ => -(a ^ (j + N + 1) / (j + N + 1 : ℝ) *
        Real.cos ((j + N + 1 : ℝ) * (t - θ))))
        (Real.log ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ -
          ∑ k ∈ Finset.range N, -(a ^ (k + 1) / (k + 1 : ℝ) *
            Real.cos ((k + 1 : ℝ) * (t - θ)))) := by
      have h1 := (hasSum_nat_add_iff' N).mpr hsum
      convert h1 using 1
      ext j
      push_cast
      ring_nf
    have hdiff_eq : F t - S N t =
        ((Real.log ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖ -
          ∑ k ∈ Finset.range N, -(a ^ (k + 1) / (k + 1 : ℝ) *
            Real.cos ((k + 1 : ℝ) * (t - θ))) : ℝ) : ℂ) *
        Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) := by
      have hS_eq : S N t = ((∑ k ∈ Finset.range N, -(a ^ (k + 1) / (k + 1 : ℝ) *
          Real.cos ((k + 1 : ℝ) * (t - θ))) : ℝ) : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) := by
        simp only [S, g]
        push_cast
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hS_eq]
      simp only [F, ← sub_mul]
      push_cast
      rfl
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp1 : ‖Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))‖ = 1 := by
      have : -((m : ℂ) * (t : ℂ) * Complex.I) = (((-(m * t) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
    have hgeom : HasSum (fun j : ℕ => a ^ (N + 1) * a ^ j) (a ^ (N + 1) / (1 - a)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_lt_one ha0 ha1).mul_left (a ^ (N + 1))
    have hle : ∀ j : ℕ, ‖-(a ^ (j + N + 1) / (j + N + 1 : ℝ) *
        Real.cos ((j + N + 1 : ℝ) * (t - θ)))‖ ≤ a ^ (N + 1) * a ^ j := by
      intro j
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (pow_nonneg ha0 _), abs_of_pos (by positivity : (0 : ℝ) < (j + N + 1 : ℝ))]
      have h1 : a ^ (j + N + 1) / (j + N + 1 : ℝ) ≤ a ^ (j + N + 1) :=
        div_le_self (pow_nonneg ha0 _) (by linarith : (1 : ℝ) ≤ (j + N + 1 : ℝ))
      have h2 : |Real.cos ((j + N + 1 : ℝ) * (t - θ))| ≤ 1 := Real.abs_cos_le_one _
      calc a ^ (j + N + 1) / (j + N + 1 : ℝ) * |Real.cos ((j + N + 1 : ℝ) * (t - θ))|
          ≤ a ^ (j + N + 1) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg ha0 _)
        _ = a ^ (N + 1) * a ^ j := by rw [mul_one, ← pow_add]; congr 1; omega
    have hnorm_sum := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      hle hgeom.summable)
    rw [htail.tsum_eq] at hnorm_sum
    rw [Real.norm_eq_abs] at hnorm_sum
    exact hnorm_sum.trans ((Summable.tsum_le_tsum hle
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom.summable)
      hgeom.summable).trans_eq hgeom.tsum_eq)
  -- Conclude via `ε > 0`
  set L : ℂ := if 1 ≤ m then
    -(π : ℂ) * ((a : ℂ) ^ m / (m : ℂ)) * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
  else 0
  have hzero : ‖(∫ t in (0 : ℝ)..(2 * π), F t) - L‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    have htend : Tendsto (fun N : ℕ => (2 * π) * (a ^ (N + 1) / (1 - a))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => a ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp (tendsto_add_atTop_nat 1)
      simpa using (h1.div_const (1 - a)).const_mul (2 * π)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    set N : ℕ := max N₀ (m + 1)
    have hNm : m < N := by omega
    rw [← hS_int N hNm]
    have hintF : IntervalIntegrable F MeasureTheory.volume 0 (2 * π) :=
      hF_cont.intervalIntegrable _ _
    have hintS : IntervalIntegrable (S N) MeasureTheory.volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_sub hintF hintS]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (f := fun t => F t - S N t) (C := a ^ (N + 1) / (1 - a)) (fun t _ => herr N t)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbound
    have hlt := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have : 0 < 1 - a := by linarith
      positivity)] at hlt
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Real `m = 0` corollary: `∫_0^{2π} log ‖1 - a e^{i(t - θ)}‖ dt = 0` for `0 ≤ a < 1`. -/
lemma integral_log_norm_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (θ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π),
      Real.log ‖1 - (a : ℂ) * Complex.exp (((t - θ : ℝ) : ℂ) * Complex.I)‖) = 0 := by
  have h := integral_log_norm_one_sub_mul_exp ha0 ha1 0 θ
  simp at h
  rw [intervalIntegral.integral_ofReal] at h
  simpa [Complex.ofReal_sub] using Complex.ofReal_eq_zero.mp h

/-! ### Fourier integrals of `log ‖ρ e^{i t} - z‖` for `‖z‖ ≠ ρ` -/

lemma integral_log_norm_circle_sub {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz0 : z ≠ 0) (hzρ : ‖z‖ ≠ ρ) :
    (∫ t in (0 : ℝ)..(2 * π),
      Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖) =
    2 * π * max (Real.log ρ) (Real.log ‖z‖) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rcases lt_or_gt_of_ne hzρ with hlt | hgt
  · -- `‖z‖ < ρ`
    have ha0 : 0 ≤ ‖z‖ / ρ := div_nonneg hzn.le hρ.le
    have ha1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hlt
    have hfun : ∀ t : ℝ,
        Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ =
        Real.log ρ + Real.log ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)‖ := by
      intro t
      have hfac : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z =
          ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            (1 - ((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_one]
        congr 1
        have h1 : ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            (((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)) =
            (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) := by
          push_cast
          have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
          calc (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
                ((‖z‖ : ℂ) / (ρ : ℂ) * Complex.exp (((normArg z : ℂ) - (t : ℂ)) * Complex.I))
              = ((ρ : ℂ) * ((‖z‖ : ℂ) / (ρ : ℂ))) *
                (Complex.exp ((t : ℂ) * Complex.I) *
                  Complex.exp (((normArg z : ℂ) - (t : ℂ)) * Complex.I)) := by ring
            _ = (‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I +
                  ((normArg z : ℂ) - (t : ℂ)) * Complex.I) := by
                rw [mul_div_cancel₀ _ hρc, Complex.exp_add]
            _ = (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) := by congr 2; ring
        rw [h1, norm_mul_exp_normArg_eq]
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.log_mul hρ.ne']
      intro h0
      have h1 : ‖(1 : ℂ)‖ = ‖((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    have hconj : ∀ t : ℝ,
        ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)‖ =
        ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
      intro t
      rw [← Complex.norm_conj]
      congr 1
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      congr 3
      push_cast
      ring
    simp_rw [hfun, hconj]
    have hint : IntervalIntegrable
        (fun t : ℝ => Real.log ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖)
        MeasureTheory.volume 0 (2 * π) := by
      apply Continuous.intervalIntegrable
      refine (continuous_norm.comp (by fun_prop)).log fun t => norm_ne_zero_iff.mpr fun h0 => ?_
      have h1 : ‖(1 : ℂ)‖ = ‖((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp h0]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    rw [intervalIntegral.integral_add intervalIntegrable_const hint,
      integral_log_norm_one_sub ha0 ha1 (normArg z), add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      max_eq_left (Real.log_le_log hzn hlt.le)]
  · -- `ρ < ‖z‖`
    have ha0 : 0 ≤ ρ / ‖z‖ := div_nonneg hρ.le hzn.le
    have ha1 : ρ / ‖z‖ < 1 := (div_lt_one hzn).mpr hgt
    have hfun : ∀ t : ℝ,
        Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ =
        Real.log ‖z‖ + Real.log ‖1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
      intro t
      have hfac : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z =
          (-z) * (1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, add_comm]
        rw [sub_eq_add_neg]
        congr 1
        have h1 : z * (((ρ / ‖z‖ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)) =
            (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
          conv_lhs => arg 1; rw [← norm_mul_exp_normArg_eq z]
          push_cast
          have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
          calc (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) *
                ((ρ : ℂ) / (‖z‖ : ℂ) * Complex.exp (((t : ℂ) - (normArg z : ℂ)) * Complex.I))
              = ((‖z‖ : ℂ) * ((ρ : ℂ) / (‖z‖ : ℂ))) *
                (Complex.exp ((normArg z : ℂ) * Complex.I) *
                  Complex.exp (((t : ℂ) - (normArg z : ℂ)) * Complex.I)) := by ring
            _ = (ρ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I +
                  ((t : ℂ) - (normArg z : ℂ)) * Complex.I) := by
                rw [mul_div_cancel₀ _ hzc, Complex.exp_add]
            _ = (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by congr 2; ring
        exact h1.symm
      rw [hfac, norm_mul, norm_neg, Real.log_mul hzn.ne']
      intro h0
      have h1 : ‖(1 : ℂ)‖ = ‖((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    simp_rw [hfun]
    have hint : IntervalIntegrable
        (fun t : ℝ => Real.log ‖1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖)
        MeasureTheory.volume 0 (2 * π) := by
      apply Continuous.intervalIntegrable
      refine (continuous_norm.comp (by fun_prop)).log fun t => norm_ne_zero_iff.mpr fun h0 => ?_
      have h1 : ‖(1 : ℂ)‖ = ‖((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp h0]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    rw [intervalIntegral.integral_add intervalIntegrable_const hint,
      integral_log_norm_one_sub ha0 ha1 (normArg z), add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      max_eq_right (Real.log_le_log hρ hgt.le)]

lemma integral_log_norm_circle_sub_mul_exp {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz0 : z ≠ 0)
    (hzρ : ‖z‖ ≠ ρ) {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * π),
      (Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ : ℂ) *
        Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
    -(π : ℂ) * (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m / (m : ℂ)) *
      Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hconst_int : ∀ c : ℝ,
      (∫ t in (0 : ℝ)..(2 * π),
        (c : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) = 0 := by
    intro c
    rw [intervalIntegral.integral_const_mul]
    have hrew : (fun t : ℝ => Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
        (fun t : ℝ => Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I)) := by
      ext t; push_cast; congr 1; ring
    rw [hrew, integral_exp_int_mul_I_eq_zero (by omega), mul_zero]
  rcases lt_or_gt_of_ne hzρ with hlt | hgt
  · have ha0 : 0 ≤ ‖z‖ / ρ := div_nonneg hzn.le hρ.le
    have ha1 : ‖z‖ / ρ < 1 := (div_lt_one hρ).mpr hlt
    have hmin : min (‖z‖ / ρ) (ρ / ‖z‖) = ‖z‖ / ρ :=
      min_eq_left (ha1.le.trans ((one_le_div hzn).mpr hlt.le))
    have hfun : ∀ t : ℝ,
        (Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) =
        (Real.log ρ : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) +
        (Real.log ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) := by
      intro t
      have hfac : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z =
          ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            (1 - ((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_one]
        congr 1
        have h1 : ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            (((‖z‖ / ρ : ℝ) : ℂ) * Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)) =
            (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) := by
          push_cast
          have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
          calc (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
                ((‖z‖ : ℂ) / (ρ : ℂ) * Complex.exp (((normArg z : ℂ) - (t : ℂ)) * Complex.I))
              = ((ρ : ℂ) * ((‖z‖ : ℂ) / (ρ : ℂ))) *
                (Complex.exp ((t : ℂ) * Complex.I) *
                  Complex.exp (((normArg z : ℂ) - (t : ℂ)) * Complex.I)) := by ring
            _ = (‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I +
                  ((normArg z : ℂ) - (t : ℂ)) * Complex.I) := by
                rw [mul_div_cancel₀ _ hρc, Complex.exp_add]
            _ = (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) := by congr 2; ring
        rw [h1, norm_mul_exp_normArg_eq]
      have hconj : ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((normArg z - t : ℝ) : ℂ) * Complex.I)‖ =
          ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← Complex.norm_conj]
        congr 1
        simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
        congr 3
        push_cast
        ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, hconj, Real.log_mul hρ.ne']
      · push_cast; ring
      · intro h0
        have h1 : ‖(1 : ℂ)‖ = ‖((‖z‖ / ρ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
          rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
        simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        linarith
    simp_rw [hfun]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (Real.log ρ : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (Real.log ‖1 - ((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * π) := by
      apply Continuous.intervalIntegrable
      refine (Complex.continuous_ofReal.comp ((continuous_norm.comp (by fun_prop)).log
        fun t => norm_ne_zero_iff.mpr fun h0 => ?_)).mul (by fun_prop)
      have h1 : ‖(1 : ℂ)‖ = ‖((‖z‖ / ρ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp h0]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    rw [intervalIntegral.integral_add hint1 hint2, hconst_int, zero_add,
      integral_log_norm_one_sub_mul_exp ha0 ha1 m (normArg z),
      ite_eq_left_iff.mpr (fun h => absurd hm h), hmin]
  · have ha0 : 0 ≤ ρ / ‖z‖ := div_nonneg hρ.le hzn.le
    have ha1 : ρ / ‖z‖ < 1 := (div_lt_one hzn).mpr hgt
    have hmin : min (‖z‖ / ρ) (ρ / ‖z‖) = ρ / ‖z‖ :=
      min_eq_right (ha1.le.trans ((one_le_div hρ).mpr hgt.le))
    have hfun : ∀ t : ℝ,
        (Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) =
        (Real.log ‖z‖ : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) +
        (Real.log ‖1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) := by
      intro t
      have hfac : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z =
          (-z) * (1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
        congr 1
        have h1 : z * (((ρ / ‖z‖ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)) =
            (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
          conv_lhs => arg 1; rw [← norm_mul_exp_normArg_eq z]
          push_cast
          have hzc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
          calc (‖z‖ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I) *
                ((ρ : ℂ) / (‖z‖ : ℂ) * Complex.exp (((t : ℂ) - (normArg z : ℂ)) * Complex.I))
              = ((‖z‖ : ℂ) * ((ρ : ℂ) / (‖z‖ : ℂ))) *
                (Complex.exp ((normArg z : ℂ) * Complex.I) *
                  Complex.exp (((t : ℂ) - (normArg z : ℂ)) * Complex.I)) := by ring
            _ = (ρ : ℂ) * Complex.exp ((normArg z : ℂ) * Complex.I +
                  ((t : ℂ) - (normArg z : ℂ)) * Complex.I) := by
                rw [mul_div_cancel₀ _ hzc, Complex.exp_add]
            _ = (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by congr 2; ring
        exact h1.symm
      rw [hfac, norm_mul, norm_neg, Real.log_mul hzn.ne']
      · push_cast; ring
      · intro h0
        have h1 : ‖(1 : ℂ)‖ = ‖((ρ / ‖z‖ : ℝ) : ℂ) *
            Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
          rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
        simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        linarith
    simp_rw [hfun]
    have hint1 : IntervalIntegrable
        (fun t : ℝ => (Real.log ‖z‖ : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable
        (fun t : ℝ => (Real.log ‖1 - ((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ : ℂ) *
          Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
        MeasureTheory.volume 0 (2 * π) := by
      apply Continuous.intervalIntegrable
      refine (Complex.continuous_ofReal.comp ((continuous_norm.comp (by fun_prop)).log
        fun t => norm_ne_zero_iff.mpr fun h0 => ?_)).mul (by fun_prop)
      have h1 : ‖(1 : ℂ)‖ = ‖((ρ / ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((t - normArg z : ℝ) : ℂ) * Complex.I)‖ := by
        rw [sub_eq_zero.mp h0]
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      linarith
    rw [intervalIntegral.integral_add hint1 hint2, hconst_int, zero_add,
      integral_log_norm_one_sub_mul_exp ha0 ha1 m (normArg z),
      ite_eq_left_iff.mpr (fun h => absurd hm h), hmin]

/-! ### Polynomial factorization and the Weyl sum bound `|∑ e^{i m θ_j}| ≤ 2 m log M(f)` -/

lemma M_ge_two {f : ℂ[X]} (h0 : f.coeff 0 ≠ 0) (hd : 1 ≤ f.natDegree) :
    2 ≤ M f := by
  have hf0 : f ≠ 0 := fun h => h0 (by simp [h])
  have hld : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have ha0 : 0 < ‖f.coeff 0‖ := norm_pos_iff.mpr h0
  have had : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr hld
  have hden : 0 < Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) := Real.sqrt_pos.mpr (mul_pos ha0 had)
  unfold M
  rw [le_div_iff₀ hden]
  have hsum : ‖f.coeff 0‖ + ‖f.leadingCoeff‖ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ := by
    have h0m : (0 : ℕ) ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hdm : f.natDegree ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hne : (0 : ℕ) ≠ f.natDegree := by omega
    have hsub : ({0, f.natDegree} : Finset ℕ) ⊆ Finset.range (f.natDegree + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc ‖f.coeff 0‖ + ‖f.leadingCoeff‖
        = ∑ i ∈ ({0, f.natDegree} : Finset ℕ), ‖f.coeff i‖ := by
          rw [Finset.sum_pair hne, Polynomial.leadingCoeff]
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have hamgm : 2 * Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) ≤ ‖f.coeff 0‖ + ‖f.leadingCoeff‖ := by
    have hsq : (Real.sqrt ‖f.coeff 0‖ - Real.sqrt ‖f.leadingCoeff‖) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ha0.le, Real.sq_sqrt had.le] at hsq
    have hmul : Real.sqrt ‖f.coeff 0‖ * Real.sqrt ‖f.leadingCoeff‖ =
        Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖) := (Real.sqrt_mul ha0.le _).symm
    nlinarith
  linarith

lemma log_M_pos {f : ℂ[X]} (h0 : f.coeff 0 ≠ 0) (hd : 1 ≤ f.natDegree) :
    0 < Real.log (M f) :=
  Real.log_pos (by linarith [M_ge_two h0 hd])

private lemma norm_multiset_prod_eq (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [ih]

private lemma multiset_prod_ne_zero {α : Type*} [CommRing α] [IsDomain α]
    {s : Multiset α} (h : ∀ x ∈ s, x ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (h a (Multiset.mem_cons_self _ _))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

lemma eval_eq_leadingCoeff_mul_prod_roots (f : ℂ[X]) (z : ℂ) :
    f.eval z = f.leadingCoeff * (f.roots.map (fun w => z - w)).prod :=
  (IsAlgClosed.splits f).eval_eq_prod_roots z

lemma norm_coeff_zero_eq_mul_prod_roots (f : ℂ[X]) :
    ‖f.coeff 0‖ = ‖f.leadingCoeff‖ * (f.roots.map (fun w => ‖w‖)).prod := by
  have h := eval_eq_leadingCoeff_mul_prod_roots f 0
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_multiset_prod_eq, Multiset.map_map] at hn
  convert hn using 3
  ext w
  simp

/-- Core Erdős–Turán (1950) / Soundararajan Weyl-sum bound:
for `f(0) ≠ 0`, `deg f ≥ 1`, and `m ≥ 1`,
`‖∑_{z ∈ roots(f)} e^{i m arg(z)}‖ ≤ 2 m log M(f)`. -/
theorem weyl_sum_le {f : ℂ[X]} (h0 : f.coeff 0 ≠ 0) (hd : 1 ≤ f.natDegree)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖(f.roots.map (fun z => Complex.exp ((m : ℂ) * (normArg z : ℂ) * Complex.I))).sum‖ ≤
      2 * (m : ℝ) * Real.log (M f) := by
  have hf0 : f ≠ 0 := fun h => h0 (by simp [h])
  have hld : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have ha0 : 0 < ‖f.coeff 0‖ := norm_pos_iff.mpr h0
  have had : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr hld
  have hroots_ne : ∀ z ∈ f.roots, z ≠ 0 := by
    intro z hz hzeq
    subst hzeq
    exact h0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using (Polynomial.mem_roots hf0).mp hz)
  have hroots_card : f.roots.card = f.natDegree :=
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  set S : ℝ := ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖
  have hS_pos : 0 < S := by
    have h0m : (0 : ℕ) ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le ha0 (Finset.single_le_sum (fun _ _ => norm_nonneg _) h0m)
  -- Step 1: For every `ρ > 1` avoiding `{‖z‖ : z ∈ f.roots}`, prove the damped Fourier bound
  have hdamped_rho : ∀ ρ : ℝ, 1 < ρ → (∀ z ∈ f.roots, ‖z‖ ≠ ρ) →
      ‖(f.roots.map (fun z =>
        (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m) *
          Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖ ≤
      2 * (m : ℝ) * (Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ -
        (f.roots.map (fun z => max (Real.log ρ) (Real.log ‖z‖))).sum) := by
    intro ρ hρ1 hρ_avoid
    have hρ : 0 < ρ := by linarith
    -- For every `t`, `0 < ‖f(ρ e^{it})‖ ≤ ρ^d * S`
    have hfeval_ne : ∀ t : ℝ, f.eval ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
      intro t
      rw [eval_eq_leadingCoeff_mul_prod_roots]
      refine mul_ne_zero hld (multiset_prod_ne_zero fun w hw => ?_)
      rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
      intro heq
      have hn : ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ‖z‖ := by
        rw [sub_eq_zero.mp heq]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at hn
      exact hρ_avoid z hz hn.symm
    have hfeval_le : ∀ t : ℝ,
        ‖f.eval ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ ρ ^ f.natDegree * S := by
      intro t
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ i ∈ Finset.range (f.natDegree + 1),
              f.coeff i * ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ i‖
          ≤ ∑ i ∈ Finset.range (f.natDegree + 1),
              ‖f.coeff i * ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ i‖ :=
            norm_sum_le _ _
        _ = ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ * ρ ^ i := by
            congr 1; ext i
            rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ * ρ ^ f.natDegree := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1.le hi') (norm_nonneg _)
        _ = ρ ^ f.natDegree * S := by rw [← Finset.sum_mul, mul_comm]
    -- `g(t) = log(ρ^d S) - log ‖f(ρ e^{it})‖ ≥ 0`
    set g : ℝ → ℝ := fun t =>
      Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.eval ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t =>
      sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hfeval_ne t)) (hfeval_le t))
    have hg_cont : Continuous g :=
      continuous_const.sub ((continuous_norm.comp
        (f.continuous.comp (by fun_prop))).log (fun t => norm_ne_zero_iff.mpr (hfeval_ne t)))
    -- Pointwise expansion of `log ‖f(ρ e^{it})‖`
    have hlog_eq : ∀ t : ℝ,
        Real.log ‖f.eval ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ =
        Real.log ‖f.leadingCoeff‖ +
          (f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum := by
      intro t
      rw [eval_eq_leadingCoeff_mul_prod_roots, norm_mul, norm_multiset_prod_eq, Multiset.map_map]
      have hprod_ne : (f.roots.map (fun w => ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - w‖)).prod ≠ 0 := by
        refine multiset_prod_ne_zero fun r hr => ?_
        rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
        refine norm_ne_zero_iff.mpr fun heq => hρ_avoid z hz ?_
        have hn := congrArg norm (sub_eq_zero.mp heq)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn
        exact hn.symm
      simp only [Function.comp_def]
      rw [Real.log_mul had.ne' hprod_ne, Real.log_multiset_prod]
      · congr 1; rw [Multiset.map_map]; rfl
      · intro r hr
        rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
        refine norm_ne_zero_iff.mpr fun heq => hρ_avoid z hz ?_
        have hn := congrArg norm (sub_eq_zero.mp heq)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn
        exact hn.symm
    -- Integral of `g` on `[0, 2π]`
    have hg_int : (∫ t in (0 : ℝ)..(2 * π), g t) =
        2 * π * (Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ -
          (f.roots.map (fun z => max (Real.log ρ) (Real.log ‖z‖))).sum) := by
      -- Work with `f.roots` as a list to swap finite sum and integral
      obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
      have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
      have hint_term : ∀ z ∈ f.roots, IntervalIntegrable
          (fun t : ℝ => Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)
          MeasureTheory.volume 0 (2 * π) := by
        intro z hz
        apply Continuous.intervalIntegrable
        refine (continuous_norm.comp (by fun_prop)).log fun t => norm_ne_zero_iff.mpr fun heq => ?_
        have hn := congrArg norm (sub_eq_zero.mp heq)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn
        exact hρ_avoid z hz hn.symm
      have hsum_int : (∫ t in (0 : ℝ)..(2 * π),
          (f.roots.map (fun z => Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum) =
          (f.roots.map (fun z => 2 * π * max (Real.log ρ) (Real.log ‖z‖))).sum := by
        have hlist : ∀ (l : List ℂ),
            (∀ z ∈ l, z ≠ 0 ∧ ‖z‖ ≠ ρ) →
            (∫ t in (0 : ℝ)..(2 * π),
              (l.map (fun z => Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum) =
            (l.map (fun z => 2 * π * max (Real.log ρ) (Real.log ‖z‖))).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons z zs ih =>
            intro hzs
            simp only [List.map_cons, List.sum_cons]
            have hz0 := (hzs z (by simp)).1
            have hzρ := (hzs z (by simp)).2
            have hint_z : IntervalIntegrable
                (fun t : ℝ => Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)
                MeasureTheory.volume 0 (2 * π) := by
              apply Continuous.intervalIntegrable
              refine (continuous_norm.comp (by fun_prop)).log fun t =>
                norm_ne_zero_iff.mpr fun heq => ?_
              have hn := congrArg norm (sub_eq_zero.mp heq)
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one] at hn
              exact hzρ hn.symm
            have hint_zs : IntervalIntegrable
                (fun t : ℝ => (zs.map (fun w =>
                  Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - w‖)).sum)
                MeasureTheory.volume 0 (2 * π) := by
              apply Continuous.intervalIntegrable
              apply continuous_list_sum
              intro w hw
              have hwρ := (hzs w (List.mem_cons_of_mem _ hw)).2
              refine (continuous_norm.comp (by fun_prop)).log fun t =>
                norm_ne_zero_iff.mpr fun heq => ?_
              have hn := congrArg norm (sub_eq_zero.mp heq)
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one] at hn
              exact hwρ hn.symm
            rw [intervalIntegral.integral_add hint_z hint_zs,
              integral_log_norm_circle_sub hρ hz0 hzρ,
              ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]
        rw [hL_eq]
        simpa only [Multiset.map_coe, Multiset.sum_coe] using
          hlist L (fun z hz => ⟨hroots_ne z (hL_eq ▸ hz), hρ_avoid z (hL_eq ▸ hz)⟩)
      have hg_rew : ∀ t : ℝ, g t = (Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖) -
          (f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum := by
        intro t; simp only [g, hlog_eq t]; ring
      simp_rw [hg_rew]
      have hint_sum : IntervalIntegrable
          (fun t : ℝ => (f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum)
          MeasureTheory.volume 0 (2 * π) := by
        have hcont : Continuous (fun t : ℝ => (f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum) := by
          rw [hL_eq]
          simp only [Multiset.map_coe, Multiset.sum_coe]
          apply continuous_list_sum
          intro z hz
          have hzρ := hρ_avoid z (hL_eq ▸ hz)
          refine (continuous_norm.comp (by fun_prop)).log fun t =>
            norm_ne_zero_iff.mpr fun heq => ?_
          have hn := congrArg norm (sub_eq_zero.mp heq)
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at hn
          exact hzρ hn.symm
        exact hcont.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sum,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, hsum_int]
      have hfactor : (f.roots.map (fun z => 2 * π * max (Real.log ρ) (Real.log ‖z‖))).sum =
          2 * π * (f.roots.map (fun z => max (Real.log ρ) (Real.log ‖z‖))).sum := by
        rw [← Multiset.sum_map_mul_left]
      rw [hfactor]
      ring
    -- Integral of `g(t) * e^{-i m t}` on `[0, 2π]`
    have hg_fourier : (∫ t in (0 : ℝ)..(2 * π),
        (g t : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
        ((π : ℂ) / (m : ℂ)) * (f.roots.map (fun z =>
          (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum := by
      obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
      have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
      have hconst_int : ∀ c : ℝ,
          (∫ t in (0 : ℝ)..(2 * π),
            (c : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) = 0 := by
        intro c
        rw [intervalIntegral.integral_const_mul]
        have hrew : (fun t : ℝ => Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
            (fun t : ℝ => Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I)) := by
          ext t; push_cast; congr 1; ring
        rw [hrew, integral_exp_int_mul_I_eq_zero (by omega), mul_zero]
      have hsum_int : (∫ t in (0 : ℝ)..(2 * π),
          ((f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum : ℂ) *
            Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
          -(((π : ℂ) / (m : ℂ)) * (f.roots.map (fun z =>
            (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m) *
              Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum) := by
        have hlist : ∀ (l : List ℂ),
            (∀ z ∈ l, z ≠ 0 ∧ ‖z‖ ≠ ρ) →
            (∫ t in (0 : ℝ)..(2 * π),
              ((l.map (fun z =>
                Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum : ℂ) *
                Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))) =
            -(((π : ℂ) / (m : ℂ)) * (l.map (fun z =>
              (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m) *
                Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons z zs ih =>
            intro hzs
            simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul]
            have hz0 := (hzs z (by simp)).1
            have hzρ := (hzs z (by simp)).2
            have hint_z : IntervalIntegrable
                (fun t : ℝ => (Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖ : ℂ) *
                  Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
                MeasureTheory.volume 0 (2 * π) := by
              apply Continuous.intervalIntegrable
              refine (Complex.continuous_ofReal.comp ((continuous_norm.comp (by fun_prop)).log
                fun t => norm_ne_zero_iff.mpr fun heq => ?_)).mul (by fun_prop)
              have hn := congrArg norm (sub_eq_zero.mp heq)
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one] at hn
              exact hzρ hn.symm
            have hint_zs : IntervalIntegrable
                (fun t : ℝ => ((zs.map (fun w =>
                  Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - w‖)).sum : ℂ) *
                  Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
                MeasureTheory.volume 0 (2 * π) := by
              apply Continuous.intervalIntegrable
              refine (Complex.continuous_ofReal.comp (continuous_list_sum _ fun w hw => ?_)).mul
                (by fun_prop)
              have hwρ := (hzs w (List.mem_cons_of_mem _ hw)).2
              refine (continuous_norm.comp (by fun_prop)).log fun t =>
                norm_ne_zero_iff.mpr fun heq => ?_
              have hn := congrArg norm (sub_eq_zero.mp heq)
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                Complex.norm_exp_ofReal_mul_I, mul_one] at hn
              exact hwρ hn.symm
            rw [intervalIntegral.integral_add hint_z hint_zs,
              integral_log_norm_circle_sub_mul_exp hρ hz0 hzρ hm,
              ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw))]
            ring
        rw [hL_eq]
        simpa only [Multiset.map_coe, Multiset.sum_coe] using
          hlist L (fun z hz => ⟨hroots_ne z (hL_eq ▸ hz), hρ_avoid z (hL_eq ▸ hz)⟩)
      have hg_rew : ∀ t : ℝ, (g t : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) =
          ((Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ : ℝ) : ℂ) *
            Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) -
          ((f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum : ℂ) *
            Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)) := by
        intro t
        simp only [g, hlog_eq t]
        push_cast
        ring
      simp_rw [hg_rew]
      have hint1 : IntervalIntegrable
          (fun t : ℝ => ((Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ : ℝ) : ℂ) *
            Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
          MeasureTheory.volume 0 (2 * π) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hint2 : IntervalIntegrable
          (fun t : ℝ => ((f.roots.map (fun z =>
            Real.log ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - z‖)).sum : ℂ) *
            Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
          MeasureTheory.volume 0 (2 * π) := by
        apply Continuous.intervalIntegrable
        rw [hL_eq]
        simp only [Multiset.map_coe, Multiset.sum_coe]
        refine (Complex.continuous_ofReal.comp (continuous_list_sum _ fun z hz => ?_)).mul
          (by fun_prop)
        have hzρ := hρ_avoid z (hL_eq ▸ hz)
        refine (continuous_norm.comp (by fun_prop)).log fun t =>
          norm_ne_zero_iff.mpr fun heq => ?_
        have hn := congrArg norm (sub_eq_zero.mp heq)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn
        exact hzρ hn.symm
      rw [intervalIntegral.integral_sub hint1 hint2, hconst_int, zero_sub, hsum_int, neg_neg]
    -- Triangle inequality: `‖∫ g(t) e^{-imt} dt‖ ≤ ∫ g(t) dt`
    have htri : ‖∫ t in (0 : ℝ)..(2 * π),
        (g t : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))‖ ≤
        ∫ t in (0 : ℝ)..(2 * π), g t := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        Real.two_pi_pos.le
        (f := fun t : ℝ => (g t : ℂ) * Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I)))
      refine h1.trans_eq ?_
      congr 1; ext t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nonneg t)]
      have hexp1 : ‖Complex.exp (-((m : ℂ) * (t : ℂ) * Complex.I))‖ = 1 := by
        have : -((m : ℂ) * (t : ℂ) * Complex.I) = (((-(m * t) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    rw [hg_fourier, hg_int, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast] at htri
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi_pos : (0 : ℝ) < π := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left htri (div_nonneg hm_pos.le hpi_pos.le)
    set A : ℝ := ‖(f.roots.map (fun z =>
          (((min (‖z‖ / ρ) (ρ / ‖z‖) : ℝ) : ℂ) ^ m) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖
    have hlhs : (m : ℝ) / π * (π / (m : ℝ) * A) = A := by
      field_simp [hpi_pos.ne', hm_pos.ne']
    have hrhs : (m : ℝ) / π * (2 * π * (Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ -
        (f.roots.map (fun z => max (Real.log ρ) (Real.log ‖z‖))).sum)) =
        2 * (m : ℝ) * (Real.log (ρ ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ -
          (f.roots.map (fun z => max (Real.log ρ) (Real.log ‖z‖))).sum) := by
      field_simp [hpi_pos.ne']
    linarith
  -- Step 2: Let `ρ → 1⁺` avoiding the finite set of root moduli
  have hdamped_one :
      ‖(f.roots.map (fun z =>
        (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
          Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖ ≤
      2 * (m : ℝ) * (Real.log S - Real.log ‖f.leadingCoeff‖ -
        (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum) := by
    -- Pick a small `δ > 0` such that no root modulus lies in `(1, 1 + δ)`
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ f.roots, 1 < ‖z‖ → 1 + δ ≤ ‖z‖ := by
      classical
      let big := f.roots.toFinset.filter (fun z => 1 < ‖z‖)
      by_cases hbig : big.Nonempty
      · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Finset.exists_min_image big (fun z => ‖z‖) hbig
        have hz₀_gt : 1 < ‖z₀‖ := (Finset.mem_filter.mp hz₀_mem).2
        refine ⟨‖z₀‖ - 1, by linarith, fun z hz hgt => ?_⟩
        have hmem : z ∈ big := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hgt⟩
        linarith [hz₀_min z hmem]
      · refine ⟨1, zero_lt_one, fun z hz hgt => ?_⟩
        exfalso
        exact hbig ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hgt⟩⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hex_δ
    have hρ_seq : ∀ k : ℕ, 1 < 1 + δ / (k + 2 : ℝ) ∧
        ∀ z ∈ f.roots, ‖z‖ ≠ 1 + δ / (k + 2 : ℝ) := by
      intro k
      have hk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hdiv_pos : 0 < δ / (k + 2 : ℝ) := div_pos hδ_pos hk
      have hdiv_lt : δ / (k + 2 : ℝ) < δ :=
        div_lt_self hδ_pos (by linarith : (1 : ℝ) < (k + 2 : ℝ))
      refine ⟨by linarith, fun z hz heq => ?_⟩
      have hgt : 1 < ‖z‖ := by linarith
      linarith [hδ z hz hgt]
    let ρs : ℕ → ℝ := fun k => 1 + δ / (k + 2 : ℝ)
    have hρs_tend : Tendsto ρs atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun k : ℕ => δ / (k + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hlhs_tend : Tendsto (fun k : ℕ =>
        ‖(f.roots.map (fun z =>
          (((min (‖z‖ / ρs k) (ρs k / ‖z‖) : ℝ) : ℂ) ^ m) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖) atTop
        (𝓝 ‖(f.roots.map (fun z =>
          (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖) := by
      obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
      have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
      rw [hL_eq]
      simp only [Multiset.map_coe, Multiset.sum_coe]
      apply Tendsto.norm
      have hlist : ∀ (l : List ℂ), (∀ z ∈ l, z ≠ 0) →
          Tendsto (fun k : ℕ => (l.map (fun z =>
            (((min (‖z‖ / ρs k) (ρs k / ‖z‖) : ℝ) : ℂ) ^ m) *
              Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum) atTop
          (𝓝 (l.map (fun z =>
            (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
              Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons z zs ih =>
          intro hzs
          simp only [List.map_cons, List.sum_cons]
          have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (hzs z (by simp))
          have ht1 : Tendsto (fun k => ‖z‖ / ρs k) atTop (𝓝 (‖z‖ / 1)) :=
            tendsto_const_nhds.div hρs_tend one_ne_zero
          rw [div_one] at ht1
          have ht2 : Tendsto (fun k => ρs k / ‖z‖) atTop (𝓝 (1 / ‖z‖)) :=
            hρs_tend.div_const ‖z‖
          have htm : Tendsto (fun k =>
              (((min (‖z‖ / ρs k) (ρs k / ‖z‖) : ℝ) : ℂ) ^ m) *
                Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I))) atTop
              (𝓝 ((((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
                Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))) :=
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht1.min ht2)).pow m).mul
              tendsto_const_nhds
          exact htm.add (ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw)))
      exact hlist L (fun z hz => hroots_ne z (hL_eq ▸ hz))
    have hrhs_tend : Tendsto (fun k : ℕ =>
        2 * (m : ℝ) * (Real.log (ρs k ^ f.natDegree * S) - Real.log ‖f.leadingCoeff‖ -
          (f.roots.map (fun z => max (Real.log (ρs k)) (Real.log ‖z‖))).sum)) atTop
        (𝓝 (2 * (m : ℝ) * (Real.log S - Real.log ‖f.leadingCoeff‖ -
          (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum))) := by
      have hlogρ : Tendsto (fun k => Real.log (ρs k)) atTop (𝓝 0) := by
        have h1 : Tendsto (Real.log ∘ ρs) atTop (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp hρs_tend
        rw [Real.log_one] at h1
        exact h1
      have hlogS : Tendsto (fun k => Real.log (ρs k ^ f.natDegree * S)) atTop (𝓝 (Real.log S)) := by
        have h1 : Tendsto (fun k => ρs k ^ f.natDegree * S) atTop (𝓝 (1 ^ f.natDegree * S)) :=
          (hρs_tend.pow f.natDegree).mul tendsto_const_nhds
        rw [one_pow, one_mul] at h1
        exact (Real.continuousAt_log hS_pos.ne').tendsto.comp h1
      have hsum_tend : Tendsto (fun k : ℕ =>
          (f.roots.map (fun z => max (Real.log (ρs k)) (Real.log ‖z‖))).sum) atTop
          (𝓝 (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum) := by
        obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
        have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
        rw [hL_eq]
        clear hL hL_eq
        simp only [Multiset.map_coe, Multiset.sum_coe]
        induction L with
        | nil => simp
        | cons z zs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (hlogρ.max tendsto_const_nhds).add ih
      exact tendsto_const_nhds.mul ((hlogS.sub tendsto_const_nhds).sub hsum_tend)
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (Eventually.of_forall fun k => hdamped_rho (ρs k) (hρ_seq k).1 (hρ_seq k).2)
  -- Step 3: Algebraic identity relating `log M(f)` and `∑ |log ‖z‖|`
  have hlogM_eq : Real.log S - Real.log ‖f.leadingCoeff‖ -
      (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum =
      Real.log (M f) - (1 / 2) * (f.roots.map (fun z => |Real.log ‖z‖|)).sum := by
    have hprod_pos : 0 < (f.roots.map (fun w => ‖w‖)).prod := by
      have : ∀ r ∈ f.roots.map (fun w => ‖w‖), (0 : ℝ) < r := by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨w, hw, rfl⟩
        exact norm_pos_iff.mpr (hroots_ne w hw)
      exact Multiset.prod_pos this
    have hlog_a0 : Real.log ‖f.coeff 0‖ =
        Real.log ‖f.leadingCoeff‖ + (f.roots.map (fun z => Real.log ‖z‖)).sum := by
      rw [norm_coeff_zero_eq_mul_prod_roots, Real.log_mul had.ne' hprod_pos.ne',
        Real.log_multiset_prod]
      · congr 1; rw [Multiset.map_map]; rfl
      · intro r hr
        rcases Multiset.mem_map.mp hr with ⟨w, hw, rfl⟩
        exact (norm_pos_iff.mpr (hroots_ne w hw)).ne'
    have hlogM : Real.log (M f) =
        Real.log S - (1 / 2) * (Real.log ‖f.coeff 0‖ + Real.log ‖f.leadingCoeff‖) := by
      unfold M
      rw [Real.log_div hS_pos.ne' (Real.sqrt_pos.mpr (mul_pos ha0 had)).ne',
        Real.log_sqrt (mul_pos ha0 had).le, Real.log_mul ha0.ne' had.ne']
      ring
    have hmax_sub : (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum -
        (1 / 2) * (f.roots.map (fun z => Real.log ‖z‖)).sum =
        (1 / 2) * (f.roots.map (fun z => |Real.log ‖z‖|)).sum := by
      have h1 : (1 / 2 : ℝ) * (f.roots.map (fun z => Real.log ‖z‖)).sum =
          (f.roots.map (fun z => (1 / 2 : ℝ) * Real.log ‖z‖)).sum := by
        rw [← Multiset.sum_map_mul_left]
      have h2 : (1 / 2 : ℝ) * (f.roots.map (fun z => |Real.log ‖z‖|)).sum =
          (f.roots.map (fun z => (1 / 2 : ℝ) * |Real.log ‖z‖|)).sum := by
        rw [← Multiset.sum_map_mul_left]
      rw [h1, h2]
      have hpt : ∀ x : ℝ, max (0 : ℝ) x = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * |x| := by
        intro x
        rcases le_total 0 x with hx | hx
        · rw [max_eq_right hx, abs_of_nonneg hx]; ring
        · rw [max_eq_left hx, abs_of_nonpos hx]; ring
      have hsum_add : (f.roots.map (fun z => max (0 : ℝ) (Real.log ‖z‖))).sum =
          (f.roots.map (fun z => (1 / 2 : ℝ) * Real.log ‖z‖)).sum +
          (f.roots.map (fun z => (1 / 2 : ℝ) * |Real.log ‖z‖|)).sum := by
        obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
        have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
        rw [hL_eq]
        clear hL hL_eq
        simp only [Multiset.map_coe, Multiset.sum_coe]
        induction L with
        | nil => simp
        | cons z zs ih =>
          simp only [List.map_cons, List.sum_cons, hpt (Real.log ‖z‖), ih]
          ring
      linarith
    linarith
  rw [hlogM_eq] at hdamped_one
  -- Step 4: Compare `∑ e^{-i m θ_j}` with `∑ min(‖z‖, 1/‖z‖)^m e^{-i m θ_j}` using `1 - e^{-x} ≤ x`
  have hconj_norm :
      ‖(f.roots.map (fun z => Complex.exp ((m : ℂ) * (normArg z : ℂ) * Complex.I))).sum‖ =
      ‖(f.roots.map (fun z => Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖ := by
    rw [← Complex.norm_conj]
    congr 1
    obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
    have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
    rw [hL_eq]
    simp only [Multiset.map_coe, Multiset.sum_coe, map_list_sum, List.map_map]
    congr 1; apply List.map_congr_left
    intro z _
    simp only [Function.comp_apply, ← Complex.exp_conj, map_mul, map_natCast,
      Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  rw [hconj_norm]
  have hdiff_le :
      ‖(f.roots.map (fun z => Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum -
       (f.roots.map (fun z =>
        (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
          Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖ ≤
      (m : ℝ) * (f.roots.map (fun z => |Real.log ‖z‖|)).sum := by
    obtain ⟨L, hL⟩ := Quotient.exists_rep f.roots
    have hL_eq : f.roots = (L : Multiset ℂ) := hL.symm
    rw [hL_eq]
    simp only [Multiset.map_coe, Multiset.sum_coe]
    have hlist : ∀ (l : List ℂ), (∀ z ∈ l, z ≠ 0) →
        ‖(l.map (fun z => Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum -
         (l.map (fun z =>
          (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum‖ ≤
        (m : ℝ) * (l.map (fun z => |Real.log ‖z‖|)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons z zs ih =>
        intro hzs
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hz0 := hzs z (by simp)
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsplit : (Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)) +
            (zs.map (fun w => Complex.exp (-((m : ℂ) * (normArg w : ℂ) * Complex.I)))).sum) -
            ((((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
              Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)) +
            (zs.map (fun w =>
              (((min ‖w‖ (1 / ‖w‖) : ℝ) : ℂ) ^ m) *
                Complex.exp (-((m : ℂ) * (normArg w : ℂ) * Complex.I)))).sum) =
            ((1 - (min ‖z‖ (1 / ‖z‖)) ^ m : ℝ) : ℂ) *
              Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)) +
            ((zs.map (fun w => Complex.exp (-((m : ℂ) * (normArg w : ℂ) * Complex.I)))).sum -
             (zs.map (fun w =>
              (((min ‖w‖ (1 / ‖w‖) : ℝ) : ℂ) ^ m) *
                Complex.exp (-((m : ℂ) * (normArg w : ℂ) * Complex.I)))).sum) := by
          push_cast; ring
        rw [hsplit]
        have hterm_le : ‖((1 - (min ‖z‖ (1 / ‖z‖)) ^ m : ℝ) : ℂ) *
            Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I))‖ ≤ (m : ℝ) * |Real.log ‖z‖| := by
          rw [norm_mul, Complex.norm_real]
          have hexp1 : ‖Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I))‖ = 1 := by
            have : -((m : ℂ) * (normArg z : ℂ) * Complex.I) =
                (((-(m * normArg z) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, mul_one]
          have hmin_eq : min ‖z‖ (1 / ‖z‖) = Real.exp (-|Real.log ‖z‖|) := by
            rcases le_total 1 ‖z‖ with h1 | h1
            · rw [min_eq_right ((div_le_one hzn).mpr h1 |>.trans h1),
                abs_of_nonneg (Real.log_nonneg h1), Real.exp_neg, Real.exp_log hzn, one_div]
            · rw [min_eq_left (h1.trans ((one_le_div hzn).mpr h1)),
                abs_of_nonpos (Real.log_nonpos hzn.le h1), neg_neg, Real.exp_log hzn]
          rw [hmin_eq, ← Real.exp_nat_mul]
          have hle1 : Real.exp ((m : ℝ) * -|Real.log ‖z‖|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Real.log ‖z‖)])
          rw [Real.norm_of_nonneg (by linarith)]
          have hexp_ge := Real.add_one_le_exp ((m : ℝ) * -|Real.log ‖z‖|)
          linarith
        exact (norm_add_le _ _).trans (add_le_add hterm_le
          (ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw))))
    exact hlist L (fun z hz => hroots_ne z (hL_eq ▸ hz))
  have hfinal := norm_le_insert'
    (f.roots.map (fun z => Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum
    (f.roots.map (fun z =>
      (((min ‖z‖ (1 / ‖z‖) : ℝ) : ℂ) ^ m) *
        Complex.exp (-((m : ℂ) * (normArg z : ℂ) * Complex.I)))).sum
  linarith

end Erdos990
