/-
Copyright 2026 The Formal Conjectures Authors.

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
public import Solution.WeylSum
public import Solution.Discrepancy

@[expose] public section

open Polynomial

open scoped Real BigOperators

namespace Erdos990

/--
Erdős and Turán [ErTu50] proved the angular root-distribution bound with $n$ replaced by $d$.
-/
theorem erdos_990.variants.erdos_turan :
    ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.natDegree : ℝ) * Real.log (M f)) := by
  refine ⟨19, fun f h0 α β hα hαβ hβ => ?_⟩
  have hf0 : f ≠ 0 := fun h => h0 (by simp [h])
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd_pos
  · -- Degree 0: `f` has no roots and `f.natDegree = 0`
    have hroots0 : f.roots = 0 := by
      have hcard : f.roots.card = 0 := by
        rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hd0]
      exact Multiset.card_eq_zero.mp hcard
    unfold rootArgCount
    rw [hroots0, hd0]
    simp
  · -- Degree `d = f.natDegree ≥ 1`
    have hd1 : 1 ≤ f.natDegree := hd_pos
    set d : ℝ := (f.natDegree : ℝ)
    set L : ℝ := Real.log (M f)
    have hd_real_pos : 0 < d := Nat.cast_pos.mpr hd_pos
    have hL_pos : 0 < L := log_M_pos h0 hd1
    have hcard_roots : f.roots.card = f.natDegree :=
      (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
    -- Trivial bound `|rootArgCount - (β - α)/(2π) * d| ≤ d`
    have htriv : |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * d| ≤ d := by
      have hc0 : (0 : ℝ) ≤ (rootArgCount f (Set.Icc α β) : ℝ) := Nat.cast_nonneg _
      have hcd : (rootArgCount f (Set.Icc α β) : ℝ) ≤ d := by
        unfold rootArgCount
        exact Nat.cast_le.mpr
          ((@Multiset.countP_le_card _ _ (fun _ => Classical.propDecidable _) f.roots).trans_eq hcard_roots)
      have hfrac0 : 0 ≤ (β - α) / (2 * π) * d := by
        have : 0 ≤ (β - α) / (2 * π) := div_nonneg (by linarith) Real.two_pi_pos.le
        exact mul_nonneg this hd_real_pos.le
      have hfracd : (β - α) / (2 * π) * d ≤ d := by
        have hle1 : (β - α) / (2 * π) ≤ 1 := (div_le_one Real.two_pi_pos).mpr (by linarith)
        nlinarith
      rw [abs_le]
      constructor <;> linarith
    -- Split on whether `d < 256 * L` or `256 * L ≤ d`
    by_cases hsmall : d < 256 * L
    · have h1 : d ≤ 16 * Real.sqrt (d * L) := by
        have hsq : d ^ 2 ≤ (16 * Real.sqrt (d * L)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        have h2 : 0 ≤ 16 * Real.sqrt (d * L) := by positivity
        nlinarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt (d * L) := Real.sqrt_nonneg _
      linarith
    · push Not at hsmall
      -- Choose `K = ⌊√(d / L)⌋ ≥ 16`
      set R : ℝ := Real.sqrt (d / L)
      have hR_ge : 16 ≤ R := by
        have hdiv : 256 ≤ d / L := (le_div_iff₀ hL_pos).mpr (by linarith)
        have h1 : Real.sqrt 256 ≤ R := Real.sqrt_le_sqrt hdiv
        have h256 : Real.sqrt 256 = 16 := by
          rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      set K : ℕ := Nat.floor R
      have hK16 : 16 ≤ K := Nat.le_floor hR_ge
      have hK_le_R : (K : ℝ) ≤ R := Nat.floor_le (by linarith)
      have hR_lt_K1 : R < (K : ℝ) + 1 := Nat.lt_floor_add_one R
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hR_le_2K : R ≤ 2 * (K : ℝ) := by
        have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        linarith
      -- Apply the Erdős–Turán discrepancy inequality to `Θ = f.roots.map normArg`
      set Θ : Multiset ℝ := f.roots.map normArg
      have hΘ_card : Θ.card = f.natDegree := by
        simp only [Θ, Multiset.card_map, hcard_roots]
      have hΘ_ge1 : 1 ≤ Θ.card := by rw [hΘ_card]; exact hd1
      have hΘ_range : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 2 * π := by
        intro θ hθ
        rcases Multiset.mem_map.mp hθ with ⟨z, _, rfl⟩
        unfold normArg
        split_ifs with hlt
        · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
        · push Not at hlt
          exact ⟨hlt, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
      have hdisc := erdos_turan_discrepancy_Icc Θ hΘ_ge1 hΘ_range hα hαβ hβ hK16
      -- Match `Θ.countP (· ∈ Icc α β)` with `rootArgCount f (Icc α β)`
      have hcount_eq : Θ.countP (fun θ => θ ∈ Set.Icc α β) = rootArgCount f (Set.Icc α β) := by
        unfold rootArgCount
        rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
        simp only [Θ, Multiset.filter_map, Multiset.card_map]
        congr 1
        exact @Multiset.filter_congr _ _ _
          (fun _ => Set.decidableMemIcc) (fun _ => Classical.propDecidable _) f.roots
          (fun _ _ => Iff.rfl)
      rw [hcount_eq, hΘ_card] at hdisc
      -- Bound each Weyl sum term using `weyl_sum_le`
      have hsum_le : ∑ m ∈ Finset.Ico 1 K,
          (1 / (m : ℝ)) * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ ≤
          (K : ℝ) * (2 * L) := by
        have hterm : ∀ m ∈ Finset.Ico 1 K,
            (1 / (m : ℝ)) * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ ≤
            2 * L := by
          intro m hm
          rw [Finset.mem_Ico] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmap : Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
              f.roots.map (fun z => Complex.exp ((m : ℂ) * (normArg z : ℂ) * Complex.I)) := by
            simp only [Θ, Multiset.map_map]; rfl
          rw [hmap]
          have hw := weyl_sum_le h0 hd1 hm.1
          calc (1 / (m : ℝ)) * ‖(f.roots.map (fun z => Complex.exp ((m : ℂ) * (normArg z : ℂ) * Complex.I))).sum‖
              ≤ (1 / (m : ℝ)) * (2 * (m : ℝ) * L) :=
                mul_le_mul_of_nonneg_left hw (by positivity)
            _ = 2 * L := by field_simp [hm_pos.ne']
        calc ∑ m ∈ Finset.Ico 1 K,
                (1 / (m : ℝ)) * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖
            ≤ ∑ _m ∈ Finset.Ico 1 K, (2 * L) := Finset.sum_le_sum hterm
          _ = ((Finset.Ico 1 K).card : ℝ) * (2 * L) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (2 * L) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              rw [Nat.card_Ico]
              exact_mod_cast Nat.sub_le K 1
      -- Combine the two terms: `d * (8 / K) ≤ 16 √(d L)` and `(4 / π) * (2 K L) ≤ 3 √(d L)`
      have hRL : R * L = Real.sqrt (d * L) := by
        simp only [R]
        rw [Real.sqrt_div hd_real_pos.le, Real.sqrt_mul hd_real_pos.le]
        have hsqL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        have hmulL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        field_simp [hsqL]
        nlinarith
      have hd_div_R : d / R = Real.sqrt (d * L) := by
        have hR_pos : 0 < R := by linarith
        rw [div_eq_iff hR_pos.ne']
        calc d = Real.sqrt (d * L) * Real.sqrt (d / L) := by
              rw [← Real.sqrt_mul (by positivity)]
              have : d * L * (d / L) = d ^ 2 := by field_simp [hL_pos.ne']
              rw [this, Real.sqrt_sq hd_real_pos.le]
          _ = Real.sqrt (d * L) * R := rfl
      have hterm1 : d * (8 / (K : ℝ)) ≤ 16 * Real.sqrt (d * L) := by
        have h1 : 8 / (K : ℝ) ≤ 16 / R := by
          rw [div_le_div_iff₀ hK_pos (by linarith : 0 < R)]
          linarith
        calc d * (8 / (K : ℝ))
            ≤ d * (16 / R) := mul_le_mul_of_nonneg_left h1 hd_real_pos.le
          _ = 16 * (d / R) := by ring
          _ = 16 * Real.sqrt (d * L) := by rw [hd_div_R]
      have hterm2 : (4 / π) * ((K : ℝ) * (2 * L)) ≤ 3 * Real.sqrt (d * L) := by
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have h4pi : 8 / π ≤ 3 := by
          rw [div_le_iff₀ Real.pi_pos]
          linarith
        have hKL : (K : ℝ) * L ≤ Real.sqrt (d * L) := by
          rw [← hRL]
          exact mul_le_mul_of_nonneg_right hK_le_R hL_pos.le
        calc (4 / π) * ((K : ℝ) * (2 * L))
            = (8 / π) * ((K : ℝ) * L) := by ring
          _ ≤ 3 * ((K : ℝ) * L) := mul_le_mul_of_nonneg_right h4pi (by positivity)
          _ ≤ 3 * Real.sqrt (d * L) := mul_le_mul_of_nonneg_left hKL (by norm_num)
      have hdisc2 : |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * d| ≤
          d * (8 / (K : ℝ)) + (4 / π) * ((K : ℝ) * (2 * L)) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 / π)
        linarith
      linarith

end Erdos990
