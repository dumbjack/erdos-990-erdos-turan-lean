module

public import Mathlib

@[expose] public section

open scoped Real BigOperators
open MeasureTheory

namespace Erdos990

/-! ### Half-open circular arcs and signed discrepancy -/

/-- Membership of an angle `θ` in the half-open circular arc `[a, a + L)` modulo `2π`. -/
def inArc (a L θ : ℝ) : Prop :=
  ∃ k : ℤ, a ≤ θ + (k : ℝ) * (2 * π) ∧ θ + (k : ℝ) * (2 * π) < a + L

/-- Unique representative of `θ` modulo `2π` in `[a, a + 2π)`. -/
lemma exists_unique_shift_in_Ico (a θ : ℝ) :
    ∃ k : ℤ, a ≤ θ + (k : ℝ) * (2 * π) ∧ θ + (k : ℝ) * (2 * π) < a + 2 * π := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set m : ℤ := Int.floor ((θ - a) / (2 * π))
  refine ⟨-m, ?_, ?_⟩
  · have hle : (m : ℝ) ≤ (θ - a) / (2 * π) := Int.floor_le _
    have hmul := (le_div_iff₀ h2pi).mp hle
    push_cast
    linarith
  · have hlt : (θ - a) / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2pi).mp hlt
    push_cast
    linarith

lemma inArc_iff_shift_in_Ico {a L θ : ℝ} (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π)
    {k₀ : ℤ} (hk1 : a ≤ θ + (k₀ : ℝ) * (2 * π)) (hk2 : θ + (k₀ : ℝ) * (2 * π) < a + 2 * π) :
    inArc a L θ ↔ θ + (k₀ : ℝ) * (2 * π) < a + L := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk_eq : k = k₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        nlinarith [Real.two_pi_pos]
      · have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith [Real.two_pi_pos]
    subst hk_eq
    exact h2
  · intro hlt
    exact ⟨k₀, hk1, hlt⟩

lemma inArc_complement {a L θ : ℝ} (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    inArc (a + L) (2 * π - L) θ ↔ ¬ inArc a L θ := by
  obtain ⟨k₀, hk1, hk2⟩ := exists_unique_shift_in_Ico a θ
  rw [inArc_iff_shift_in_Ico hL0 hL2 hk1 hk2]
  constructor
  · rintro ⟨k, h1, h2⟩ hlt
    by_cases heq : k = k₀
    · subst heq; linarith
    · rcases lt_or_gt_of_ne heq with hlt' | hgt'
      · have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt'
        nlinarith [Real.two_pi_pos]
      · have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt'
        nlinarith [Real.two_pi_pos]
  · intro hnot
    push Not at hnot
    refine ⟨k₀, hnot, ?_⟩
    linarith

lemma inArc_mono {a₁ L₁ a₂ L₂ θ : ℝ} (ha : a₂ ≤ a₁) (hb : a₁ + L₁ ≤ a₂ + L₂) :
    inArc a₁ L₁ θ → inArc a₂ L₂ θ := by
  rintro ⟨k, h1, h2⟩
  exact ⟨k, by linarith, by linarith⟩

lemma inArc_sub_iff (a L θ t : ℝ) :
    inArc (a - t) L θ ↔ inArc (a - θ) L t := by
  constructor <;> rintro ⟨k, h1, h2⟩ <;> exact ⟨k, by linarith, by linarith⟩

lemma inArc_of_Ico {a L θ : ℝ} (ha0 : 0 ≤ a) (hb2 : a + L ≤ 2 * π)
    (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * π) :
    inArc a L θ ↔ a ≤ θ ∧ θ < a + L := by
  have hL0 : 0 ≤ L ∨ L < 0 := le_or_gt 0 L
  rcases hL0 with hL | hL
  · constructor
    · rintro ⟨k, h1, h2⟩
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [Real.two_pi_pos]
        · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith [Real.two_pi_pos]
      subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨0, by simpa using h1, by simpa using h2⟩
  · constructor
    · rintro ⟨k, h1, h2⟩; linarith
    · rintro ⟨h1, h2⟩; linarith

private lemma multiset_countP_add_not {α : Type*} (p : α → Prop) [DecidablePred p]
    [DecidablePred fun x => ¬ p x] (s : Multiset α) :
    s.countP (fun x => ¬ p x) + s.countP p = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    by_cases hx : p x <;> simp [hx] <;> omega

private lemma multiset_countP_mono {α : Type*} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x) (s : Multiset α) :
    s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    by_cases hx : p x
    · simp [hx, h x hx, ih]
    · by_cases hx' : q x <;> simp [hx, hx'] <;> omega

/-- Signed discrepancy of a multiset of angles `Θ` on the circular arc `[a, a + L)`. -/
noncomputable def arcDisc (Θ : Multiset ℝ) (a L : ℝ) : ℝ :=
  letI := Classical.propDecidable
  (Θ.countP (fun θ => inArc a L θ) : ℝ) / (Θ.card : ℝ) - L / (2 * π)

lemma arcDisc_complement (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {a L : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    arcDisc Θ (a + L) (2 * π - L) = -arcDisc Θ a L := by
  classical
  unfold arcDisc
  have hcard_pos : (0 : ℝ) < (Θ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hcount : Θ.countP (fun θ => inArc (a + L) (2 * π - L) θ) +
      Θ.countP (fun θ => inArc a L θ) = Θ.card := by
    have h1 : Θ.countP (fun θ => inArc (a + L) (2 * π - L) θ) =
        Θ.countP (fun θ => ¬ inArc a L θ) := by
      congr 1; ext θ; simp [inArc_complement hL0 hL2]
    rw [h1]
    exact multiset_countP_add_not (fun θ => inArc a L θ) Θ
  have hcountR : (Θ.countP (fun θ => inArc (a + L) (2 * π - L) θ) : ℝ) +
      (Θ.countP (fun θ => inArc a L θ) : ℝ) = (Θ.card : ℝ) := by
    exact_mod_cast hcount
  have hdiv1 : (Θ.countP (fun θ => inArc (a + L) (2 * π - L) θ) : ℝ) / (Θ.card : ℝ) =
      1 - (Θ.countP (fun θ => inArc a L θ) : ℝ) / (Θ.card : ℝ) := by
    field_simp [hcard_pos.ne']
    linarith
  rw [hdiv1]
  field_simp [h2pi_ne]
  ring

lemma arcDisc_le_one (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {a L : ℝ} (hL0 : 0 ≤ L) :
    arcDisc Θ a L ≤ 1 := by
  classical
  unfold arcDisc
  have hcard_pos : (0 : ℝ) < (Θ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (Θ.countP (fun θ => inArc a L θ) : ℝ) / (Θ.card : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]
    exact_mod_cast Multiset.countP_le_card _ _
  have h2 : 0 ≤ L / (2 * π) := div_nonneg hL0 Real.two_pi_pos.le
  linarith

lemma neg_one_le_arcDisc (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {a L : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    -1 ≤ arcDisc Θ a L := by
  have h := arcDisc_le_one Θ hΘ (a := a + L) (L := 2 * π - L) (by linarith)
  rw [arcDisc_complement Θ hΘ hL0 hL2] at h
  linarith

/-- Supremum discrepancy `D(Θ)` over all half-open circular arcs `[a, a + L)` (`0 ≤ L ≤ 2π`). -/
noncomputable def discSup (Θ : Multiset ℝ) : ℝ :=
  sSup { r : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ 2 * π ∧ r = arcDisc Θ a L }

lemma discSup_nonneg (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) : 0 ≤ discSup Θ := by
  classical
  unfold discSup
  have hbdd : BddAbove { r : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ 2 * π ∧ r = arcDisc Θ a L } := by
    refine ⟨1, ?_⟩
    rintro r ⟨a, L, hL0, _, rfl⟩
    exact arcDisc_le_one Θ hΘ hL0
  have h0 : (0 : ℝ) ∈ { r : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ 2 * π ∧ r = arcDisc Θ a L } := by
    refine ⟨0, 0, le_rfl, Real.two_pi_pos.le, ?_⟩
    unfold arcDisc
    have hc : Θ.countP (fun θ => inArc 0 0 θ) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro θ _
      rintro ⟨k, h1, h2⟩
      linarith
    simp [hc]
  exact le_csSup hbdd h0

lemma arcDisc_le_discSup (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {a L : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    arcDisc Θ a L ≤ discSup Θ := by
  unfold discSup
  have hbdd : BddAbove { r : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ 2 * π ∧ r = arcDisc Θ a L } := by
    refine ⟨1, ?_⟩
    rintro r ⟨a', L', hL0', _, rfl⟩
    exact arcDisc_le_one Θ hΘ hL0'
  exact le_csSup hbdd ⟨a, L, hL0, hL2, rfl⟩

lemma abs_arcDisc_le_discSup (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {a L : ℝ}
    (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    |arcDisc Θ a L| ≤ discSup Θ := by
  rw [abs_le]
  refine ⟨?_, arcDisc_le_discSup Θ hΘ hL0 hL2⟩
  have h := arcDisc_le_discSup Θ hΘ (a := a + L) (L := 2 * π - L) (by linarith) (by linarith)
  rw [arcDisc_complement Θ hΘ hL0 hL2] at h
  linarith

/-! ### The Fejér kernel -/

/-- The Fejér kernel `F_K(u) = 1 + 2 ∑_{m=1}^{K-1} (1 - m/K) cos(m u)`. -/
noncomputable def fejer (K : ℕ) (u : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Finset.Ico 1 K, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * u)

lemma fejer_continuous (K : ℕ) : Continuous (fejer K) := by
  unfold fejer
  fun_prop

lemma fejer_periodic (K : ℕ) (u : ℝ) : fejer K (u + 2 * π) = fejer K u := by
  unfold fejer
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have : (m : ℝ) * (u + 2 * π) = (m : ℝ) * u + (m : ℕ) * (2 * π) := by ring
  rw [this, Real.cos_add_nat_mul_two_pi]

lemma fejer_add_int_mul_two_pi (K : ℕ) (u : ℝ) (k : ℤ) :
    fejer K (u + (k : ℝ) * (2 * π)) = fejer K u := by
  unfold fejer
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have : (m : ℝ) * (u + (k : ℝ) * (2 * π)) = (m : ℝ) * u + (((m : ℤ) * k : ℤ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [this, Real.cos_add_int_mul_two_pi]

lemma fejer_even (K : ℕ) (u : ℝ) : fejer K (-u) = fejer K u := by
  unfold fejer
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_neg, Real.cos_neg]

/-- Key algebraic identity: `K * F_K(u) = ‖∑_{j=0}^{K-1} e^{i j u}‖^2`. -/
lemma mul_fejer_eq_norm_sq_geom (K : ℕ) (hK : 1 ≤ K) (u : ℝ) :
    (K : ℝ) * fejer K u =
      ‖∑ j ∈ Finset.range K, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 := by
  -- First prove the unnormalized identity `‖∑_{j<K} e^{i j u}‖^2 = K + 2 ∑_{m=1}^{K-1} (K - m) cos(m u)`
  have haux : ∀ n : ℕ, 1 ≤ n →
      ‖∑ j ∈ Finset.range n, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 =
      (n : ℝ) + 2 * ∑ m ∈ Finset.Ico 1 n, ((n : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * u) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        specialize ih hk1
        set S : ℂ := ∑ j ∈ Finset.range k, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)
        set w : ℂ := Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)
        rw [Finset.sum_range_succ]
        have hw_norm : ‖w‖ = 1 := by
          have : (k : ℂ) * (u : ℂ) * Complex.I = (((k * u : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [show w = Complex.exp _ from rfl, this, Complex.norm_exp_ofReal_mul_I]
        have hsq : ‖S + w‖ ^ 2 = ‖S‖ ^ 2 + ‖w‖ ^ 2 + 2 * (S * starRingEnd ℂ w).re := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
          simp only [Complex.normSq_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        rw [hsq, ih, hw_norm, one_pow]
        have hre : (S * starRingEnd ℂ w).re =
            ∑ j ∈ Finset.range k, Real.cos (((k : ℝ) - (j : ℝ)) * u) := by
          simp only [S, Finset.sum_mul, Complex.re_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hconj : starRingEnd ℂ w = Complex.exp (-((k : ℂ) * (u : ℂ) * Complex.I)) := by
            simp only [w, ← Complex.exp_conj, map_mul, map_natCast, Complex.conj_ofReal,
              Complex.conj_I]
            congr 1; ring
          rw [hconj, ← Complex.exp_add]
          have hexp : (j : ℂ) * (u : ℂ) * Complex.I + -((k : ℂ) * (u : ℂ) * Complex.I) =
              (((((j : ℝ) - (k : ℝ)) * u : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hexp, Complex.exp_ofReal_mul_I_re]
          have : ((j : ℝ) - (k : ℝ)) * u = -(((k : ℝ) - (j : ℝ)) * u) := by ring
          rw [this, Real.cos_neg]
        rw [hre]
        have hreindex : ∑ j ∈ Finset.range k, Real.cos (((k : ℝ) - (j : ℝ)) * u) =
            ∑ m ∈ Finset.Ico 1 (k + 1), Real.cos ((m : ℝ) * u) := by
          refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [Finset.mem_Ico]
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
            dsimp only at heq
            omega
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_Ico] at hm
            refine ⟨k - m, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_range]; omega
            · dsimp only; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            congr 1
            rw [Nat.cast_sub (by omega)]
        rw [hreindex]
        have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hk_not_mem : k ∉ Finset.Ico 1 k := by simp
        have hsplit : ∑ m ∈ Finset.Ico 1 (k + 1), ((k + 1 : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * u) =
            ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * u) +
            ∑ m ∈ Finset.Ico 1 (k + 1), Real.cos ((m : ℝ) * u) := by
          rw [hIco, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem]
          have hsub : ∑ m ∈ Finset.Ico 1 k, ((k + 1 : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * u) =
              ∑ m ∈ Finset.Ico 1 k, ((k : ℝ) - (m : ℝ)) * Real.cos ((m : ℝ) * u) +
              ∑ m ∈ Finset.Ico 1 k, Real.cos ((m : ℝ) * u) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro m _; ring
          rw [hsub]
          ring
        push_cast
        linarith
  rw [haux K hK]
  unfold fejer
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (K : ℝ) 2, mul_assoc, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro m _
  field_simp [hK_ne]

lemma fejer_nonneg (K : ℕ) (hK : 1 ≤ K) (u : ℝ) : 0 ≤ fejer K u := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_fejer_eq_norm_sq_geom K hK u
  have h0 : 0 ≤ (K : ℝ) * fejer K u := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right h0 hK_pos

/-- Pointwise decay of the Fejér kernel: `F_K(u) ≤ π^2 / (K u^2)` for `0 < |u| ≤ π`. -/
lemma fejer_le_pi_sq_div {K : ℕ} (hK : 1 ≤ K) {u : ℝ} (hu0 : u ≠ 0) (hu : |u| ≤ π) :
    fejer K u ≤ π ^ 2 / ((K : ℝ) * u ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  -- Geometric sum: `(e^{iu} - 1) * ∑_{j<K} e^{iju} = e^{iKu} - 1`
  set w : ℂ := Complex.exp ((u : ℂ) * Complex.I)
  have hgeom : (w - 1) * ∑ j ∈ Finset.range K, w ^ j = w ^ K - 1 := by
    rw [mul_comm]
    exact geom_sum_mul w K
  have hpow : ∀ j : ℕ, w ^ j = Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I) := by
    intro j
    rw [show w = Complex.exp ((u : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_eq : (∑ j ∈ Finset.range K, Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range K, w ^ j := by
    apply Finset.sum_congr rfl; intro j _; exact (hpow j).symm
  have hnorm_rhs : ‖w ^ K - 1‖ ≤ 2 := by
    calc ‖w ^ K - 1‖ ≤ ‖w ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [norm_pow, show w = Complex.exp ((u : ℂ) * Complex.I) from rfl,
            Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
      _ = 2 := by norm_num
  -- Lower bound `‖w - 1‖ = 2 |sin(u/2)| ≥ 2 |u| / π`
  have hnorm_w_sub_one : ‖w - 1‖ = 2 * |Real.sin (u / 2)| := by
    have hsq1 : ‖w - 1‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
      rw [Complex.sq_norm]
      simp only [w, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have h := Real.cos_two_mul' (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
      have hsin_sq : Real.sin u ^ 2 + (Real.cos u - 1) ^ 2 = 2 * (1 - Real.cos u) := by
        nlinarith [Real.sin_sq_add_cos_sq u]
      rw [mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq u]
    have h1 : 0 ≤ ‖w - 1‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |Real.sin (u / 2)| := by positivity
    nlinarith
  have hsin_lb : 2 / π * (|u| / 2) ≤ |Real.sin (u / 2)| := by
    have h1 : 0 ≤ |u| / 2 := by positivity
    have h2 : |u| / 2 ≤ π / 2 := by linarith
    have hms := Real.mul_le_sin h1 h2
    have habs_sin : |Real.sin (u / 2)| = Real.sin (|u| / 2) := by
      rcases le_total 0 u with hu' | hu'
      · rw [abs_of_nonneg hu'] at hu ⊢
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
      · rw [abs_of_nonpos hu'] at hu ⊢
        have hpos : 0 ≤ Real.sin (-(u / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        rw [abs_of_nonpos (by linarith), neg_div, Real.sin_neg]
    rw [habs_sin]
    exact hms
  have hlb : 2 * |u| / π ≤ ‖w - 1‖ := by
    rw [hnorm_w_sub_one]
    have : 2 * (2 / π * (|u| / 2)) = 2 * |u| / π := by ring
    linarith
  have hw_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by positivity) hlb
  have hnorm_sum : ‖∑ j ∈ Finset.range K, w ^ j‖ ≤ π / |u| := by
    have h1 : ‖w - 1‖ * ‖∑ j ∈ Finset.range K, w ^ j‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      exact hnorm_rhs
    have h2 : (2 * |u| / π) * ‖∑ j ∈ Finset.range K, w ^ j‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hlb (norm_nonneg _)).trans h1
    rw [le_div_iff₀ habs_pos]
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have h3 : 2 * |u| * ‖∑ j ∈ Finset.range K, w ^ j‖ ≤ 2 * π := by
      have := (div_mul_eq_mul_div (2 * |u|) π ‖∑ j ∈ Finset.range K, w ^ j‖)
      rw [this, div_le_iff₀ hpi] at h2
      linarith
    linarith
  have hsq_bound : (K : ℝ) * fejer K u ≤ (π / |u|) ^ 2 := by
    rw [mul_fejer_eq_norm_sq_geom K hK u, hsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  rw [div_pow, sq_abs] at hsq_bound
  rw [le_div_iff₀ (by positivity)]
  have hu2 : (0 : ℝ) < u ^ 2 := by positivity
  have h4 := (le_div_iff₀ hu2).mp hsq_bound
  linarith

/-- Total integral of the Fejér kernel: `(1 / (2π)) ∫_{-π}^π F_K(u) du = 1`. -/
lemma integral_fejer (K : ℕ) :
    (∫ u in (-π)..π, fejer K u) = 2 * π := by
  unfold fejer
  have hsum_int : ∀ s : Finset ℕ,
      (∫ u in (-π)..π, ∑ m ∈ s, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * u)) =
      ∑ m ∈ s, ∫ u in (-π)..π, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsum_int]
  have hzero : ∑ m ∈ Finset.Ico 1 K,
      ∫ u in (-π)..π, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * u) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [intervalIntegral.integral_const_mul]
    have hcos : (∫ u in (-π)..π, Real.cos ((m : ℝ) * u)) = 0 := by
      have hderiv : ∀ u : ℝ, HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ))
          (Real.cos ((m : ℝ) * u)) u := by
        intro u
        have h1 : HasDerivAt (fun x => (m : ℝ) * x) (m : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (m : ℝ)
        have h2 : HasDerivAt (fun x => Real.sin ((m : ℝ) * x)) (Real.cos ((m : ℝ) * u) * (m : ℝ)) u :=
          (Real.hasDerivAt_sin ((m : ℝ) * u)).comp u h1
        have h3 := h2.div_const (m : ℝ)
        convert h3 using 1
        field_simp [hm_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h1 : Real.sin ((m : ℝ) * π) = 0 := Real.sin_nat_mul_pi m
      have h2 : Real.sin ((m : ℝ) * (-π)) = 0 := by
        rw [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
      rw [h1, h2]
      ring
    rw [hcos, mul_zero]
  rw [hzero, mul_zero, add_zero, smul_eq_mul]
  ring

/-- Tail integral bound for the Fejér kernel:
`(1 / (2π)) (∫_{-π}^{-δ} F_K(u) du + ∫_δ^π F_K(u) du) ≤ π / (K δ)` for `0 < δ ≤ π`. -/
lemma fejer_tail_integral_le {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ π) :
    (1 / (2 * π)) * ((∫ u in (-π)..(-δ), fejer K u) + (∫ u in δ..π, fejer K u)) ≤
      π / ((K : ℝ) * δ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Right tail: `∫_δ^π F_K(u) du ≤ π^2 / (K δ)`
  have hright : (∫ u in δ..π, fejer K u) ≤ π ^ 2 / ((K : ℝ) * δ) := by
    have hle : ∀ u ∈ Set.Icc δ π, fejer K u ≤ π ^ 2 / ((K : ℝ) * u ^ 2) := by
      intro u hu
      exact fejer_le_pi_sq_div hK (by linarith [hu.1]) (by rw [abs_of_pos (by linarith [hu.1])]; exact hu.2)
    have hint1 : IntervalIntegrable (fejer K) volume δ π :=
      (fejer_continuous K).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u : ℝ => π ^ 2 / ((K : ℝ) * u ^ 2)) volume δ π := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hδpi]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) ?_
      intro u hu
      have : 0 < u := lt_of_lt_of_le hδ0 hu.1
      positivity
    have hmono := intervalIntegral.integral_mono_on hδpi hint1 hint2 hle
    have heval : (∫ u in δ..π, π ^ 2 / ((K : ℝ) * u ^ 2)) =
        (π ^ 2 / (K : ℝ)) * (1 / δ - 1 / π) := by
      have hderiv : ∀ u ∈ Set.uIcc δ π,
          HasDerivAt (fun x : ℝ => -(π ^ 2 / ((K : ℝ) * x)))
            (π ^ 2 / ((K : ℝ) * u ^ 2)) u := by
        intro u hu
        rw [Set.uIcc_of_le hδpi] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu.1
        have h1 : HasDerivAt (fun x : ℝ => (K : ℝ) * x) (K : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (K : ℝ)
        have h2 := (hasDerivAt_const u (π ^ 2)).div h1 (by positivity)
        have h3 := h2.neg
        convert h3 using 1
        field_simp [hK_pos.ne', hu_pos.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
      field_simp [hK_pos.ne', hδ0.ne', Real.pi_pos.ne']
      ring
    rw [heval] at hmono
    have hsub : (π ^ 2 / (K : ℝ)) * (1 / δ - 1 / π) ≤ π ^ 2 / ((K : ℝ) * δ) := by
      have : (π ^ 2 / (K : ℝ)) * (1 / δ - 1 / π) = π ^ 2 / ((K : ℝ) * δ) - π / (K : ℝ) := by
        field_simp [hK_pos.ne', hδ0.ne', Real.pi_pos.ne']
      rw [this]
      have : 0 ≤ π / (K : ℝ) := by positivity
      linarith
    exact hmono.trans hsub
  -- Left tail equals right tail by evenness of `fejer K`
  have hleft : (∫ u in (-π)..(-δ), fejer K u) = ∫ u in δ..π, fejer K u := by
    have h := intervalIntegral.integral_comp_neg (a := -π) (b := -δ) (f := fejer K)
    simp only [neg_neg] at h
    have hev : (fun x => fejer K (-x)) = fejer K := funext (fejer_even K)
    rw [hev] at h
    exact h
  rw [hleft]
  calc (1 / (2 * π)) * ((∫ u in δ..π, fejer K u) + (∫ u in δ..π, fejer K u))
      = (1 / π) * (∫ u in δ..π, fejer K u) := by ring
    _ ≤ (1 / π) * (π ^ 2 / ((K : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hright (by positivity)
    _ = π / ((K : ℝ) * δ) := by
        field_simp [Real.pi_pos.ne', hK_pos.ne', hδ0.ne']

/-! ### Exact convolution of a single arc indicator with the Fejér kernel -/

/-- Exact integral of `fejer K` over an interval `[c, c + L]`. -/
lemma integral_fejer_Icc (K : ℕ) (c L : ℝ) :
    (∫ t in c..(c + L), fejer K t) =
      L + 2 * ∑ m ∈ Finset.Ico 1 K,
        (1 - (m : ℝ) / (K : ℝ)) * ((Real.sin ((m : ℝ) * (c + L)) - Real.sin ((m : ℝ) * c)) / (m : ℝ)) := by
  unfold fejer
  have hsum_int : ∀ s : Finset ℕ,
      (∫ t in c..(c + L), ∑ m ∈ s, (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * t)) =
      ∑ m ∈ s, ∫ t in c..(c + L), (1 - (m : ℝ) / (K : ℝ)) * Real.cos ((m : ℝ) * t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ih]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsum_int]
  simp only [add_sub_cancel_left, smul_eq_mul, mul_one]
  congr 2
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ico] at hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ))
      (Real.cos ((m : ℝ) * t)) t := by
    intro t
    have h1 : HasDerivAt (fun x => (m : ℝ) * x) (m : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun x => Real.sin ((m : ℝ) * x)) (Real.cos ((m : ℝ) * t) * (m : ℝ)) t :=
      (Real.hasDerivAt_sin ((m : ℝ) * t)).comp t h1
    have h3 := h2.div_const (m : ℝ)
    convert h3 using 1
    field_simp [hm_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Integral of `1_{inArc c L t} * F_K(t)` over `[-π, π]` equals `∫_c^{c+L} F_K(t) dt`. -/
lemma integral_indicator_inArc_fejer (K : ℕ) (c : ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hL2 : L ≤ 2 * π) :
    (∫ t in (-π)..π, (Set.indicator { t : ℝ | inArc c L t } (fejer K) t)) =
      ∫ t in c..(c + L), fejer K t := by
  -- Shift `c` by `2π k₀` so that `s = c + 2π k₀ ∈ [-π, π)`
  obtain ⟨k₀, hs1, hs2⟩ := exists_unique_shift_in_Ico (-π) c
  set s : ℝ := c + (k₀ : ℝ) * (2 * π)
  have hs_lt : s < π := by linarith
  have hs_ge : -π ≤ s := hs1
  -- Periodicity gives `inArc c L t ↔ inArc s L t` and `∫_c^{c+L} F_K = ∫_s^{s+L} F_K`
  have harc_eq : { t : ℝ | inArc c L t } = { t : ℝ | inArc s L t } := by
    ext t
    simp only [Set.mem_ofPred_eq, inArc]
    constructor
    · rintro ⟨k, h1, h2⟩
      refine ⟨k + k₀, ?_, ?_⟩ <;> push_cast <;> linarith
    · rintro ⟨k, h1, h2⟩
      refine ⟨k - k₀, ?_, ?_⟩ <;> push_cast <;> linarith
  have hint_shift : (∫ t in c..(c + L), fejer K t) = ∫ t in s..(s + L), fejer K t := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := fejer K) (a := c) (b := c + L)
      ((k₀ : ℝ) * (2 * π))
    have hper : (fun x => fejer K (x + (k₀ : ℝ) * (2 * π))) = fejer K :=
      funext fun x => fejer_add_int_mul_two_pi K x k₀
    rw [hper] at hcomp
    have h1 : c + L + (k₀ : ℝ) * (2 * π) = s + L := by ring
    rw [h1] at hcomp
    exact hcomp
  rw [harc_eq, hint_shift]
  -- Now `s ∈ [-π, π)` and `0 ≤ L ≤ 2π`. Split on whether `s + L ≤ π` or `π < s + L`.
  rcases le_or_gt (s + L) π with hle | hgt
  · -- Case 1: `[s, s + L) ⊆ [-π, π]`
    have heq_ae : ∀ t ∈ Set.Ioo (-π) π,
        Set.indicator { t : ℝ | inArc s L t } (fejer K) t =
        Set.indicator (Set.Ico s (s + L)) (fejer K) t := by
      intro t ht
      have hiff : inArc s L t ↔ t ∈ Set.Ico s (s + L) := by
        constructor
        · rintro ⟨k, h1, h2⟩
          have hk0 : k = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
              nlinarith [ht.1, ht.2, Real.two_pi_pos]
            · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt'
              nlinarith [ht.1, ht.2, Real.two_pi_pos]
          subst hk0
          simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨0, by simpa using h1, by simpa using h2⟩
      by_cases h : t ∈ Set.Ico s (s + L)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mp h)]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hae_eq : Set.indicator { t : ℝ | inArc s L t } (fejer K) =ᵐ[volume.restrict (Set.Ioc (-π) π)]
        Set.indicator (Set.Ico s (s + L)) (fejer K) := by
      have hIoo : Set.Ioo (-π) π =ᵐ[volume] Set.Ioc (-π) π := MeasureTheory.Ioo_ae_eq_Ioc
      rw [← MeasureTheory.Measure.restrict_congr_set hIoo]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall heq_ae)
    rw [MeasureTheory.integral_congr_ae hae_eq]
    rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.Measure.restrict_restrict measurableSet_Ico]
    have hinter : Set.Ico s (s + L) ∩ Set.Ioc (-π) π =ᵐ[volume] Set.Ioc s (s + L) := by
      have hnull : volume ({s, s + L} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      refine MeasureTheory.ae_iff.mpr (measure_mono_null (fun x hx => ?_) hnull)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc] at hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      apply hx
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), h2.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.le, lt_of_le_of_ne h2 hnot.2⟩, ⟨lt_of_le_of_lt hs_ge h1, h2.trans hle⟩⟩
    rw [MeasureTheory.Measure.restrict_congr_set hinter,
      ← intervalIntegral.integral_of_le (by linarith)]
  · -- Case 2: `π < s + L`, wraps around `π` to `[-π, s + L - 2π)`
    set b : ℝ := s + L - 2 * π
    have hb_ge : -π ≤ b := by linarith
    have hb_le : b ≤ s := by linarith
    have hb_lt_pi : b < π := by linarith
    have heq_ae : ∀ t ∈ Set.Ioo (-π) π,
        Set.indicator { t : ℝ | inArc s L t } (fejer K) t =
        Set.indicator (Set.Ico (-π) b) (fejer K) t + Set.indicator (Set.Ico s π) (fejer K) t := by
      intro t ht
      have hiff : inArc s L t ↔ t ∈ Set.Ico (-π) b ∨ t ∈ Set.Ico s π := by
        constructor
        · rintro ⟨k, h1, h2⟩
          by_cases hk0 : k = 0
          · subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
            right; exact ⟨h1, ht.2⟩
          · by_cases hk1 : k = 1
            · subst hk1; simp only [Int.cast_one, one_mul] at h1 h2
              left; exact ⟨ht.1.le, by linarith⟩
            · exfalso
              rcases lt_or_gt_of_ne hk0 with hlt' | hgt'
              · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
                nlinarith [ht.1, ht.2, Real.two_pi_pos]
              · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
                nlinarith [ht.1, ht.2, Real.two_pi_pos]
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩
          · exact ⟨0, by simpa using h1, by simp; linarith⟩
      have hdisj : ¬ (t ∈ Set.Ico (-π) b ∧ t ∈ Set.Ico s π) := by
        rintro ⟨h1, h2⟩; linarith [h1.2, h2.1]
      by_cases h1 : t ∈ Set.Ico (-π) b
      · have h2 : t ∉ Set.Ico s π := fun h => hdisj ⟨h1, h⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero,
          Set.indicator_of_mem (hiff.mpr (Or.inl h1))]
      · by_cases h2 : t ∈ Set.Ico s π
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add,
            Set.indicator_of_mem (hiff.mpr (Or.inr h2))]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero,
            Set.indicator_of_notMem (mt hiff.mp (by tauto))]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hae_eq : Set.indicator { t : ℝ | inArc s L t } (fejer K) =ᵐ[volume.restrict (Set.Ioc (-π) π)]
        fun t => Set.indicator (Set.Ico (-π) b) (fejer K) t + Set.indicator (Set.Ico s π) (fejer K) t := by
      have hIoo : Set.Ioo (-π) π =ᵐ[volume] Set.Ioc (-π) π := MeasureTheory.Ioo_ae_eq_Ioc
      rw [← MeasureTheory.Measure.restrict_congr_set hIoo]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall heq_ae)
    rw [MeasureTheory.integral_congr_ae hae_eq]
    have hint_fejer : IntegrableOn (fejer K) (Set.Ioc (-π) π) volume :=
      (fejer_continuous K).integrableOn_Ioc
    have hint1 : Integrable (Set.indicator (Set.Ico (-π) b) (fejer K)) (volume.restrict (Set.Ioc (-π) π)) :=
      hint_fejer.indicator measurableSet_Ico
    have hint2 : Integrable (Set.indicator (Set.Ico s π) (fejer K)) (volume.restrict (Set.Ioc (-π) π)) :=
      hint_fejer.indicator measurableSet_Ico
    rw [MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ico,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ico]
    have hinter1 : Set.Ico (-π) b ∩ Set.Ioc (-π) π =ᵐ[volume] Set.Ioc (-π) b := by
      have hnull : volume ({-π, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      refine MeasureTheory.ae_iff.mpr (measure_mono_null (fun x hx => ?_) hnull)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc] at hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      apply hx
      constructor
      · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, h2.le⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, lt_of_le_of_ne h2 hnot.2⟩, ⟨h1, h2.trans hb_lt_pi.le⟩⟩
    have hinter2 : Set.Ico s π ∩ Set.Ioc (-π) π =ᵐ[volume] Set.Ioc s π := by
      have hnull : volume ({s, π} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      refine MeasureTheory.ae_iff.mpr (measure_mono_null (fun x hx => ?_) hnull)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc] at hx
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      apply hx
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), h2.le⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, lt_of_le_of_ne h2 hnot.2⟩, ⟨lt_of_le_of_lt hs_ge h1, h2⟩⟩
    rw [MeasureTheory.Measure.restrict_congr_set hinter1,
      MeasureTheory.Measure.restrict_congr_set hinter2,
      ← intervalIntegral.integral_of_le hb_ge,
      ← intervalIntegral.integral_of_le hs_lt.le]
    -- Shift `∫_{-π}^b F_K` by `+2π` to `∫_π^{s+L} F_K`
    have hshift2 : (∫ t in (-π)..b, fejer K t) = ∫ t in π..(s + L), fejer K t := by
      have hcomp := intervalIntegral.integral_comp_add_right (f := fejer K) (a := -π) (b := b) (2 * π)
      have hper : (fun x => fejer K (x + 2 * π)) = fejer K := funext (fejer_periodic K)
      rw [hper] at hcomp
      have h1 : -π + 2 * π = π := by ring
      have h2 : b + 2 * π = s + L := by ring
      rw [h1, h2] at hcomp
      exact hcomp
    rw [hshift2, add_comm, intervalIntegral.integral_add_adjacent_intervals
      ((fejer_continuous K).intervalIntegrable _ _) ((fejer_continuous K).intervalIntegrable _ _)]

/-! ### Erdős–Turán (1948) discrepancy inequality -/

/-- Erdős–Turán (1948) discrepancy inequality on circular arcs for any `K ≥ 16`:
`discSup Θ ≤ 8 / K + (4 / π) ∑_{m=1}^{K-1} (1 / m) * (‖∑_{θ ∈ Θ} e^{i m θ}‖ / card Θ)`. -/
theorem erdos_turan_discrepancy (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card) {K : ℕ} (hK : 16 ≤ K) :
    discSup Θ ≤
      8 / (K : ℝ) +
      (4 / π) * ∑ m ∈ Finset.Ico 1 K,
        (1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ)) := by
  classical
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < (Θ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  set W : ℝ := (2 / π) * ∑ m ∈ Finset.Ico 1 K,
    (1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))
  have hW_nonneg : 0 ≤ W := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro m _; positivity
  -- Step 1: Convolution upper bound for any `(a, L)` with `0 ≤ L ≤ 2π`
  have hconv : ∀ a L : ℝ, 0 ≤ L → L ≤ 2 * π →
      (1 / (2 * π)) * (∫ t in (-π)..π, arcDisc Θ (a - t) L * fejer K t) ≤ W := by
    intro a L hL0 hL2
    -- Express `arcDisc Θ (a - t) L * fejer K t` as average of indicators minus `L/(2π) * fejer K t`
    obtain ⟨l, hl⟩ := Quotient.exists_rep Θ
    have hl_eq : Θ = (l : Multiset ℝ) := hl.symm
    have hfun : ∀ t : ℝ, arcDisc Θ (a - t) L * fejer K t =
        (1 / (Θ.card : ℝ)) * (l.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum -
        (L / (2 * π)) * fejer K t := by
      intro t
      unfold arcDisc
      rw [sub_mul, div_eq_mul_inv, mul_comm _ (Θ.card : ℝ)⁻¹, mul_assoc]
      congr 1
      rw [one_div]
      congr 1
      rw [hl_eq]
      clear hl hl_eq
      induction l with
      | nil => simp
      | cons θ θs ih =>
        simp only [Multiset.coe_countP, List.countP_cons, List.map_cons, List.sum_cons]
        have ih' : (List.countP (fun b => decide (inArc (a - t) L b)) θs : ℝ) * fejer K t =
            (θs.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum := by
          simpa [Multiset.coe_countP] using ih
        by_cases h : inArc (a - t) L θ
        · have h' : t ∈ { u : ℝ | inArc (a - θ) L u } := (inArc_sub_iff a L θ t).mp h
          rw [Set.indicator_of_mem h', ← ih']
          simp [h, add_mul]
          ring
        · have h' : t ∉ { u : ℝ | inArc (a - θ) L u } := mt (inArc_sub_iff a L θ t).mpr h
          rw [Set.indicator_of_notMem h', ← ih']
          simp [h]
    simp_rw [hfun]
    -- Integrability of each indicator term
    have hint_ind : ∀ θ : ℝ, IntervalIntegrable
        (fun t : ℝ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t) volume (-π) π := by
      intro θ
      have hmeas : MeasurableSet { u : ℝ | inArc (a - θ) L u } := by
        have : { u : ℝ | inArc (a - θ) L u } =
            ⋃ k : ℤ, Set.Ico (a - θ - (k : ℝ) * (2 * π)) (a - θ + L - (k : ℝ) * (2 * π)) := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico, inArc]
          constructor <;> rintro ⟨k, h1, h2⟩ <;> exact ⟨k, by linarith, by linarith⟩
        rw [this]
        exact MeasurableSet.iUnion fun k => measurableSet_Ico
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      exact (fejer_continuous K).integrableOn_Ioc.indicator hmeas
    have hint_list : ∀ ls : List ℝ, IntervalIntegrable
        (fun t : ℝ => (ls.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum)
        volume (-π) π := by
      intro ls
      induction ls with
      | nil => simp
      | cons θ θs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hint_ind θ).add ih
    have hint_list_eq : ∀ ls : List ℝ,
        (∫ t in (-π)..π, (ls.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum) =
        (ls.map (fun θ => ∫ t in (a - θ)..(a - θ + L), fejer K t)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons θ θs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [intervalIntegral.integral_add (hint_ind θ) (hint_list θs), ih,
          integral_indicator_inArc_fejer K (a - θ) hL0 hL2]
    rw [intervalIntegral.integral_sub
      ((hint_list l).const_mul (1 / (Θ.card : ℝ)))
      (((fejer_continuous K).intervalIntegrable _ _).const_mul (L / (2 * π))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_list_eq l, integral_fejer K]
    -- Expand each `∫_{a-θ}^{a-θ+L} fejer K` and cancel `L`
    have hexpand : (l.map (fun θ => ∫ t in (a - θ)..(a - θ + L), fejer K t)).sum =
        (l.length : ℝ) * L +
        2 * ∑ m ∈ Finset.Ico 1 K,
          ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
          (l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum := by
      have haux : ∀ ls : List ℝ,
          (ls.map (fun θ => ∫ t in (a - θ)..(a - θ + L), fejer K t)).sum =
          (ls.length : ℝ) * L +
          2 * ∑ m ∈ Finset.Ico 1 K,
            ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
            (ls.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons θ θs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih, integral_fejer_Icc K (a - θ) L]
          have hsum_add : ∑ m ∈ Finset.Ico 1 K,
              ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
                ((Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ))) +
                 (θs.map (fun θ' => Real.sin ((m : ℝ) * (a - θ' + L)) - Real.sin ((m : ℝ) * (a - θ')))).sum) =
              ∑ m ∈ Finset.Ico 1 K,
                (1 - (m : ℝ) / (K : ℝ)) * ((Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ))) / (m : ℝ)) +
              ∑ m ∈ Finset.Ico 1 K,
                ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
                  (θs.map (fun θ' => Real.sin ((m : ℝ) * (a - θ' + L)) - Real.sin ((m : ℝ) * (a - θ')))).sum := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro m _; ring
          rw [hsum_add]
          ring
      exact haux l
    rw [hexpand]
    have hlen : (l.length : ℝ) = (Θ.card : ℝ) := by rw [hl_eq]; simp
    rw [hlen]
    have hsimp : (1 / (2 * π)) *
        ((1 / (Θ.card : ℝ)) * ((Θ.card : ℝ) * L +
          2 * ∑ m ∈ Finset.Ico 1 K,
            ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
            (l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum) -
          L / (2 * π) * (2 * π)) =
        (1 / π) * ∑ m ∈ Finset.Ico 1 K,
          ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
          ((l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum / (Θ.card : ℝ)) := by
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne', mul_add, ← mul_assoc,
        one_div_mul_cancel hcard_pos.ne', one_mul, add_sub_cancel_left]
      rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hsimp]
    -- Bound each term `m ∈ Ico 1 K`
    have hterm_le : ∀ m ∈ Finset.Ico 1 K,
        ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
          ((l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum / (Θ.card : ℝ)) ≤
        2 * ((1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac0 : 0 ≤ 1 - (m : ℝ) / (K : ℝ) := by
        have : (m : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hm.2.le)
        linarith
      have hfac1 : 1 - (m : ℝ) / (K : ℝ) ≤ 1 := by
        have : 0 ≤ (m : ℝ) / (K : ℝ) := by positivity
        linarith
      -- Express sine difference sum as imaginary part of `(e^{im(a+L)} - e^{ima}) * ∑ e^{-imθ}`
      set c_m : ℂ := Complex.exp ((m : ℂ) * ((a + L : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((m : ℂ) * (a : ℂ) * Complex.I)
      have hsin_eq : (l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum =
          (c_m * (l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum).im := by
        have haux : ∀ ls : List ℝ,
            (ls.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum =
            (c_m * (ls.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum).im := by
          intro ls
          induction ls with
          | nil => simp
          | cons θ θs ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [mul_add c_m, Complex.add_im, ih]
            congr 1
            simp only [c_m, sub_mul, ← Complex.exp_add, Complex.sub_im]
            have h1 : (m : ℂ) * ((a + L : ℝ) : ℂ) * Complex.I + -((m : ℂ) * (θ : ℂ) * Complex.I) =
                (((m : ℝ) * (a - θ + L) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            have h2 : (m : ℂ) * (a : ℂ) * Complex.I + -((m : ℂ) * (θ : ℂ) * Complex.I) =
                (((m : ℝ) * (a - θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [h1, h2, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
        exact haux l
      have hcm_norm : ‖c_m‖ ≤ 2 := by
        calc ‖c_m‖
            ≤ ‖Complex.exp ((m : ℂ) * ((a + L : ℝ) : ℂ) * Complex.I)‖ +
              ‖Complex.exp ((m : ℂ) * (a : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              have h1 : (m : ℂ) * ((a + L : ℝ) : ℂ) * Complex.I =
                  (((m : ℝ) * (a + L) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              have h2 : (m : ℂ) * (a : ℂ) * Complex.I =
                  (((m : ℝ) * a : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      have hconj_eq : ‖(l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum‖ =
          ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ := by
        rw [hl_eq, Multiset.map_coe, Multiset.sum_coe, ← Complex.norm_conj]
        congr 1
        rw [map_list_sum, List.map_map]
        congr 1; apply List.map_congr_left
        intro θ _
        simp only [Function.comp_apply, ← Complex.exp_conj, map_neg, map_mul, map_natCast,
          Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      have hbound_sin : (l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum ≤
          2 * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ := by
        rw [hsin_eq]
        calc (c_m * (l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum).im
            ≤ |((c_m * (l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum).im)| := le_abs_self _
          _ ≤ ‖c_m * (l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum‖ :=
              Complex.abs_im_le_norm _
          _ = ‖c_m‖ * ‖(l.map (fun (θ : ℝ) => Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)))).sum‖ :=
              norm_mul _ _
          _ = ‖c_m‖ * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ := by
              rw [hconj_eq]
          _ ≤ 2 * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ :=
              mul_le_mul_of_nonneg_right hcm_norm (norm_nonneg _)
      have hdiv_le : (l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum / (Θ.card : ℝ) ≤
          2 * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hbound_sin hcard_pos.le
      calc ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
              ((l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum / (Θ.card : ℝ))
          ≤ ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
              (2 * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hfac0 hm_pos.le)
        _ ≤ (1 / (m : ℝ)) *
              (2 * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac1 hm_pos.le) (by positivity)
        _ = 2 * ((1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))) := by
            ring
    calc (1 / π) * ∑ m ∈ Finset.Ico 1 K,
            ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ)) *
            ((l.map (fun θ => Real.sin ((m : ℝ) * (a - θ + L)) - Real.sin ((m : ℝ) * (a - θ)))).sum / (Θ.card : ℝ))
        ≤ (1 / π) * ∑ m ∈ Finset.Ico 1 K,
            2 * ((1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = W := by rw [← Finset.mul_sum]; simp only [W]; ring
  -- Step 2: Bootstrap with `δ = 4π / K`
  set δ : ℝ := 4 * π / (K : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδpi : δ ≤ π := by
    simp only [δ]
    rw [div_le_iff₀ hK_pos]
    have hK4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 4 ≤ K)
    nlinarith [Real.pi_pos]
  set ε : ℝ := (1 / (2 * π)) * ((∫ t in (-π)..(-δ), fejer K t) + (∫ t in δ..π, fejer K t))
  have hε_nonneg : 0 ≤ ε := by
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => fejer_nonneg K hK1 t)
    · exact intervalIntegral.integral_nonneg hδpi (fun t _ => fejer_nonneg K hK1 t)
  have hε_le : ε ≤ 1 / 4 := by
    have htail := fejer_tail_integral_le hK1 hδ0 hδpi
    have hval : π / ((K : ℝ) * δ) = 1 / 4 := by
      simp only [δ]
      field_simp [hK_pos.ne', Real.pi_pos.ne']
    linarith
  have hcenter : (1 / (2 * π)) * (∫ t in (-δ)..δ, fejer K t) = 1 - ε := by
    have hsplit : (∫ t in (-π)..π, fejer K t) =
        (∫ t in (-π)..(-δ), fejer K t) + (∫ t in (-δ)..δ, fejer K t) + (∫ t in δ..π, fejer K t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((fejer_continuous K).intervalIntegrable (-π) (-δ))
        ((fejer_continuous K).intervalIntegrable (-δ) δ)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((fejer_continuous K).intervalIntegrable (-π) δ)
        ((fejer_continuous K).intervalIntegrable δ π)
      linarith
    rw [integral_fejer K] at hsplit
    simp only [ε]
    field_simp [Real.pi_pos.ne']
    linarith
  -- Step 3: For every `(a₀, L₀)` with `0 ≤ L₀ ≤ 2π`, prove `(1 - ε) * (arcDisc Θ a₀ L₀ - δ/π) - ε * D ≤ W`
  set D : ℝ := discSup Θ
  have hD_nonneg : 0 ≤ D := discSup_nonneg Θ hΘ
  have hboot : ∀ a₀ L₀ : ℝ, 0 ≤ L₀ → L₀ ≤ 2 * π →
      (1 - ε) * (arcDisc Θ a₀ L₀ - δ / π) - ε * D ≤ W := by
    intro a₀ L₀ hL₀0 hL₀2
    by_cases hbig : L₀ + 2 * δ ≤ 2 * π
    · -- Enlarge `[a₀, a₀ + L₀)` to `[a, a + L)` with `a = a₀ - δ`, `L = L₀ + 2δ`
      set a : ℝ := a₀ - δ
      set L : ℝ := L₀ + 2 * δ
      have hL0 : 0 ≤ L := by linarith
      have hL2 : L ≤ 2 * π := hbig
      have hmain := hconv a L hL0 hL2
      -- Integrability of `t ↦ arcDisc Θ (a - t) L * fejer K t` on any subinterval
      have hint_all : ∀ x y : ℝ, x ≤ y →
          IntervalIntegrable (fun t : ℝ => arcDisc Θ (a - t) L * fejer K t) volume x y := by
        intro x y hxy
        obtain ⟨l, hl⟩ := Quotient.exists_rep Θ
        have hl_eq : Θ = (l : Multiset ℝ) := hl.symm
        have hfun : (fun t : ℝ => arcDisc Θ (a - t) L * fejer K t) =
            fun t => (1 / (Θ.card : ℝ)) *
              (l.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum -
              (L / (2 * π)) * fejer K t := by
          ext t
          unfold arcDisc
          rw [sub_mul, div_eq_mul_inv, mul_comm _ (Θ.card : ℝ)⁻¹, mul_assoc]
          congr 1; rw [one_div]; congr 1; rw [hl_eq]
          clear hl hl_eq
          induction l with
          | nil => simp
          | cons θ θs ih =>
            simp only [Multiset.coe_countP, List.countP_cons, List.map_cons, List.sum_cons]
            have ih' : (List.countP (fun b => decide (inArc (a - t) L b)) θs : ℝ) * fejer K t =
                (θs.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum := by
              simpa [Multiset.coe_countP] using ih
            by_cases h : inArc (a - t) L θ
            · have h' : t ∈ { u : ℝ | inArc (a - θ) L u } := (inArc_sub_iff a L θ t).mp h
              rw [Set.indicator_of_mem h', ← ih']
              simp [h, add_mul]; ring
            · have h' : t ∉ { u : ℝ | inArc (a - θ) L u } := mt (inArc_sub_iff a L θ t).mpr h
              rw [Set.indicator_of_notMem h', ← ih']
              simp [h]
        rw [hfun]
        have hint_ind : ∀ θ : ℝ, IntervalIntegrable
            (fun t : ℝ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t) volume x y := by
          intro θ
          have hmeas : MeasurableSet { u : ℝ | inArc (a - θ) L u } := by
            have : { u : ℝ | inArc (a - θ) L u } =
                ⋃ k : ℤ, Set.Ico (a - θ - (k : ℝ) * (2 * π)) (a - θ + L - (k : ℝ) * (2 * π)) := by
              ext u
              simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico, inArc]
              constructor <;> rintro ⟨k, h1, h2⟩ <;> exact ⟨k, by linarith, by linarith⟩
            rw [this]
            exact MeasurableSet.iUnion fun k => measurableSet_Ico
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
          exact (fejer_continuous K).integrableOn_Ioc.indicator hmeas
        have hint_list : ∀ ls : List ℝ, IntervalIntegrable
            (fun t : ℝ => (ls.map (fun θ => Set.indicator { u : ℝ | inArc (a - θ) L u } (fejer K) t)).sum)
            volume x y := by
          intro ls
          induction ls with
          | nil => simp
          | cons θ θs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (hint_ind θ).add ih
        exact ((hint_list l).const_mul _).sub (((fejer_continuous K).intervalIntegrable _ _).const_mul _)
      -- Split `∫_{-π}^π` into `[-π, -δ]`, `[-δ, δ]`, `[δ, π]`
      have hsplit : (∫ t in (-π)..π, arcDisc Θ (a - t) L * fejer K t) =
          (∫ t in (-π)..(-δ), arcDisc Θ (a - t) L * fejer K t) +
          (∫ t in (-δ)..δ, arcDisc Θ (a - t) L * fejer K t) +
          (∫ t in δ..π, arcDisc Θ (a - t) L * fejer K t) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all (-π) (-δ) (by linarith)) (hint_all (-δ) δ (by linarith))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all (-π) δ (by linarith)) (hint_all δ π hδpi)
        linarith
      -- Lower bound on `[-δ, δ]`
      have hmid_lb : (arcDisc Θ a₀ L₀ - δ / π) * (∫ t in (-δ)..δ, fejer K t) ≤
          ∫ t in (-δ)..δ, arcDisc Θ (a - t) L * fejer K t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (by linarith)
          (((fejer_continuous K).intervalIntegrable _ _).const_mul _) (hint_all (-δ) δ (by linarith))
        intro t ht
        apply mul_le_mul_of_nonneg_right _ (fejer_nonneg K hK1 t)
        have hcount_le : Θ.countP (fun θ => inArc a₀ L₀ θ) ≤ Θ.countP (fun θ => inArc (a - t) L θ) :=
          multiset_countP_mono (fun θ hθ =>
            inArc_mono (by dsimp only [a]; linarith [ht.1]) (by dsimp only [a, L]; linarith [ht.2]) hθ) Θ
        have hcountR : (Θ.countP (fun θ => inArc a₀ L₀ θ) : ℝ) / (Θ.card : ℝ) ≤
            (Θ.countP (fun θ => inArc (a - t) L θ) : ℝ) / (Θ.card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcount_le) hcard_pos.le
        unfold arcDisc
        have hL_diff : L / (2 * π) = L₀ / (2 * π) + δ / π := by
          simp only [L]; ring
        linarith
      -- Lower bound on `[-π, -δ]` and `[δ, π]` using `arcDisc ≥ -D`
      have hleft_lb : (-D) * (∫ t in (-π)..(-δ), fejer K t) ≤
          ∫ t in (-π)..(-δ), arcDisc Θ (a - t) L * fejer K t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on (by linarith)
          (((fejer_continuous K).intervalIntegrable _ _).const_mul _) (hint_all (-π) (-δ) (by linarith))
        intro t _
        apply mul_le_mul_of_nonneg_right _ (fejer_nonneg K hK1 t)
        have := abs_arcDisc_le_discSup Θ hΘ (a := a - t) hL0 hL2
        rw [abs_le] at this
        exact this.1
      have hright_lb : (-D) * (∫ t in δ..π, fejer K t) ≤
          ∫ t in δ..π, arcDisc Θ (a - t) L * fejer K t := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hδpi
          (((fejer_continuous K).intervalIntegrable _ _).const_mul _) (hint_all δ π hδpi)
        intro t _
        apply mul_le_mul_of_nonneg_right _ (fejer_nonneg K hK1 t)
        have := abs_arcDisc_le_discSup Θ hΘ (a := a - t) hL0 hL2
        rw [abs_le] at this
        exact this.1
      have htot : (1 - ε) * (arcDisc Θ a₀ L₀ - δ / π) - ε * D ≤
          (1 / (2 * π)) * (∫ t in (-π)..π, arcDisc Θ (a - t) L * fejer K t) := by
        rw [hsplit]
        have h1 : (1 - ε) * (arcDisc Θ a₀ L₀ - δ / π) =
            (1 / (2 * π)) * ((arcDisc Θ a₀ L₀ - δ / π) * (∫ t in (-δ)..δ, fejer K t)) := by
          rw [← hcenter]; ring
        have h2 : -ε * D =
            (1 / (2 * π)) * ((-D) * (∫ t in (-π)..(-δ), fejer K t) +
              (-D) * (∫ t in δ..π, fejer K t)) := by
          simp only [ε]; ring
        have h3 : (1 / (2 * π)) * ((arcDisc Θ a₀ L₀ - δ / π) * (∫ t in (-δ)..δ, fejer K t) +
            (-D) * (∫ t in (-π)..(-δ), fejer K t) + (-D) * (∫ t in δ..π, fejer K t)) ≤
            (1 / (2 * π)) * ((∫ t in (-π)..(-δ), arcDisc Θ (a - t) L * fejer K t) +
              (∫ t in (-δ)..δ, arcDisc Θ (a - t) L * fejer K t) +
              (∫ t in δ..π, arcDisc Θ (a - t) L * fejer K t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        linarith
      exact htot.trans hmain
    · -- Trivial case: `2π - L₀ < 2δ`, so `arcDisc Θ a₀ L₀ ≤ 1 - L₀ / (2π) < δ / π`
      push Not at hbig
      have harc_le : arcDisc Θ a₀ L₀ ≤ δ / π := by
        unfold arcDisc
        have h1 : (Θ.countP (fun θ => inArc a₀ L₀ θ) : ℝ) / (Θ.card : ℝ) ≤ 1 := by
          rw [div_le_one hcard_pos]
          exact_mod_cast Multiset.countP_le_card _ _
        have h2 : 1 - L₀ / (2 * π) ≤ δ / π := by
          have : 1 - L₀ / (2 * π) = (2 * π - L₀) / (2 * π) := by
            field_simp [Real.pi_pos.ne']
          rw [this]
          have : δ / π = (2 * δ) / (2 * π) := by field_simp [Real.pi_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) Real.two_pi_pos.le
        linarith
      have h1 : (1 - ε) * (arcDisc Θ a₀ L₀ - δ / π) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : 0 ≤ ε * D := mul_nonneg hε_nonneg hD_nonneg
      linarith
  -- Step 4: Take `sSup` over all `(a₀, L₀)` and conclude
  have hD_boot : (1 - ε) * (D - δ / π) - ε * D ≤ W := by
    have hD_le : D ≤ δ / π + (W + ε * D) / (1 - ε) := by
      change sSup { r : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ 2 * π ∧ r = arcDisc Θ a L } ≤
        δ / π + (W + ε * D) / (1 - ε)
      apply csSup_le
      · refine ⟨arcDisc Θ 0 0, 0, 0, le_rfl, Real.two_pi_pos.le, rfl⟩
      · rintro r ⟨a₀, L₀, hL₀0, hL₀2, rfl⟩
        have hb := hboot a₀ L₀ hL₀0 hL₀2
        have h1e : 0 < 1 - ε := by linarith
        rw [← sub_le_iff_le_add', le_div_iff₀ h1e]
        linarith
    have h1e : 0 < 1 - ε := by linarith
    have h2 := (le_div_iff₀ h1e).mp (sub_le_iff_le_add'.mpr hD_le)
    linarith
  have hδ_val : δ / π = 4 / (K : ℝ) := by
    simp only [δ]; field_simp [Real.pi_pos.ne', hK_pos.ne']
  rw [hδ_val] at hD_boot
  -- `(1 - 2ε) * D ≤ (1 - ε) * (4 / K) + W ≤ 4 / K + W`, and `1 - 2ε ≥ 1/2`
  have hhalf : (1 / 2 : ℝ) * D ≤ (1 - 2 * ε) * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD_nonneg
  have h1e_le : (1 - ε) * (4 / (K : ℝ)) ≤ 4 / (K : ℝ) := by
    have : 0 ≤ 4 / (K : ℝ) := by positivity
    nlinarith
  have hexp : (1 - ε) * (D - 4 / (K : ℝ)) - ε * D = (1 - 2 * ε) * D - (1 - ε) * (4 / (K : ℝ)) := by
    ring
  rw [hexp] at hD_boot
  have h8 : 8 / (K : ℝ) = 2 * (4 / (K : ℝ)) := by ring
  have hD_final : D ≤ 8 / (K : ℝ) + 2 * W := by linarith
  have h2W : 2 * W = (4 / π) * ∑ m ∈ Finset.Ico 1 K,
      (1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ)) := by
    simp only [W]; ring
  linarith

/-- Closed-interval Erdős–Turán discrepancy bound for angles in `[0, 2π)` and `[α, β] ⊆ [0, 2π]`. -/
theorem erdos_turan_discrepancy_Icc (Θ : Multiset ℝ) (hΘ : 1 ≤ Θ.card)
    (hΘ_range : ∀ θ ∈ Θ, 0 ≤ θ ∧ θ < 2 * π)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * π)
    {K : ℕ} (hK : 16 ≤ K) :
    |(Θ.countP (fun θ => θ ∈ Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (Θ.card : ℝ)| ≤
      (Θ.card : ℝ) * (8 / (K : ℝ)) +
      (4 / π) * ∑ m ∈ Finset.Ico 1 K,
        (1 / (m : ℝ)) * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ := by
  classical
  have hcard_pos : (0 : ℝ) < (Θ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  set B : ℝ := 8 / (K : ℝ) +
    (4 / π) * ∑ m ∈ Finset.Ico 1 K,
      (1 / (m : ℝ)) * (‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ / (Θ.card : ℝ))
  have hDB : discSup Θ ≤ B := erdos_turan_discrepancy Θ hΘ hK
  -- First prove the normalized version `|countP / card - (β - α)/(2π)| ≤ B`
  have hnorm : |(Θ.countP (fun θ => θ ∈ Set.Icc α β) : ℝ) / (Θ.card : ℝ) - (β - α) / (2 * π)| ≤ B := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_lt
    · -- `β = 2π`: since every `θ ∈ Θ` satisfies `θ < 2π`, `θ ∈ Icc α (2π) ↔ inArc α (2π - α) θ`
      have hcount : Θ.countP (fun θ => θ ∈ Set.Icc α (2 * π)) =
          Θ.countP (fun θ => inArc α (2 * π - α) θ) := by
        refine Multiset.countP_congr rfl fun θ hθ => ?_
        have ⟨hθ0, hθ2⟩ := hΘ_range θ hθ
        rw [inArc_of_Ico hα (by linarith) hθ0 hθ2]
        simp only [Set.mem_Icc, add_sub_cancel]
        exact propext ⟨fun h => ⟨h.1, hθ2⟩, fun h => ⟨h.1, h.2.le⟩⟩
      rw [hcount]
      exact (abs_arcDisc_le_discSup Θ hΘ (by linarith) (by linarith)).trans hDB
    · -- `β < 2π`: approximate `[α, β]` from above by `[α, β + η)` avoiding all `θ ∈ Θ` in `(β, β + η)`
      apply le_of_forall_pos_le_add
      intro ε hε
      -- Find `η > 0` with `η ≤ min (2π - β) (2π ε)` and no `θ ∈ Θ` in `(β, β + η)`
      have hex_η : ∃ η : ℝ, 0 < η ∧ η ≤ 2 * π - β ∧ η ≤ 2 * π * ε ∧
          ∀ θ ∈ Θ, β < θ → β + η ≤ θ := by
        let above := Θ.toFinset.filter (fun θ => β < θ)
        by_cases hne : above.Nonempty
        · obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := Finset.exists_min_image above id hne
          have hθ₀_gt : β < θ₀ := (Finset.mem_filter.mp hθ₀_mem).2
          refine ⟨min (min (2 * π - β) (2 * π * ε)) (θ₀ - β), ?_, ?_, ?_, ?_⟩
          · exact lt_min (lt_min (by linarith) (by positivity)) (by linarith)
          · exact (min_le_left _ _).trans (min_le_left _ _)
          · exact (min_le_left _ _).trans (min_le_right _ _)
          · intro θ hθ hgt
            have hmem : θ ∈ above := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hθ, hgt⟩
            have hmin : θ₀ ≤ θ := hθ₀_min θ hmem
            have hle : min (min (2 * π - β) (2 * π * ε)) (θ₀ - β) ≤ θ₀ - β := min_le_right _ _
            linarith
        · refine ⟨min (2 * π - β) (2 * π * ε), lt_min (by linarith) (by positivity),
            min_le_left _ _, min_le_right _ _, fun θ hθ hgt => ?_⟩
          exfalso
          exact hne ⟨θ, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hθ, hgt⟩⟩
      obtain ⟨η, hη0, hη_pi, hη_eps, hη_avoid⟩ := hex_η
      have hcount : Θ.countP (fun θ => θ ∈ Set.Icc α β) =
          Θ.countP (fun θ => inArc α (β - α + η) θ) := by
        refine Multiset.countP_congr rfl fun θ hθ => ?_
        have ⟨hθ0, hθ2⟩ := hΘ_range θ hθ
        rw [inArc_of_Ico hα (by linarith) hθ0 hθ2]
        simp only [Set.mem_Icc]
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra hgt
          push Not at hgt
          linarith [hη_avoid θ hθ hgt]
      rw [hcount]
      have hdisc := (abs_arcDisc_le_discSup Θ hΘ (a := α) (L := β - α + η)
        (by linarith) (by linarith)).trans hDB
      have htri : |(Θ.countP (fun θ => inArc α (β - α + η) θ) : ℝ) / (Θ.card : ℝ) - (β - α) / (2 * π)| ≤
          |arcDisc Θ α (β - α + η)| + η / (2 * π) := by
        have heq : (Θ.countP (fun θ => inArc α (β - α + η) θ) : ℝ) / (Θ.card : ℝ) - (β - α) / (2 * π) =
            arcDisc Θ α (β - α + η) + η / (2 * π) := by
          unfold arcDisc; ring
        rw [heq]
        calc |arcDisc Θ α (β - α + η) + η / (2 * π)|
            ≤ |arcDisc Θ α (β - α + η)| + |η / (2 * π)| := abs_add_le _ _
          _ = |arcDisc Θ α (β - α + η)| + η / (2 * π) := by
              rw [abs_of_nonneg (div_nonneg hη0.le Real.two_pi_pos.le)]
      have hη_div : η / (2 * π) ≤ ε := by
        rw [div_le_iff₀ Real.two_pi_pos]; linarith
      linarith
  -- Multiply by `Θ.card`
  have hmul := mul_le_mul_of_nonneg_left hnorm hcard_pos.le
  have hlhs : (Θ.card : ℝ) * |(Θ.countP (fun θ => θ ∈ Set.Icc α β) : ℝ) / (Θ.card : ℝ) - (β - α) / (2 * π)| =
      |(Θ.countP (fun θ => θ ∈ Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (Θ.card : ℝ)| := by
    conv_lhs => arg 1; rw [← abs_of_pos hcard_pos]
    rw [← abs_mul]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hcard_pos.ne', mul_comm ((β - α) / (2 * π))]
  have hrhs : (Θ.card : ℝ) * B =
      (Θ.card : ℝ) * (8 / (K : ℝ)) +
      (4 / π) * ∑ m ∈ Finset.Ico 1 K,
        (1 / (m : ℝ)) * ‖(Θ.map (fun (θ : ℝ) => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I))).sum‖ := by
    simp only [B, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (Θ.card : ℝ) (4 / π), mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_left_comm, mul_div_cancel₀ _ hcard_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

end Erdos990
