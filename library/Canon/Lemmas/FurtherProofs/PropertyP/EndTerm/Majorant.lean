/-
Averaging operators glued from countably many pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Majorants on countably many pieces

Let a measure space contain disjoint measurable pieces, each with an averaging operator, which are
bounded together.  The functions on the space are averaged on each piece by itself.

## Main definitions

* `FurtherProofs.PropertyP.Majorant.glue`: the averaging operator.

## Main results

* `FurtherProofs.PropertyP.eLpNorm_six_pieces_le`: sixth powers on the pieces and squares.
-/

open scoped ENNReal NNReal
open Set MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type*} {κ : Type*} {S : κ → Set M} {u : κ → M → ℝ≥0∞}

/-- Powers of functions on disjoint pieces. -/
private theorem tsum_indicator_rpow (hd : Pairwise (Disjoint on S)) {r : ℝ} (hr : 0 < r) (x : M) :
    (∑' n, (S n).indicator (u n) x) ^ r = ∑' n, (S n).indicator (u n) x ^ r := by
  by_cases hx : ∃ n, x ∈ S n
  · obtain ⟨n, hn⟩ := hx
    have h0 : ∀ m, m ≠ n → (S m).indicator (u m) x = 0 := fun m hm =>
      indicator_of_notMem (fun h => disjoint_left.1 (hd hm) h hn) _
    rw [tsum_eq_single n h0, tsum_eq_single n fun m hm => by
      rw [h0 m hm, ENNReal.zero_rpow_of_pos hr]]
  · have h0 : ∀ m, (S m).indicator (u m) x = 0 := fun m =>
      indicator_of_notMem (fun h => hx ⟨m, h⟩) _
    simp [h0, ENNReal.zero_rpow_of_pos hr]

variable [MeasurableSpace M] {μ : Measure M} [Countable κ]

/-- The integral of a power of functions on disjoint pieces. -/
private theorem lintegral_tsum_indicator_rpow (hd : Pairwise (Disjoint on S))
    (hS : ∀ n, MeasurableSet (S n)) (hu : ∀ n, Measurable (u n)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, (∑' n, (S n).indicator (u n) x) ^ r ∂μ =
      ∑' n, ∫⁻ x, (S n).indicator (u n) x ^ r ∂μ := by
  simp only [tsum_indicator_rpow hd hr]
  exact lintegral_tsum fun n => (((hu n).indicator (hS n)).pow_const r).aemeasurable

/-- Functions which are bounded on the pieces. -/
private theorem eLpNorm_pieces_le (hd : Pairwise (Disjoint on S)) (hS : ∀ n, MeasurableSet (S n))
    (hu : ∀ n, Measurable (u n)) {f : M → ℝ≥0∞} (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ≥0} (h : ∀ n, eLpNorm (u n) p μ ≤ C * eLpNorm ((S n).indicator f) p μ) :
    eLpNorm (fun x => ∑' n, (S n).indicator (u n) x) p μ ≤ C * eLpNorm f p μ := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · have h1 : ∀ n, ∀ᵐ x ∂μ, u n x ≤ C * eLpNorm f ⊤ μ := fun n => by
      filter_upwards [ae_le_eLpNormEssSup (f := u n) (μ := μ)] with x hx
      rw [enorm_eq_self] at hx
      refine hx.trans ((h n).trans ?_)
      gcongr
      exact eLpNorm_indicator_le _
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.2 h1] with x hx
    rw [enorm_eq_self]
    by_cases hx' : ∃ n, x ∈ S n
    · obtain ⟨n, hn⟩ := hx'
      rw [tsum_eq_single n fun m hm =>
        indicator_of_notMem (fun h => disjoint_left.1 (hd hm) h hn) _, indicator_of_mem hn]
      exact hx n
    · simp [fun m => indicator_of_notMem (fun h => hx' ⟨m, h⟩) (u m)]
  · have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
    have h2 : ∀ g : M → ℝ≥0∞, eLpNorm g p μ ^ p.toReal = ∫⁻ x, g x ^ p.toReal ∂μ := fun g => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp', ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
      simp only [enorm_eq_self]
    rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, h2, h2,
      lintegral_tsum_indicator_rpow hd hS hu hr]
    calc ∑' n, ∫⁻ x, (S n).indicator (u n) x ^ p.toReal ∂μ
        ≤ ∑' n, (C : ℝ≥0∞) ^ p.toReal * ∫⁻ x, (S n).indicator f x ^ p.toReal ∂μ :=
          ENNReal.tsum_le_tsum fun n => by
            rw [← h2, ← h2, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
            exact ENNReal.rpow_le_rpow ((eLpNorm_indicator_le _).trans (h n)) hr.le
      _ = (C : ℝ≥0∞) ^ p.toReal * ∫⁻ x, (∑' n, (S n).indicator f x) ^ p.toReal ∂μ := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum_indicator_rpow hd hS (fun _ => hf) hr]
      _ ≤ _ := by
          gcongr with x
          by_cases hx' : ∃ n, x ∈ S n
          · obtain ⟨n, hn⟩ := hx'
            rw [tsum_eq_single n fun m hm =>
              indicator_of_notMem (fun h => disjoint_left.1 (hd hm) h hn) _, indicator_of_mem hn]
          · simp [fun m => indicator_of_notMem (fun h => hx' ⟨m, h⟩) f]

/-- **Averages on countably many disjoint pieces.** -/
def Majorant.glue (J : κ → Majorant μ) (S : κ → Set M) (hd : Pairwise (Disjoint on S))
    (hS : ∀ n, MeasurableSet (S n)) (C : ℝ≥0) (hC : ∀ n, (J n).bound ≤ C) : Majorant μ where
  toFun f x := ∑' n, (S n).indicator ((J n).toFun ((S n).indicator f)) x
  bound := C
  mono {f h} hfh x := ENNReal.tsum_le_tsum fun n => indicator_le_indicator
    ((J n).mono (fun y => indicator_le_indicator (hfh y)) x)
  add_le {f h} hf hh x := by
    rw [Pi.add_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← Pi.add_apply, ← indicator_add']
    refine indicator_le_indicator ?_
    rw [indicator_add']
    exact (J n).add_le (hf.indicator (hS n)) (hh.indicator (hS n)) x
  smul c f hf := by
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    have h1 : (S n).indicator (fun x => c * f x) = fun x => c * (S n).indicator f x := by
      ext y
      by_cases hy : y ∈ S n <;> simp [hy]
    rw [h1, (J n).smul c (hf.indicator (hS n))]
    by_cases hx : x ∈ S n <;> simp [hx]
  measurable hf := Measurable.tsum fun n =>
    ((J n).measurable (hf.indicator (hS n))).indicator (hS n)
  eLpNorm_le {f p} hf hp := eLpNorm_pieces_le hd hS
    (fun n => (J n).measurable (hf.indicator (hS n))) hf hp fun n =>
      ((J n).eLpNorm_le (hf.indicator (hS n)) hp).trans (by gcongr; exact hC n)

theorem Majorant.glue_apply {J : κ → Majorant μ} (hd : Pairwise (Disjoint on S))
    (hS : ∀ n, MeasurableSet (S n)) {C : ℝ≥0} (hC : ∀ n, (J n).bound ≤ C) (f : M → ℝ≥0∞) {n : κ}
    {x : M} (hx : x ∈ S n) :
    (Majorant.glue J S hd hS C hC).toFun f x = (J n).toFun ((S n).indicator f) x :=
  (tsum_eq_single n fun _ hm => indicator_of_notMem
    (fun h => disjoint_left.1 (hd hm) h hx) _).trans (indicator_of_mem hx _)

/-- **Sixth powers on disjoint pieces** are bounded by squares on larger pieces, if these do not
overlap too often. -/
theorem eLpNorm_six_pieces_le (hd : Pairwise (Disjoint on S)) (hS : ∀ n, MeasurableSet (S n))
    (hu : ∀ n, Measurable (u n)) {U : κ → Set M} (hU : ∀ n, MeasurableSet (U n)) {g : M → ℝ≥0∞}
    (hg : Measurable g) {C K : ℝ≥0}
    (hK : ∀ x, ∑' n, (U n).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ K ^ 2)
    (h : ∀ n, eLpNorm ((S n).indicator (u n)) 6 μ ≤ C * eLpNorm ((U n).indicator g) 2 μ) :
    eLpNorm (fun x => ∑' n, (S n).indicator (u n) x) 6 μ ≤ C * K * eLpNorm g 2 μ := by
  have h6 : ∀ f : M → ℝ≥0∞, eLpNorm f 6 μ ^ 6 = ∫⁻ x, f x ^ (6 : ℝ) ∂μ := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    simp
  have h2 : ∀ f : M → ℝ≥0∞, eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    simp
  set Y : κ → ℝ≥0∞ := fun n => eLpNorm ((U n).indicator g) 2 μ
  have hZ : ∑' n, Y n ^ 2 ≤ (K * eLpNorm g 2 μ) ^ 2 := by
    have h3 : ∀ n x, (U n).indicator g x ^ 2 = (U n).indicator (fun _ => (1 : ℝ≥0∞)) x * g x ^ 2 :=
      fun n x => by by_cases hx : x ∈ U n <;> simp [hx]
    simp only [Y, h2, h3]
    rw [← lintegral_tsum (f := fun n x => (U n).indicator (fun _ => (1 : ℝ≥0∞)) x * g x ^ 2)
      fun n => ((measurable_const.indicator (hU n)).mul (hg.pow_const 2)).aemeasurable,
      mul_pow, h2, ← lintegral_const_mul _ (hg.pow_const 2)]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.tsum_mul_right]
    gcongr
    exact hK x
  rw [← ENNReal.pow_le_pow_left_iff (n := 6) (by norm_num), h6,
    lintegral_tsum_indicator_rpow hd hS hu (by norm_num)]
  calc ∑' n, ∫⁻ x, (S n).indicator (u n) x ^ (6 : ℝ) ∂μ
      ≤ ∑' n, (C : ℝ≥0∞) ^ 6 * ((∑' m, Y m ^ 2) ^ 2 * Y n ^ 2) := ENNReal.tsum_le_tsum fun n => by
        rw [← h6]
        calc eLpNorm ((S n).indicator (u n)) 6 μ ^ 6 ≤ (C * Y n) ^ 6 := by gcongr; exact h n
          _ = (C : ℝ≥0∞) ^ 6 * ((Y n ^ 2) ^ 2 * Y n ^ 2) := by ring
          _ ≤ _ := by gcongr; exact ENNReal.le_tsum n
    _ = (C : ℝ≥0∞) ^ 6 * (∑' m, Y m ^ 2) ^ 3 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
    _ ≤ (C : ℝ≥0∞) ^ 6 * ((K * eLpNorm g 2 μ) ^ 2) ^ 3 := by gcongr
    _ = _ := by ring

end FurtherProofs.PropertyP
