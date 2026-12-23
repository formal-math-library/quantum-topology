import Mathlib.Analysis.Complex.HasPrimitives

/-!
# The real axis is removable for continuous functions

A continuous function on an open set of the plane that is holomorphic off the real axis is
holomorphic (Painlevé's theorem for the real axis).
-/

open Complex Set
open scoped Interval

namespace Published2.Links.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ} {f : ℂ → E}

private theorem boundary_eq_zero {z w : ℂ} (hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hd : ∀ x ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], x.im ≠ 0 → DifferentiableAt ℂ f x)
    (h0 : 0 ∉ Ioo (min z.im w.im) (max z.im w.im)) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I)) = 0 :=
  integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w hc fun x hx =>
    (hd x ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
      fun h => h0 (h ▸ hx.2)).differentiableWithinAt

/-- **The real axis is removable**: a continuous function on an open set `U` that is
complex-differentiable at the points of `U` that are not real is so on all of `U`. -/
theorem differentiableOn_of_off_real [CompleteSpace E] (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) : DifferentiableOn ℂ f U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1 ⟨fun z w h => ?_, hc⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  by_cases h0 : 0 ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have h0' : 0 ∈ [[z.im, w.im]] := Ioo_subset_Icc_self h0
    have hz : [[z.im, 0]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc left_mem_uIcc h0'
    have hw : [[0, w.im]] ⊆ [[z.im, w.im]] := uIcc_subset_uIcc h0' right_mem_uIcc
    have h₁ := boundary_eq_zero (f := f) (z := z) (w := ⟨w.re, 0⟩)
      (hc.mono fun x hx => h ⟨hx.1, hz hx.2⟩)
      (fun x hx => hd x (h ⟨hx.1, hz hx.2⟩)) (by simpa using le_of_lt)
    have h₂ := boundary_eq_zero (f := f) (z := ⟨z.re, 0⟩) (w := w)
      (hc.mono fun x hx => h ⟨hx.1, hw hx.2⟩)
      (fun x hx => hd x (h ⟨hx.1, hw hx.2⟩)) (by simpa using le_of_lt)
    have hi : ∀ c ∈ [[z.re, w.re]], ∀ {a b : ℝ}, [[a, b]] ⊆ [[z.im, w.im]] →
        IntervalIntegrable (fun y : ℝ => f (c + y * I)) MeasureTheory.volume a b := by
      refine fun c hc' a b hab => ContinuousOn.intervalIntegrable ?_
      exact hc.comp (by fun_prop) fun y hy => h ⟨by simpa using hc', by simpa using hab hy⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ right_mem_uIcc hz)
      (hi _ right_mem_uIcc hw), ← intervalIntegral.integral_add_adjacent_intervals
      (hi _ left_mem_uIcc hz) (hi _ left_mem_uIcc hw), smul_add, smul_add, ← add_zero (0 : E)]
    nth_rw 1 [← h₁]
    rw [← h₂]
    abel
  · exact boundary_eq_zero (hc.mono h) (fun x hx => hd x (h hx)) h0

end Published2.Links.Analysis
