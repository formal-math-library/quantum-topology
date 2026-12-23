/-
The crossing of the meridians and the parallels of the standard surfaces.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.Knot.StandardCurves

/-!
# The crossing of the meridians and the parallels

The meridian and the parallel of one handle of `F_g` meet once, at the top of the handle, and those
of different handles do not meet.

## Main results

* `FurtherTheory.ColourCurve.meridianPoint_eq_parallelPoint_iff`: where the curves meet.
* `FurtherTheory.ColourCurve.hasDerivAt_meridianPoint`, `hasDerivAt_parallelPoint`: the velocities
  there.
* `FurtherTheory.ColourCurve.meridianPoint_add_smul_notMem`: the normal out of the handlebody there.
-/

open Set FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.ColourCurve

variable {g : ℕ}

/-- Two numbers with the same cosine and sine differ by a multiple of `2π`. -/
theorem cos_eq_and_sin_eq_iff {s t : ℝ} :
    Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Real.cos_add_int_mul_two_pi t k, Real.sin_add_int_mul_two_pi t k⟩

/-- Points in the windows of two handles are equal only if the handles are. -/
theorem eq_of_handlePoint_eq {i j : Fin g} {X X' y y' z z' : ℝ} (hX : |X| ≤ 1 / 3)
    (hX' : |X'| ≤ 1 / 3) (h : handlePoint i X y z = handlePoint j X' y' z') : i = j ∧ X = X' := by
  have h0 := congrArg (handleCoord g i) h
  rw [handleCoord_handlePoint, handleCoord_handlePoint, sub_self, add_zero] at h0
  have hij : i = j := by
    by_contra hne
    have h3 := one_le_abs_index_sub (Ne.symm hne)
    rw [show ((j : ℕ) : ℝ) - (i : ℕ) = X - X' by linarith] at h3
    linarith [abs_sub X X']
  subst hij
  exact ⟨rfl, by linarith⟩

/-- The meridians are disjoint simple closed curves. -/
theorem meridianPoint_eq_iff (i j : Fin g) (s t : ℝ) :
    meridianPoint i s = meridianPoint j t ↔ i = j ∧ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  rw [← cos_eq_and_sin_eq_iff]
  refine ⟨fun h => ⟨(eq_of_handlePoint_eq (by simp) (by simp) h).1, ?_, ?_⟩, ?_⟩
  · have : 1 / 4 + Real.cos s / 12 = 1 / 4 + Real.cos t / 12 := congrArg (fun q : Space => q 2) h
    linarith
  · have : Real.sin s / 12 = Real.sin t / 12 := congrArg (fun q : Space => q 1) h
    linarith
  · rintro ⟨rfl, hc, hs⟩
    rw [meridianPoint, meridianPoint, hc, hs]

/-- The parallels are disjoint simple closed curves. -/
theorem parallelPoint_eq_iff (i j : Fin g) (s t : ℝ) :
    parallelPoint i s = parallelPoint j t ↔ i = j ∧ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  have hX : ∀ t, |Real.cos t / 3| ≤ 1 / 3 := fun t => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.abs_cos_le_one t]
  rw [← cos_eq_and_sin_eq_iff]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hij, hc⟩ := eq_of_handlePoint_eq (hX s) (hX t) h
    have h1 : min 0 (Real.sin s / 3) = min 0 (Real.sin t / 3) := congrArg (fun q : Space => q 1) h
    have h2 : max 0 (Real.sin s / 3) = max 0 (Real.sin t / 3) := congrArg (fun q : Space => q 2) h
    have h3 := min_add_max 0 (Real.sin s / 3)
    have h4 := min_add_max 0 (Real.sin t / 3)
    exact ⟨hij, by linarith, by linarith⟩
  · rintro ⟨rfl, hc, hs⟩
    rw [parallelPoint, parallelPoint, hc, hs]

/-- The meridian of handle `i` and the parallel of handle `j` meet only for `i = j`, and then only
at the top of the handle. -/
theorem meridianPoint_eq_parallelPoint_iff (i j : Fin g) (s t : ℝ) :
    meridianPoint i s = parallelPoint j t ↔ i = j ∧ Real.cos s = 1 ∧ Real.sin t = 1 := by
  constructor
  · intro h
    obtain ⟨rfl, hc⟩ := eq_of_handlePoint_eq (by simp) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [Real.abs_cos_le_one t]) h
    have h2 : 1 / 4 + Real.cos s / 12 = max 0 (Real.sin t / 3) := congrArg (fun q : Space => q 2) h
    have hs := Real.neg_one_le_cos s
    have ht : 0 < Real.sin t := by
      by_contra hc
      rw [max_eq_left (by linarith)] at h2
      linarith
    rw [max_eq_right (by linarith)] at h2
    have hst : Real.sin t = 1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [show Real.cos t = 0 by linarith] at this
      nlinarith
    exact ⟨rfl, by linarith, hst⟩
  · rintro ⟨rfl, hs, ht⟩
    have hs0 : Real.sin s = 0 := by
      have := Real.sin_sq_add_cos_sq s
      rw [hs] at this
      nlinarith
    have ht0 : Real.cos t = 0 := by
      have := Real.sin_sq_add_cos_sq t
      rw [ht] at this
      nlinarith
    simp only [meridianPoint, parallelPoint, hs, ht, hs0, ht0]
    norm_num

/-- The velocity of the meridian at the top of the handle. -/
theorem hasDerivAt_meridianPoint (i : Fin g) {s : ℝ} (hs : Real.cos s = 1) :
    HasDerivAt (meridianPoint i) !₂[0, 1 / 12, 0] s := by
  have hs0 : Real.sin s = 0 := by
    have := Real.sin_sq_add_cos_sq s
    rw [hs] at this
    nlinarith
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact hasDerivAt_const _ _
  · exact ((Real.hasDerivAt_sin s).div_const 12).congr_deriv (by simp [hs])
  · exact (((Real.hasDerivAt_cos s).div_const 12).const_add (1 / 4)).congr_deriv (by simp [hs0])

/-- The velocity of the parallel at the top of the handle. -/
theorem hasDerivAt_parallelPoint (i : Fin g) {t : ℝ} (ht : Real.sin t = 1) :
    HasDerivAt (parallelPoint i) !₂[-(2 / (3 * ((g : ℝ) + 1))), 0, 0] t := by
  have ht0 : Real.cos t = 0 := by
    have := Real.sin_sq_add_cos_sq t
    rw [ht] at this
    nlinarith
  have hpos : ∀ᶠ u in nhds t, 0 < Real.sin u :=
    Real.continuous_sin.continuousAt.eventually (lt_mem_nhds (by rw [ht]; norm_num))
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · refine (((((Real.hasDerivAt_cos t).div_const 3).const_add
      (((i : ℕ) : ℝ) + 1)).const_mul 2).div_const ((g : ℝ) + 1)).sub_const 1 |>.congr_deriv ?_
    rw [ht]
    show _ = -(2 / (3 * ((g : ℝ) + 1)))
    field_simp
  · exact (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (hpos.mono fun u hu => min_eq_left (by positivity))
  · refine (((Real.hasDerivAt_sin t).div_const 3).congr_of_eventuallyEq
      (hpos.mono fun u hu => max_eq_right (by positivity))).congr_deriv ?_
    simp [ht0]

/-- At the top of the handle the upward direction points out of the handlebody. -/
theorem meridianPoint_add_smul_notMem (i : Fin g) {s r : ℝ} (hs : Real.cos s = 1) (hr : 0 < r) :
    meridianPoint i s + r • vertical ∉ standardHandlebody g := by
  have h2 : (meridianPoint i s + r • vertical) 2 = 1 / 3 + r := by
    simp [meridianPoint, handlePoint, vertical, hs]
    norm_num
  rintro ⟨-, -, ⟨-, h⟩ | ⟨-, j, hj⟩⟩
  · linarith
  · rw [coreDistSq, h2] at hj
    have h3 : 1 / 3 + r ≤
        √(handleCoord g j (meridianPoint i s + r • vertical) ^ 2 + (1 / 3 + r) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    nlinarith [sq_nonneg ((meridianPoint i s + r • vertical) 1)]

end FurtherTheory.ColourCurve

end
