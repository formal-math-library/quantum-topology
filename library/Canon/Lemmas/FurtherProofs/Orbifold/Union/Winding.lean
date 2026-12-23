/-
Times on the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Times on the circle

The line is wound round the circle, and a unit of the time is a whole turn.

## Main results

* `FurtherProofs.Orbifold.circleExp_eq_iff`: times of the same point.
* `FurtherProofs.Orbifold.exists_circleExp_eq_iff`: a whole turn.
* `FurtherProofs.Orbifold.exists_circleExp_eq_iff_neg`,
  `FurtherProofs.Orbifold.exists_circleExp_eq_iff_pos`: the two halves of the circle.
-/

open scoped Real
open Set

namespace FurtherProofs.Orbifold

/-- The real points of the circle. -/
theorem circle_eq_one_or_eq_neg_one {z : Circle} (h : (z : ℂ).im = 0) :
    (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at h1
  exact h1.imp (fun h1 => Complex.ext h1 h) fun h1 => Complex.ext h1 (by simpa using h)

/-- The points on the circle at two times. -/
theorem circleExp_eq_iff {s t : ℝ} : Circle.exp (-(2 * π * s)) = Circle.exp (-(2 * π * t)) ↔
    ∃ m : ℤ, s = t + m := by
  have h0 (m : ℤ) : -(2 * π * s) = -(2 * π * t) + m * (2 * π) ↔ s = t + (-m : ℤ) := by
    push_cast
    refine ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    have h1 : 2 * π * (s - (t - m)) = 0 := by linear_combination -h
    linarith [(mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne']
  rw [Circle.exp_eq_exp]
  exact ⟨fun ⟨m, hm⟩ => ⟨-m, (h0 m).1 hm⟩, fun ⟨m, hm⟩ => ⟨-m, (h0 (-m)).2 (by rwa [neg_neg])⟩⟩

/-- A whole turn meets all points of the circle but one. -/
theorem exists_circleExp_eq_iff {c : ℝ} {z : Circle} :
    (∃ t ∈ Ioo c (c + 1), Circle.exp (-(2 * π * t)) = z) ↔ z ≠ Circle.exp (-(2 * π * c)) := by
  constructor
  · rintro ⟨t, ht, rfl⟩ h
    obtain ⟨m, rfl⟩ := circleExp_eq_iff.1 h
    have h1 : 0 < m := by exact_mod_cast (lt_add_iff_pos_right c).1 ht.1
    have h2 : m < 1 := by exact_mod_cast (add_lt_add_iff_left c).1 ht.2
    omega
  · intro h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have h1 : Circle.exp θ = Circle.exp (-(2 * π * (-θ / (2 * π)))) := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg]
    have h2 : Circle.exp (-(2 * π * (c + Int.fract (-θ / (2 * π) - c)))) = Circle.exp θ := by
      rw [h1]
      refine circleExp_eq_iff.2 ⟨-⌊-θ / (2 * π) - c⌋, ?_⟩
      rw [← Int.self_sub_floor]
      push_cast
      ring
    refine ⟨_, ⟨lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne fun h3 => h ?_),
      add_lt_add_right (Int.fract_lt_one _) _⟩, h2⟩
    rw [← h2, ← h3, add_zero]

private theorem im_circleExp (t : ℝ) :
    (Circle.exp (-(2 * π * t)) : ℂ).im = -Real.sin (2 * π * t) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- The sign of the imaginary part during a whole turn. -/
private theorem im_circleExp_neg_iff {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((Circle.exp (-(2 * π * t)) : ℂ).im < 0 ↔ t < 1 / 2) ∧
      (0 < (Circle.exp (-(2 * π * t)) : ℂ).im ↔ 1 / 2 < t) := by
  have h0 := Real.pi_pos
  rw [im_circleExp, neg_lt_zero, neg_pos]
  obtain h | rfl | h := lt_trichotomy t (1 / 2)
  · have h1 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * t) (by have := ht.1; positivity)
      (by nlinarith)
    exact ⟨iff_of_true h1 h, iff_of_false h1.le.not_gt h.le.not_gt⟩
  · have h1 : Real.sin (2 * π * (1 / 2)) = 0 := by
      rw [show 2 * π * (1 / 2) = π by ring, Real.sin_pi]
    rw [h1]
    exact ⟨iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_false (lt_irrefl _) (lt_irrefl _)⟩
  · have h1 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * t - π) (by nlinarith)
      (by nlinarith [ht.2])
    rw [Real.sin_sub_pi, neg_pos] at h1
    exact ⟨iff_of_false h1.le.not_gt h.le.not_gt, iff_of_true h1 h⟩

/-- The lower half of the circle. -/
theorem exists_circleExp_eq_iff_neg {z : Circle} :
    (∃ t ∈ Ioo (0 : ℝ) (1 / 2), Circle.exp (-(2 * π * t)) = z) ↔ (z : ℂ).im < 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (im_circleExp_neg_iff ⟨ht.1, by linarith [ht.2]⟩).1.2 ht.2
  · intro h
    obtain ⟨t, ht, rfl⟩ := (exists_circleExp_eq_iff (c := 0) (z := z)).2 fun h1 => by simp [h1] at h
    rw [zero_add] at ht
    exact ⟨t, ⟨ht.1, (im_circleExp_neg_iff ht).1.1 h⟩, rfl⟩

/-- The upper half of the circle. -/
theorem exists_circleExp_eq_iff_pos {z : Circle} :
    (∃ t ∈ Ioo (1 / 2 : ℝ) 1, Circle.exp (-(2 * π * t)) = z) ↔ 0 < (z : ℂ).im := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (im_circleExp_neg_iff ⟨by linarith [ht.1], ht.2⟩).2.2 ht.1
  · intro h
    obtain ⟨t, ht, rfl⟩ := (exists_circleExp_eq_iff (c := 0) (z := z)).2 fun h1 => by simp [h1] at h
    rw [zero_add] at ht
    exact ⟨t, ⟨(im_circleExp_neg_iff ht).2.1 h, ht.2⟩, rfl⟩

end FurtherProofs.Orbifold
