/-
The directions of the lines of a fan in a neck.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Neck

/-!
# The lines of a neck

The lines of a fan in a neck are transverse to its middle disc and normal to its wall. The second
coordinate direction, which on the wall is normal at two points of the middle circle only, nowhere
points along the lines except at one of these two points.

## Main results

* `mul_neckLine_two_pos`: the lines leave the middle disc.
* `neckLine_of_neck_eq_zero`: they are normal to the wall.
* `neckLine_one_lt_norm`: the second coordinate direction is not that of the lines.
-/

open scoped ContDiff

namespace FurtherProofs.KuperbergFramed

variable {q : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}

/-- The third coordinate of the lines. -/
theorem mul_neckLine_two (hε : ε = 1 ∨ ε = -1) : ε * neckLine ε q 2 =
    -neck q + 2 * (ε * q 2) * (2 - ε * q 2) := by
  rcases hε with rfl | rfl <;> simp [neckLine, neck] <;> ring

/-- **The lines leave the middle disc**, except at its boundary circle. -/
theorem mul_neckLine_two_pos (hε : ε = 1 ∨ ε = -1) (hq : neck q ≤ 0) (h0 : 0 ≤ ε * q 2)
    (h1 : ε * q 2 ≤ 1) (hne : neck q ≠ 0 ∨ q 2 ≠ 0) : 0 < ε * neckLine ε q 2 := by
  rw [mul_neckLine_two hε]
  have h2 : 0 ≤ 2 * (ε * q 2) * (2 - ε * q 2) := mul_nonneg (by linarith) (by linarith)
  rcases hne with hne | hne
  · have := hq.lt_of_ne hne
    linarith
  · have h3 : 0 < ε * q 2 := h0.lt_of_ne fun h => hne ((mul_eq_zero.1 h.symm).resolve_left (by
      rcases hε with rfl | rfl <;> norm_num))
    have h4 : 0 < 2 * (ε * q 2) * (2 - ε * q 2) := mul_pos (by linarith) (by linarith)
    linarith

/-- **The lines are normal to the wall** of the neck. -/
theorem neckLine_of_neck_eq_zero (hε : ε = 1 ∨ ε = -1) (hq : neck q = 0) :
    neckLine ε q = (ε * q 2 - 2) • !₂[2 * q 0, 2 * q 1, -2 * q 2] := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [neck] at hq
  ext i
  fin_cases i
  · simp [neckLine]
    ring
  · simp [neckLine]
    ring
  · simp [neckLine]
    linear_combination -ε * hq

/-- **The second coordinate direction is not that of the lines**, except at one point. -/
theorem neckLine_one_lt_norm (hε : ε = 1 ∨ ε = -1) (hq : neck q ≤ 0) (h0 : 0 ≤ ε * q 2)
    (h1 : ε * q 2 ≤ 1) (hne : q ≠ !₂[0, -1, 0]) : neckLine ε q 1 < ‖neckLine ε q‖ := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hn : ‖neckLine ε q‖ ^ 2 = neckLine ε q 0 ^ 2 + neckLine ε q 1 ^ 2 + neckLine ε q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hpos : 0 < neckLine ε q 0 ^ 2 + neckLine ε q 2 ^ 2 ∨ neckLine ε q 1 < 0 := by
    by_cases h2 : neck q ≠ 0 ∨ q 2 ≠ 0
    · have h3 := mul_neckLine_two_pos hε hq h0 h1 h2
      have h4 : neckLine ε q 2 ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact h3.false
      exact .inl (by positivity)
    · push Not at h2
      obtain ⟨h2, h3⟩ := h2
      have h4 : q 0 ^ 2 + q 1 ^ 2 = 1 := by
        rw [neck, h3] at h2
        linarith
      have h5 : neckLine ε q 0 = -4 * q 0 := by simp [neckLine, h3]
      have h6 : neckLine ε q 1 = -4 * q 1 := by simp [neckLine, h3]
      by_cases h7 : q 0 = 0
      · refine .inr ?_
        rw [h7] at h4
        rcases sq_eq_one_iff.1 (by linarith : q 1 ^ 2 = 1) with h8 | h8
        · rw [h6, h8]
          norm_num
        · refine absurd ?_ hne
          ext i
          fin_cases i <;> simp [h7, h8, h3]
      · refine .inl ?_
        rw [h5]
        positivity
  rcases hpos with hpos | hpos
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [hn]
    linarith
  · exact hpos.trans_le (norm_nonneg _)

end FurtherProofs.KuperbergFramed
