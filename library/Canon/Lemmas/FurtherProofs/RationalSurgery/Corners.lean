/-
A triangle about the origin of the complex plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A triangle about the origin

The triangle with vertices `i`, `-1 - i` and `1` has the origin in its interior, and the arguments
along its sides add up to one turn.

## Main results

* `FurtherProofs.RationalSurgery.corner_combination_ne_zero`: the lines through two vertices miss
  the origin.
* `FurtherProofs.RationalSurgery.log_corners`: the arguments along the sides.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery

/-- The vertices of a triangle about the origin. -/
def corner (k : Fin 3) : ℂ := ⟨![0, -1, 1] k, ![1, -1, 0] k⟩

/-- The line through two vertices of the triangle has an equation `r x + s y = 1`. -/
theorem exists_line_corner (a b : Fin 3) : ∃ r s : ℝ,
    r * (corner a).re + s * (corner a).im = 1 ∧ r * (corner b).re + s * (corner b).im = 1 := by
  refine ⟨![![-2, -2, 1], ![-2, -2, 1], ![1, 1, 1]] a b,
    ![![1, 1, 1], ![1, 1, -2], ![1, -2, 1]] a b, ?_⟩
  fin_cases a <;> fin_cases b <;> norm_num [corner]

/-- The lines through two vertices of the triangle miss the origin. -/
theorem corner_combination_ne_zero (a b : Fin 3) {u v : ℝ} (h : u + v = 1) :
    u • corner a + v • corner b ≠ 0 := fun h0 => by
  obtain ⟨r, s, ha, hb⟩ := exists_line_corner a b
  have hx : u * (corner a).re + v * (corner b).re = 0 := by simpa using congrArg Complex.re h0
  have hy : u * (corner a).im + v * (corner b).im = 0 := by simpa using congrArg Complex.im h0
  refine one_ne_zero (α := ℝ) ?_
  linear_combination r * hx + s * hy - u * ha - v * hb - h

/-- The point `r (-1 + i)` has the argument `3 π / 4`. -/
theorem log_neg_add_I {r : ℝ} (hr : 0 < r) :
    Complex.log (r * (-1 + Complex.I)) =
      (Real.log (r * √2) : ℝ) + (Real.pi - Real.pi / 4 : ℝ) * Complex.I := by
  have hs : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt zero_le_two
  have e : (r : ℂ) * (-1 + Complex.I) = ((r * √2 : ℝ) : ℂ) *
      Complex.exp ((Real.pi - Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    linear_combination (r / 2 * (1 - Complex.I)) * hs
  have hpi := Real.pi_pos
  rw [e, Complex.log_ofReal_mul (by positivity) (Complex.exp_ne_zero _),
    Complex.log_exp (by simp; linarith) (by simp; linarith)]

/-- The arguments along the sides of the triangle add up to one turn. -/
theorem log_corners : Complex.log (-1 + Complex.I) + Complex.log ((-1 + Complex.I) / 2) =
    Complex.log (-Complex.I) + 2 * Real.pi * Complex.I := by
  have h1 := log_neg_add_I one_pos
  have h2 := log_neg_add_I (one_half_pos (α := ℝ))
  have h3 : Real.log (1 * √2) + Real.log (1 / 2 * √2) = 0 := by
    rw [← Real.log_mul (by positivity) (by positivity),
      show 1 * √2 * (1 / 2 * √2) = 1 by linear_combination Real.mul_self_sqrt zero_le_two / 2,
      Real.log_one]
  have h4 := congrArg ((↑) : ℝ → ℂ) h3
  rw [show (-1 + Complex.I) / 2 = (1 / 2 : ℝ) * (-1 + Complex.I) by push_cast; ring, h2,
    show Complex.log (-1 + Complex.I) = _ from (by simp : _ = _).trans h1, Complex.log_neg_I]
  push_cast at h4 ⊢
  linear_combination h4

end FurtherProofs.RationalSurgery
