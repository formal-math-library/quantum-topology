/-
Diffeomorphisms of the unit ball that push its interior in one direction.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pushing the interior of the ball

For a vector `v` and a number `s` with `|s| * ‖v‖ < 1 / 2` the map
`x ↦ x + s * (1 - ‖x‖ ^ 2) • v` carries the closed unit ball bijectively onto itself and fixes the
sphere.  Its inverse solves a quadratic equation, so it is smooth as well.  The map carries a flat
disc through the centre, orthogonal to `v`, onto a piece of a paraboloid.

## Main definitions and results

* `FurtherNotions.BallPush.push`, `FurtherNotions.BallPush.pull`: the map and its inverse.
* `FurtherNotions.BallPush.pull_push`, `FurtherNotions.BallPush.push_pull`: they are inverse to each other.
* `FurtherNotions.BallPush.contDiffOn_pull`: the inverse is smooth on the ball.
-/

open Metric Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherNotions.BallPush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v x y : E} {s : ℝ}

/-- The map that pushes the centre of the ball to `s • v` and fixes the sphere. -/
def push (v : E) (s : ℝ) (x : E) : E := x + (s * (1 - ‖x‖ ^ 2)) • v

/-- The discriminant of the equation `s ‖v‖² u² + (1 - 2 s ⟪y, v⟫) u = s (1 - ‖y‖²)`, which says
that `FurtherNotions.BallPush.push` carries `y - u • v` to `y`. -/
def discriminant (v : E) (s : ℝ) (y : E) : ℝ :=
  (1 - 2 * s * ⟪y, v⟫_ℝ) ^ 2 + 4 * s ^ 2 * ‖v‖ ^ 2 * (1 - ‖y‖ ^ 2)

/-- The inverse of `FurtherNotions.BallPush.push` on the closed unit ball, when `|s| * ‖v‖ < 1 / 2`. -/
def pull (v : E) (s : ℝ) (y : E) : E :=
  y - (2 * s * (1 - ‖y‖ ^ 2) / (1 - 2 * s * ⟪y, v⟫_ℝ + √(discriminant v s y))) • v

/-- The push is smooth in the number and the point. -/
theorem contDiff_push : ContDiff ℝ ∞ fun p : ℝ × E => push v p.1 p.2 :=
  contDiff_snd.add ((contDiff_fst.mul (contDiff_const.sub (contDiff_snd.norm_sq ℝ))).smul
    contDiff_const)

/-- Points of the sphere are fixed. -/
theorem push_of_norm_eq (hx : ‖x‖ = 1) : push v s x = x := by simp [push, hx]

omit [InnerProductSpace ℝ E] in
/-- The factor that vanishes on the sphere is not negative on the ball. -/
private theorem factor_nonneg (hx : ‖x‖ ≤ 1) : 0 ≤ 1 - ‖x‖ ^ 2 :=
  sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx)

/-- The linear coefficient of the equation is positive. -/
private theorem coefficient_pos (hs : |s| * ‖v‖ < 1 / 2) (hy : ‖y‖ ≤ 1) :
    0 < 1 - 2 * s * ⟪y, v⟫_ℝ := by
  have h1 : |s * ⟪y, v⟫_ℝ| < 1 / 2 := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)) hs
    exact (abs_real_inner_le_norm y v).trans (mul_le_of_le_one_left (norm_nonneg v) hy)
  linarith [(abs_lt.1 h1).2]

/-- The discriminant is positive. -/
private theorem discriminant_pos (hs : |s| * ‖v‖ < 1 / 2) (hy : ‖y‖ ≤ 1) :
    0 < discriminant v s y :=
  add_pos_of_pos_of_nonneg (pow_pos (coefficient_pos hs hy) 2)
    (mul_nonneg (by positivity) (factor_nonneg hy))

/-- The denominator of the solution is positive. -/
private theorem denominator_pos (hs : |s| * ‖v‖ < 1 / 2) (hy : ‖y‖ ≤ 1) :
    0 < 1 - 2 * s * ⟪y, v⟫_ℝ + √(discriminant v s y) :=
  add_pos_of_pos_of_nonneg (coefficient_pos hs hy) (Real.sqrt_nonneg _)

/-- The ball is mapped to itself. -/
theorem mapsTo_push (hs : |s| * ‖v‖ < 1 / 2) :
    MapsTo (push v s) (closedBall 0 1) (closedBall 0 1) := fun x hx => by
  rw [mem_closedBall_zero_iff] at hx ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (factor_nonneg hx), mul_right_comm]
  nlinarith [mul_le_mul_of_nonneg_right hs.le (factor_nonneg hx), sq_nonneg (1 - ‖x‖)]

/-- The square of the norm of a point moved along `v`. -/
private theorem norm_sub_smul_sq (u : ℝ) :
    ‖y - u • v‖ ^ 2 = ‖y‖ ^ 2 - 2 * u * ⟪y, v⟫_ℝ + u ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The inverse undoes the push on the ball. -/
theorem pull_push (hs : |s| * ‖v‖ < 1 / 2) (hx : ‖x‖ ≤ 1) : pull v s (push v s x) = x := by
  have hm := mem_closedBall_zero_iff.1 (mapsTo_push hs (mem_closedBall_zero_iff.2 hx))
  have ha := coefficient_pos hs hx
  have hd := denominator_pos hs hm
  generalize hy : push v s x = y at hm hd ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = s * (1 - ‖x‖ ^ 2) := ⟨_, rfl⟩
  have hxy : x = y - u • v := by rw [← hy, push, hu, add_sub_cancel_right]
  have hi : ⟪x, v⟫_ℝ = ⟪y, v⟫_ℝ - u * ‖v‖ ^ 2 := by
    rw [hxy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hq : u = s * (1 - (‖y‖ ^ 2 - 2 * u * ⟪y, v⟫_ℝ + u ^ 2 * ‖v‖ ^ 2)) := by
    rw [← norm_sub_smul_sq, ← hxy]
    exact hu
  have hr : √(discriminant v s y) = 1 - 2 * s * ⟪x, v⟫_ℝ := by
    rw [show discriminant v s y = (1 - 2 * s * ⟪x, v⟫_ℝ) ^ 2 by
      rw [discriminant, hi]
      linear_combination (-4 * s * ‖v‖ ^ 2) * hq, Real.sqrt_sq ha.le]
  rw [pull, show 2 * s * (1 - ‖y‖ ^ 2) / (1 - 2 * s * ⟪y, v⟫_ℝ + √(discriminant v s y)) = u by
    rw [div_eq_iff hd.ne', hr, hi]
    linear_combination (-2) * hq, ← hxy]

/-- The step of the inverse solves the equation of the push. -/
private theorem step_eq (hs : |s| * ‖v‖ < 1 / 2) (hy : ‖y‖ ≤ 1) :
    s * (1 - ‖pull v s y‖ ^ 2) =
      2 * s * (1 - ‖y‖ ^ 2) / (1 - 2 * s * ⟪y, v⟫_ℝ + √(discriminant v s y)) := by
  have hd := (denominator_pos hs hy).ne'
  have hr := Real.sq_sqrt (discriminant_pos hs hy).le
  rw [pull, norm_sub_smul_sq]
  generalize √(discriminant v s y) = r at hd hr ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * s * (1 - ‖y‖ ^ 2) / (1 - 2 * s * ⟪y, v⟫_ℝ + r) := ⟨_, rfl⟩
  have h1 : u * (1 - 2 * s * ⟪y, v⟫_ℝ + r) = 2 * s * (1 - ‖y‖ ^ 2) := by
    rw [hu, div_mul_cancel₀ _ hd]
  have h2 : r - (1 - 2 * s * ⟪y, v⟫_ℝ) = 2 * s * u * ‖v‖ ^ 2 := mul_left_cancel₀ hd (by
    rw [discriminant] at hr
    linear_combination hr - 2 * s * ‖v‖ ^ 2 * h1)
  rw [← hu]
  linear_combination (-1 / 2) * h1 + (u / 2) * h2

/-- The push undoes the inverse on the ball. -/
theorem push_pull (hs : |s| * ‖v‖ < 1 / 2) (hy : ‖y‖ ≤ 1) : push v s (pull v s y) = y := by
  rw [push, step_eq hs hy, pull, sub_add_cancel]

/-- The inverse maps the ball to itself. -/
theorem mapsTo_pull (hs : |s| * ‖v‖ < 1 / 2) :
    MapsTo (pull v s) (closedBall 0 1) (closedBall 0 1) := fun y hy => by
  rw [mem_closedBall_zero_iff] at hy ⊢
  rcases eq_or_ne s 0 with rfl | h0
  · simpa [pull] using hy
  have h := step_eq hs hy
  rw [show 2 * s * (1 - ‖y‖ ^ 2) = s * (2 * (1 - ‖y‖ ^ 2)) by ring, mul_div_assoc] at h
  have h1 : 0 ≤ 1 - ‖pull v s y‖ ^ 2 := by
    rw [mul_left_cancel₀ h0 h]
    exact div_nonneg (mul_nonneg zero_le_two (factor_nonneg hy)) (denominator_pos hs hy).le
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (sub_nonneg.1 h1)

/-- The inverse is smooth on the ball. -/
theorem contDiffOn_pull (hs : |s| * ‖v‖ < 1 / 2) :
    ContDiffOn ℝ ∞ (pull v s) (closedBall 0 1) := by
  have hi : ContDiff ℝ ∞ fun y : E => ⟪y, v⟫_ℝ := contDiff_id.inner ℝ contDiff_const
  have hn : ContDiff ℝ ∞ fun y : E => 1 - ‖y‖ ^ 2 := contDiff_const.sub (contDiff_id.norm_sq ℝ)
  have hb : ContDiff ℝ ∞ fun y : E => 1 - 2 * s * ⟪y, v⟫_ℝ :=
    contDiff_const.sub (contDiff_const.mul hi)
  have hD : ContDiff ℝ ∞ (discriminant v s) := (hb.pow 2).add (contDiff_const.mul hn)
  exact contDiffOn_id.sub (((contDiff_const.mul hn).contDiffOn.div
    (hb.contDiffOn.add (hD.contDiffOn.sqrt fun y hy =>
      (discriminant_pos hs (mem_closedBall_zero_iff.1 hy)).ne'))
    fun y hy => (denominator_pos hs (mem_closedBall_zero_iff.1 hy)).ne').smul contDiffOn_const)

end FurtherNotions.BallPush

end
