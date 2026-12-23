/-
The two profiles of the loops in the picture of the diagonal piece.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Profiles of the loops

In the picture of the diagonal piece on the torus the loops are the graphs `x = g y` and
`(t + g (f t), f t)` of two periodic piecewise linear functions, the profiles.  Their slopes and
levels are chosen so that each loop meets the axes as the crossings of the piece ask and keeps
away from the square round the origin.

## Main definitions

* `FloerTheory.BorderedUniqueness.sideways`: the profile `g`.
* `FloerTheory.BorderedUniqueness.upright`: the profile `f`.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- One period of the profile `g`, on `[-1/2, 1/2]`. -/
def sidewaysPeriod (y : ℝ) : ℝ :=
  max (max (-(1 / 40)) (-(5 / 4) * (y + 23 / 50)))
    (min (7 / 20) (min (5 * (y + 67 / 200)) (-(5 / 4) * (y - 27 / 50))))

/-- The sideways profile `g`. -/
def sideways (y : ℝ) : ℝ :=
  sidewaysPeriod (Int.fract (y + 1 / 2) - 1 / 2)

/-- One period of the profile `f`, on `[0, 1]`. -/
def uprightPeriod (t : ℝ) : ℝ :=
  max (-(39 / 100)) (min (9 / 20)
    (min (42 / 5 * (t - 1 / 20) - 39 / 100) (21 / 2 * (1 - t) - 39 / 100)))

/-- The upright profile `f`. -/
def upright (t : ℝ) : ℝ :=
  uprightPeriod (Int.fract t)

/-- The period of `g` fits. -/
theorem sidewaysPeriod_neg_half : sidewaysPeriod (-(1 / 2)) = sidewaysPeriod (1 / 2) := by
  norm_num [sidewaysPeriod]

/-- The period of `f` fits. -/
theorem uprightPeriod_zero : uprightPeriod 0 = uprightPeriod 1 := by
  norm_num [uprightPeriod]

/-- On its period `g` is that period. -/
theorem sideways_eq {y : ℝ} (h : y ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    sideways y = sidewaysPeriod y := by
  rcases h.2.eq_or_lt with rfl | h'
  · rw [sideways, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Int.fract_one,
      show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, sidewaysPeriod_neg_half]
  · rw [sideways, Int.fract_eq_self.2 ⟨by linarith [h.1], by linarith⟩, add_sub_cancel_right]

/-- On its period `f` is that period. -/
theorem upright_eq {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : upright t = uprightPeriod t := by
  rcases h.2.eq_or_lt with rfl | h'
  · rw [upright, Int.fract_one, uprightPeriod_zero]
  · rw [upright, Int.fract_eq_self.2 ⟨h.1, h'⟩]

/-- The profile `g` has period one. -/
theorem sideways_add_int (y : ℝ) (n : ℤ) : sideways (y + n) = sideways y := by
  rw [sideways, sideways, add_right_comm, Int.fract_add_intCast]

/-- The profile `f` has period one. -/
theorem upright_add_int (t : ℝ) (n : ℤ) : upright (t + n) = upright t := by
  rw [upright, upright, Int.fract_add_intCast]

/-- The profile `g` is continuous. -/
theorem continuous_sideways : Continuous sideways := by
  have h : ContinuousOn (fun s : ℝ => sidewaysPeriod (s - 1 / 2)) (Set.Icc 0 1) := by
    unfold sidewaysPeriod
    fun_prop
  exact (h.comp_fract'' (by norm_num [sidewaysPeriod])).comp (continuous_id.add continuous_const)

/-- The profile `f` is continuous. -/
theorem continuous_upright : Continuous upright := by
  have h : ContinuousOn uprightPeriod (Set.Icc 0 1) := by
    unfold uprightPeriod
    fun_prop
  exact h.comp_fract'' uprightPeriod_zero

/-- The range of `g`. -/
theorem sideways_mem (y : ℝ) : sideways y ∈ Set.Icc (-(1 / 40) : ℝ) (7 / 20) := by
  refine ⟨le_max_of_le_left (le_max_left _ _), max_le (max_le (by norm_num) ?_) (min_le_left _ _)⟩
  nlinarith [Int.fract_nonneg (y + 1 / 2)]

/-- The range of `f`. -/
theorem upright_mem (t : ℝ) : upright t ∈ Set.Icc (-(39 / 100) : ℝ) (9 / 20) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

end FloerTheory.BorderedUniqueness
