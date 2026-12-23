/-
The clock and the hat of the motion of the fans over segments with moving ends.
-/
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The clock and the hat of a fan motion

The straight foam of a web stands still below the height `1/3` and above `2/3`.  When an end of a
segment moves by `δ` as the clock `fanTime` runs from `0` to `1`, the wall over the segment stays
a fan of four triangles from its centre if the point at the share `P` of the segment moves by
`fanHat τ P • δ`: this is affine on each of the four triangles of the square of `(τ, P)` cut by
its diagonals.

* `FloerLinks.SmallMove.fanTime`, `FloerLinks.SmallMove.fanHat`: the clock and the hat.
-/

noncomputable section

namespace FloerLinks.SmallMove

/-- The clock of a moved foam: it runs from `0` to `1` between the heights `1/3` and `2/3`. -/
def fanTime (z : ℝ) : ℝ := max 0 (min 1 (3 * z - 1))

/-- The share of the displacement of an end that a point with the share `P` of the segment has
made at the time `τ`. -/
def fanHat (τ P : ℝ) : ℝ := τ / 2 + (max 0 (τ - 1 + P) - max 0 (τ - P)) / 2

/-- The clock takes its values in the unit interval. -/
theorem fanTime_mem (z : ℝ) : fanTime z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The clock stands at `0` up to the height `1/3`. -/
theorem fanTime_of_le {z : ℝ} (h : z ≤ 1 / 3) : fanTime z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The clock stands at `1` from the height `2/3` on. -/
theorem fanTime_of_ge {z : ℝ} (h : 2 / 3 ≤ z) : fanTime z = 1 := by
  rw [fanTime, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * z - 1), max_eq_right zero_le_one]

/-- The clock is linear between. -/
theorem fanTime_of_mem {z : ℝ} (h : z ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : fanTime z = 3 * z - 1 := by
  rw [fanTime, min_eq_right (by linarith [h.2] : 3 * z - 1 ≤ 1),
    max_eq_right (by linarith [h.1] : (0 : ℝ) ≤ 3 * z - 1)]

/-- The clock is continuous. -/
theorem continuous_fanTime : Continuous fanTime := by
  unfold fanTime
  fun_prop

/-- The hat is continuous. -/
theorem continuous_fanHat : Continuous fun p : ℝ × ℝ => fanHat p.1 p.2 := by
  unfold fanHat
  fun_prop

/-- A point with share zero stands still. -/
theorem fanHat_zero_right {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) 1) : fanHat τ 0 = 0 := by
  rw [fanHat, max_eq_left (add_le_of_le_of_nonpos (sub_nonpos.2 h.2) (by norm_num) : τ - 1 + 0 ≤ 0),
    max_eq_right (by linarith [h.1] : (0 : ℝ) ≤ τ - 0)]
  ring

/-- The end itself moves with the clock. -/
theorem fanHat_one_right {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) 1) : fanHat τ 1 = τ := by
  rw [fanHat, max_eq_right
      (sub_le_iff_le_add.1 (sub_le_sub h.1 (by norm_num)) : (0 : ℝ) ≤ τ - 1 + 1),
    max_eq_left (sub_nonpos.2 h.2 : τ - 1 ≤ 0)]
  ring

/-- Nothing has moved at the start. -/
theorem fanHat_zero_left {P : ℝ} (h : P ∈ Set.Icc (0 : ℝ) 1) : fanHat 0 P = 0 := by
  rw [fanHat, max_eq_left
      (le_sub_iff_add_le.1 (sub_le_sub (by norm_num) h.2) : 0 - 1 + P ≤ (0 : ℝ)),
    max_eq_left (by linarith [h.1] : 0 - P ≤ (0 : ℝ))]
  simp

/-- At the end every point has made its share. -/
theorem fanHat_one_left {P : ℝ} (h : P ∈ Set.Icc (0 : ℝ) 1) : fanHat 1 P = P := by
  rw [fanHat, max_eq_right (add_nonneg (by norm_num) h.1 : (0 : ℝ) ≤ 1 - 1 + P),
    max_eq_right (sub_nonneg.2 h.2 : (0 : ℝ) ≤ 1 - P)]
  ring

/-- The centre moves by a quarter. -/
theorem fanHat_centre : fanHat (1 / 2) (1 / 2) = 1 / 4 := by
  norm_num [fanHat]

/-- The hat moves no faster than the share. -/
theorem abs_fanHat_sub_le (τ P Q : ℝ) : |fanHat τ P - fanHat τ Q| ≤ |P - Q| := by
  have h₁ := abs_max_sub_max_le_abs (τ - 1 + P) (τ - 1 + Q) 0
  have h₂ := abs_max_sub_max_le_abs (τ - P) (τ - Q) 0
  rw [show τ - 1 + P - (τ - 1 + Q) = P - Q by ring] at h₁
  rw [show τ - P - (τ - Q) = -(P - Q) by ring, abs_neg] at h₂
  rw [max_comm _ 0, max_comm _ 0] at h₁ h₂
  rw [show fanHat τ P - fanHat τ Q = (max 0 (τ - 1 + P) - max 0 (τ - 1 + Q) -
    (max 0 (τ - P) - max 0 (τ - Q))) / 2 by unfold fanHat; ring, abs_div, abs_two]
  linarith [abs_sub (max 0 (τ - 1 + P) - max 0 (τ - 1 + Q)) (max 0 (τ - P) - max 0 (τ - Q))]

end FloerLinks.SmallMove
