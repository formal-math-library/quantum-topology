/-
Bounds for the profiles of the loops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Profiles
import Mathlib.Tactic.Ring

/-!
# The graphs of the profiles

On a window of length one the profile `g` is given by one formula, and below or above a height the
profile `f` is described by the two inverses `risingTime` and `fallingTime` of its slopes.

## Main statements

* `FloerTheory.BorderedUniqueness.sideways_window`: the formula for `g`.
* `FloerTheory.BorderedUniqueness.upright_lt_iff`, `FloerTheory.BorderedUniqueness.lt_upright_iff`:
  the two sides of the graph of `f`.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The time at which `f` rises through the height `y`. -/
def risingTime (y : ℝ) : ℝ :=
  1 / 20 + 5 / 42 * (y + 39 / 100)

/-- The time at which `f` falls through the height `y`. -/
def fallingTime (y : ℝ) : ℝ :=
  1 - 2 / 21 * (y + 39 / 100)

/-- The formula for `g` on a window of length one. -/
theorem sideways_window {y : ℝ} (h : y ∈ Icc (-(11 / 25) : ℝ) (14 / 25)) :
    sideways y = max (-(1 / 40))
      (min (7 / 20) (min (5 * (y + 67 / 200)) (-(5 / 4) * (y - 27 / 50)))) := by
  obtain ⟨h1, h2⟩ := h
  rcases le_or_gt y (1 / 2) with hy | hy
  · rw [sideways_eq ⟨by linarith, hy⟩, sidewaysPeriod,
      max_eq_left (show -(5 / 4 : ℝ) * (y + 23 / 50) ≤ -(1 / 40) by linarith)]
  · have he := sideways_add_int y (-1)
    push_cast at he
    rw [← he, sideways_eq ⟨by linarith, by linarith⟩, sidewaysPeriod,
      max_eq_right (show -(1 / 40 : ℝ) ≤ -(5 / 4) * (y + -1 + 23 / 50) by linarith),
      max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))),
      min_eq_right (show min (5 * (y + 67 / 200)) (-(5 / 4) * (y - 27 / 50)) ≤ (7 / 20 : ℝ) from
        (min_le_right _ _).trans (by linarith)),
      min_eq_right (show -(5 / 4 : ℝ) * (y - 27 / 50) ≤ 5 * (y + 67 / 200) by linarith),
      max_eq_right (show -(1 / 40 : ℝ) ≤ -(5 / 4) * (y - 27 / 50) by linarith)]
    ring

/-- The formula for `g` on the window above. -/
theorem sideways_window_succ {y : ℝ} (h : y ∈ Icc (14 / 25 : ℝ) (39 / 25)) :
    sideways y = max (-(1 / 40))
      (min (7 / 20) (min (5 * (y - 133 / 200)) (-(5 / 4) * (y - 77 / 50)))) := by
  have he := sideways_add_int y (-1)
  push_cast at he
  rw [← he, sideways_window ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring_nf

/-- `f` on its period is below `y` before it rises through `y` or after it falls through it. -/
theorem upright_lt_iff {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    upright t < y ↔ -(39 / 100) < y ∧ (9 / 20 < y ∨ t < risingTime y ∨ fallingTime y < t) := by
  rw [upright_eq ht, uprightPeriod, max_lt_iff, min_lt_iff, min_lt_iff, risingTime, fallingTime]
  refine and_congr_right fun _ => or_congr_right (or_congr ?_ ?_) <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- `f` on its period is above `y` between rising and falling through it. -/
theorem lt_upright_iff {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    y < upright t ↔ y < -(39 / 100) ∨ y < 9 / 20 ∧ risingTime y < t ∧ t < fallingTime y := by
  rw [upright_eq ht, uprightPeriod, lt_max_iff, lt_min_iff, lt_min_iff, risingTime, fallingTime]
  refine or_congr_right (and_congr_right fun _ => and_congr ?_ ?_) <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

end FloerTheory.BorderedUniqueness
