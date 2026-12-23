/-
Spiral staircases over a surface with a band.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Spiral staircases

Parallel copies of a surface are cut open along the middle of a band, and the right side of each is
joined to the left side of the next.  The result is a cyclic covering of the surface.  Of the lowest
copy only a part is kept, which contains the band.

## Main definitions

* `InstantonKnot.ramp`: the height of the stairs across the band.
* `InstantonKnot.wind b`: the map to the circle that winds once across the collar `b`.
* `InstantonKnot.stairs k b A`: the staircase with `k` floors, the lowest one being `A`.
-/

open Function Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*}

/-- The ramp from `0` at time `-1` to `1` at time `1`. -/
def ramp (t : ℝ) : ℝ := max 0 (min 1 ((1 + t) / 2))

/-- The map to the circle that winds once, backwards, across the collar and is `1` outside. -/
def wind {P : Type*} (b : P × ℝ → S) : S → Circle :=
  extend b (fun p => Circle.exp (-(2 * Real.pi * ramp p.2))) 1

/-- The map that winds once is `1` off the middle part of the collar. -/
theorem wind_apply_of_le {P : Type*} {b : P × ℝ → S} (hb : Injective b) {p : P} {s : ℝ}
    (hs : 1 ≤ |s|) : wind b (b (p, s)) = 1 := by
  rw [wind, hb.extend_apply]
  rcases le_abs.1 hs with h | h
  · rw [show ramp s = 1 by
      rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one], mul_one, Circle.exp_neg,
      Circle.exp_two_pi, inv_one]
  · rw [show ramp s = 0 by
      rw [ramp, max_eq_left (min_le_of_right_le (by linarith))], mul_zero, neg_zero,
      Circle.exp_zero]

theorem wind_of_notMem {P : Type*} {b : P × ℝ → S} {p : S} (hp : p ∉ range b) : wind b p = 1 :=
  extend_apply' _ _ _ hp

/-- The staircase with `k` floors over a surface with a band, the lowest floor being `A`. -/
def stairs (k : ℕ) (b : Circle × ℝ → S) (A : Set S) : Set (S × Circle) :=
  {p | p.2 ^ k = wind b p.1 ∧ (p.1 ∈ A ∨ p.2 ≠ 1)}

end FurtherProofs.InstantonKnot
