/-
The staircases of the proofs as Christoffel paths.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.EuclideanWindow.Periods
import Canon.Published3.Combinatorics.ChristoffelPath

/-!
# Staircases as Christoffel paths

The proofs on the number of Reidemeister moves use a staircase along a vector `(a, b)`, which goes
upwards exactly when it is below the line of this vector.  It makes one step to the right and goes
on as the upper Christoffel path.

## Main results

* `Published3.Links.ChristoffelPath.stairs_succ`
-/

open LowDimensionalTopology.EuclideanWindow

namespace Published3.Links.ChristoffelPath

/-- **The staircase is a Christoffel path after one step to the right.** -/
theorem stairs_succ {a : ℕ} (ha : 0 < a) (b k : ℕ) :
    stairs a b (k + 1) = christoffelPath a b k + (1, 0) := by
  induction k with
  | zero => simp [stairs, christoffelPath, ha.ne']
  | succ k ih =>
    rw [stairs, ih, christoffelPath]
    simp only [ha.ne', false_or, Prod.fst_add, Prod.snd_add, add_zero]
    split_ifs with h1 h2 h2
    · exact absurd h1 h2.not_gt
    · rfl
    · rfl
    · exact absurd (not_lt.1 h1) h2

/-- For a vertical vector the staircase is the Christoffel path. -/
theorem stairs_zero {b : ℕ} (hb : 0 < b) (k : ℕ) : stairs 0 b k = christoffelPath 0 b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stairs, ih, christoffelPath]
    simp [hb.ne']

end Published3.Links.ChristoffelPath
