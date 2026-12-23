/-
The vectors of the horocycles at a cusp in the proofs and the official ones.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Published2.Penner.CuspVector

/-!
# The vectors of the horocycles at a cusp

The proofs about the skein algebra of arcs give the vector of a horocycle at a cusp as a pair of
numbers.  Its entries are those of the official vector.

## Main result

* `Published2.Links.Penner.cuspVector_eq`.
-/

namespace Published2.Links.Penner

open scoped MatrixGroups

/-- The official vector `Published2.Penner.cuspVector g h` has the entries of the pair
`Skein.RogerYang.Classical.cuspVec g h`, for every coordinate of the cusp and every length. -/
theorem cuspVector_eq (g : SL(2, ℝ)) (h : ℝ) : Published2.Penner.cuspVector g h =
    ![(Skein.RogerYang.Classical.cuspVec g h).1, (Skein.RogerYang.Classical.cuspVec g h).2] := by
  ext i
  fin_cases i <;>
    simp [Published2.Penner.cuspVector, Skein.RogerYang.Classical.cuspVec, Teichmuller.mobVec,
      Matrix.mulVec, dotProduct]

end Published2.Links.Penner
