/-
Definitions and first lemmas: the rank over Laurent series of a graded differential.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LaurentSeries

/-!
# The rank over Laurent series of a graded differential: definitions and first lemmas

## Main definitions

* `FloerTheory.InfinityTriangle.foldedMatrix`: that of the folded differential.
-/

open Matrix Module
open scoped PowerSeries LaurentSeries

noncomputable section

namespace FloerTheory.InfinityTriangle

variable {K : Type*} [Field K] {G G' : Type*}

/-- The matrix of the folded differential. -/
def foldedMatrix (c : G → G' → ℤ → K) : Matrix G' G K :=
  Matrix.of fun y x => ∑ᶠ n, c x y n

end FloerTheory.InfinityTriangle
