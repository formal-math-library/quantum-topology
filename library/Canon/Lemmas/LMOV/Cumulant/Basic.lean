/-
Joint cumulants of a function of finite sets.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Partition.Finpartition

/-!
# Joint cumulants

For a function `V` of finite sets, the moments, the cumulant of a set `S` is the sum over the
partitions of `S` into `b` blocks of `(-1) ^ (b - 1) (b - 1)!` times the product of the moments
of the blocks: the coefficient of the squarefree monomial of `S` in the logarithm of the series
of the moments.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace LMOV.Cumulant

variable {ι K : Type*} [DecidableEq ι] [CommRing K]

/-- The cumulant of the set `S` for the moments `V`. -/
def cumulant (V : Finset ι → K) (S : Finset ι) : K :=
  ∑ P : Finpartition S,
    (-1) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : K) * ∏ B ∈ P.parts, V B

end LMOV.Cumulant
