/-
The signs of the edges of a cube on a linearly ordered index set.
-/
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-!
# The signs of the edges of a cube

On a linearly ordered index set, give the edge of the cube from `L` to `La` the sign `-1` to the
number of elements of `L` below `a`.  Around every square face the product of the signs along
one side is minus the product along the other.

## Main definitions

* `KhovanovB.cubeSign L a`: the sign of the edge from `L` to `La`.
-/

namespace KhovanovB

universe u

variable {I : Type u} [LinearOrder I]

/-- The sign of the edge of the cube from `L` to `La`: `-1` to the number of elements of `L`
below `a`. -/
def cubeSign (L : Finset I) (a : I) : ℤ := (-1) ^ (L.filter (· < a)).card

/-- The square of the sign of an edge of the cube is `1`. -/
theorem cubeSign_mul_self (L : Finset I) (a : I) : cubeSign L a * cubeSign L a = 1 := by
  rw [cubeSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Adding to `L` a new element `a` below `b` reverses the sign `cubeSign L b`. -/
theorem cubeSign_insert_of_lt {L : Finset I} {a b : I} (hab : a < b) (ha : a ∉ L) :
    cubeSign (insert a L) b = -cubeSign L b := by
  rw [cubeSign, cubeSign, Finset.filter_insert, if_pos hab,
    Finset.card_insert_of_notMem (fun h => ha (Finset.mem_of_mem_filter a h)), pow_succ]
  ring

/-- Adding to `L` an element `a` that is not below `b` leaves the sign `cubeSign L b` unchanged. -/
theorem cubeSign_insert_of_not_lt {L : Finset I} {a b : I} (hab : ¬ a < b) :
    cubeSign (insert a L) b = cubeSign L b := by
  rw [cubeSign, cubeSign, Finset.filter_insert, if_neg hab]

/-- Around a square face of the cube, the product of the signs on one side is minus the product
on the other. -/
theorem cubeSign_mul_insert (L : Finset I) {a b : I} (hab : a ≠ b) (ha : a ∉ L) (hb : b ∉ L) :
    cubeSign L a * cubeSign (insert a L) b = -(cubeSign L b * cubeSign (insert b L) a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [cubeSign_insert_of_lt h ha, cubeSign_insert_of_not_lt (not_lt_of_gt h)]
    ring
  · rw [cubeSign_insert_of_not_lt (not_lt_of_gt h), cubeSign_insert_of_lt h hb]
    ring

end KhovanovB
