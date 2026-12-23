/-
The number of generators of the grid complex of a knot in one Alexander grading is odd.
-/
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Counting the generators of the grid complex of a knot in one Alexander grading

Let `G` be a grid diagram of a knot, of grid number `n`.  Its Alexander function is, up to a
constant, minus a sum of weights of the points of the grid state:
`A(x) = c - ∑ i, w(i, x i)`, where `w(i, j)` counts the columns `i' < i` whose `X` lies in a row
`≥ j` or whose `O` lies in a row `< j` (`Grid.Diagram.alexander_add_stateWeight`).  From one
vertical circle to the next the weight grows by `0`, `1` or `2`, and by `1` exactly at the
horizontal circles that do not meet the vertical segment of the link between the two.

Over the field with two elements the generating polynomial `∑ x, t ^ w(x)` of the weights of the
grid states is therefore a determinant, that of the matrix `t ^ w(i, j)`
(`Grid.Diagram.det_weightMatrix`).  Subtracting from every row `t` times the row above it shows
that it is `(1 + t) ^ (n - 1) * g` (`Grid.Diagram.det_weightMatrix_eq`), where `g(1)` is the
determinant of the matrix whose first row is constant `1` and whose other rows are the indicator
functions of the vertical segments of the columns `0, …, n - 2`
(`Grid.Diagram.eval_det_reducedMatrix`).  For a knot that matrix is invertible, because the
link passes through all the rows (`Grid.Diagram.det_segmentMatrix`).

Multiplying by the `n`-th power of `1 + t + ⋯ + t ^ T`, which counts the exponent vectors, gives
the result: for all `a` below some bound, the number of the generators `U^m x` of Alexander
grading `a` is odd (`Grid.Diagram.exists_forall_odd_card_generatorDegree`).
-/

namespace FurtherProofs.RationalSurgery.Grid

open _root_.Grid
open FurtherProofs.RationalSurgery
open Equiv Finset Polynomial

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The weight `w(i, j)` of the point in which the vertical circle `i` meets the horizontal
circle `j`: the number of the columns `i' < i` whose `X` lies in a row `≥ j`, plus the number of
the columns `i' < i` whose `O` lies in a row `< j`. -/
def weight (i j : Fin n) : ℕ :=
  ∑ i' : Fin n, ((if i' < i ∧ j ≤ G.X i' then 1 else 0) + (if i' < i ∧ G.O i' < j then 1 else 0))

/-- The weight of a grid state: the sum of the weights of its points. -/
def stateWeight (x : Perm (Fin n)) : ℕ := ∑ i, G.weight i (x i)

/-- `I(x, X) - I(x, O)` plus the weight of the grid state `x` does not depend on `x`: it is
`0 + 1 + ⋯ + (n - 1)`. -/
theorem pairCount_sub_pairCount_add_stateWeight (x : Perm (Fin n)) :
    (pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
      pairCount (statePointsB x) (markPoints G.O univ) + G.stateWeight x =
      ∑ i : Fin n, (i : ℤ) := by
  rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints]
  unfold stateWeight weight
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h : ∀ j : Fin n, ((if i ≤ j ∧ x i ≤ G.X j then (1 : ℤ) else 0) -
      (if i ≤ j ∧ x i ≤ G.O j then 1 else 0)) +
      ((if j < i ∧ x i ≤ G.X j then 1 else 0) + (if j < i ∧ G.O j < x i then 1 else 0)) =
      (if x i ≤ G.X j then 1 else 0) - (if x i ≤ G.O j then 1 else 0) +
        (if j < i then 1 else 0) := by
    intro j
    by_cases h1 : i ≤ j <;> by_cases h2 : x i ≤ G.X j <;> by_cases h3 : x i ≤ G.O j <;>
      simp [h1, h2, h3, not_lt.mpr, not_le.mp]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hX : ∑ j : Fin n, (if x i ≤ G.X j then (1 : ℤ) else 0) =
      ∑ r : Fin n, (if x i ≤ r then (1 : ℤ) else 0) :=
    Equiv.sum_comp G.X fun r => if x i ≤ r then (1 : ℤ) else 0
  have hO : ∑ j : Fin n, (if x i ≤ G.O j then (1 : ℤ) else 0) =
      ∑ r : Fin n, (if x i ≤ r then (1 : ℤ) else 0) :=
    Equiv.sum_comp G.O fun r => if x i ≤ r then (1 : ℤ) else 0
  rw [hX, hO, sub_self, zero_add, Finset.sum_boole]
  have hc : (univ.filter fun j : Fin n => j < i) = Finset.Iio i := by
    ext j
    simp
  rw [hc, Fin.card_Iio]

end Diagram

end FurtherProofs.RationalSurgery.Grid
