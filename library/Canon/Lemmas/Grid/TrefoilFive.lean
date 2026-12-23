/-
A grid diagram of a trefoil knot of grid number five, with the values of the Maslov and Alexander
functions on its grid states.
-/
import Canon.Grid.Grading
import Mathlib.Data.Fin.VecNotation

/-!
# A `5 × 5` grid diagram of a trefoil

`Grid.Diagram.trefoilFive` is the grid diagram of grid number five with its `O`s on the diagonal
and the `X` of column `i` in row `i + 2` (modulo `5`).  Its link is a trefoil knot.

The Maslov and Alexander functions on its `120` grid states are tabulated
(`Grid.Diagram.trefoilFiveMaslov`, `Grid.Diagram.trefoilFiveAlexander`), and the tables are checked
against the definitions by evaluation (`Grid.Diagram.trefoilFive_maslov`,
`Grid.Diagram.trefoilFive_alexander`).  The Maslov function takes its largest value `2` on the
state `i ↦ i + 2` only, where the Alexander function takes its largest value `1`.
-/

namespace Grid

namespace Diagram

/-- The grid diagram of grid number five with the `O` of column `i` in row `i` and its `X` in row
`i + 2` modulo `5`.  It is a diagram of a trefoil knot. -/
def trefoilFive : Diagram 5 :=
  ⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩

set_option maxRecDepth 100000 in
/-- The link of `Grid.Diagram.trefoilFive` has one component. -/
theorem trefoilFive_card_component : Fintype.card trefoilFive.Component = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- All columns of `Grid.Diagram.trefoilFive` lie on its component. -/
theorem trefoilFive_columns (c : trefoilFive.Component) :
    trefoilFive.columns c = Finset.univ := by
  revert c
  decide +kernel

/-- The table of the Maslov function of `Grid.Diagram.trefoilFive`: the entry at
`(x 0, x 1, x 2, x 3)` is `M(x)`; the entries at quadruples with a repetition are `0`. -/
def trefoilFiveMaslov (x : Equiv.Perm (Fin 5)) : ℤ :=
  (
    ![![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -4, -3], ![0, 0, -3, 0, -2], ![0, 0,
    -2, -3, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, -3, -2], ![0, 0, 0, 0, 0], ![0, -2, 0, 0, -1],
    ![0, -1, 0, -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -2, 0, -1], ![0, -3, 0, 0, -2], ![0, 0, 0,
    0, 0], ![0, 0, -1, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -1, -2, 0], ![0, -2, 0, -3, 0], ![0,
    -1, -2, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -3,
    -2], ![0, 0, -2, 0, -1], ![0, 0, -1, -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, -2, -1], ![0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, -1, 0]], ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0],
    ![-2, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0]], ![![0, 0, 0, -1, 0], ![0, 0, 0, 0,
    0], ![-1, 0, 0, -2, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0,
    0, 0, -2, -1], ![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, -1, 0]], ![![0, 0, 0, -3,
    -2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-2, 0, 0, 0, -1], ![-1, 0, 0, -2, 0]], ![![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0,
    0, 0, 0, 1], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![2, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0,
    0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, -2, 0, 0, -1], ![0, 0, 0, 0, 0], ![0,
    1, 0, 0, 0]], ![![0, 0, -2, 0, -1], ![0, 0, 0, 0, 0], ![-3, 0, 0, 0, -2], ![0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0]], ![![0, -1, 0, 0, 0], ![-2, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0,
    0, 0], ![1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 2, 1, 0, 0], ![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0,
    0, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0], ![0, -1, 0, -2,
    0], ![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, -1, -2, 0], ![0, 0, 0, 0, 0], ![-2, 0,
    0, -3, 0], ![-1, 0, -2, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, -1, 0], ![-1, 0, 0, -2, 0],
    ![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 1, 0, 0, 0], ![0, 0, -1, 0,
    0], ![-1, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0,
    0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]
    : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (x 0) (x 1) (x 2) (x 3)

/-- The table of the Alexander function of `Grid.Diagram.trefoilFive`, which takes integer values:
the entry at `(x 0, x 1, x 2, x 3)` is `A(x)`; the entries at quadruples with a repetition are
`0`. -/
def trefoilFiveAlexander (x : Equiv.Perm (Fin 5)) : ℤ :=
  (
    ![![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -5, -4], ![0, 0, -4, 0, -3], ![0, 0,
    -3, -3, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, -4, -3], ![0, 0, 0, 0, 0], ![0, -3, 0, 0, -2],
    ![0, -2, 0, -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -3, 0, -2], ![0, -3, 0, 0, -2], ![0, 0, 0,
    0, 0], ![0, -1, -1, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, -3, -3, 0], ![0, -3, 0, -3, 0],
    ![0, -2, -2, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0,
    -4, -3], ![0, 0, -3, 0, -2], ![0, 0, -2, -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0, 0, -3, -2], ![0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0], ![-2, 0, 0, 0, -2], ![-1, 0, 0, -2, 0]], ![![0, 0, -2, 0, -1], ![0,
    0, 0, 0, 0], ![-2, 0, 0, 0, -2], ![0, 0, 0, 0, 0], ![0, 0, -1, 0, 0]], ![![0, 0, -2, -2,
    0], ![0, 0, 0, 0, 0], ![-2, 0, 0, -3, 0], ![-1, 0, -2, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0,
    0, 0, 0, 0], ![0, 0, 0, -3, -2], ![0, 0, 0, 0, 0], ![0, -2, 0, 0, -1], ![0, -1, 0, -1, 0]],
    ![![0, 0, 0, -3, -2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-2, 0, 0, 0, -2], ![-1, 0, 0,
    -2, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0]], ![![0, -1, 0, 0, 0], ![-1, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0]], ![![0, -1, 0, -1, 0], ![-1, 0, 0, -2, 0], ![0, 0, 0, 0, 0], ![0, -1, 0,
    0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0], ![0, 0, -3, 0, -2], ![0, -3, 0, 0, -2],
    ![0, 0, 0, 0, 0], ![0, -1, -1, 0, 0]], ![![0, 0, -3, 0, -2], ![0, 0, 0, 0, 0], ![-3, 0, 0,
    0, -3], ![0, 0, 0, 0, 0], ![-1, 0, -2, 0, 0]], ![![0, -2, 0, 0, -1], ![-2, 0, 0, 0, -2],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]], ![![0, -1, -1, 0, 0], ![-1, 0,
    -2, 0, 0], ![-1, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]], ![![![0, 0, 0, 0, 0],
    ![0, 0, -3, -3, 0], ![0, -3, 0, -3, 0], ![0, -2, -2, 0, 0], ![0, 0, 0, 0, 0]], ![![0, 0,
    -3, -3, 0], ![0, 0, 0, 0, 0], ![-3, 0, 0, -4, 0], ![-2, 0, -3, 0, 0], ![0, 0, 0, 0, 0]],
    ![![0, -2, 0, -2, 0], ![-2, 0, 0, -3, 0], ![0, 0, 0, 0, 0], ![-1, -2, 0, 0, 0], ![0, 0, 0,
    0, 0]], ![![0, -1, -1, 0, 0], ![-1, 0, -2, 0, 0], ![-1, -2, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0]]]]
    : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (x 0) (x 1) (x 2) (x 3)

set_option maxRecDepth 100000 in
/-- The Maslov function of `Grid.Diagram.trefoilFive` is given by its table. -/
theorem trefoilFive_maslov (x : Equiv.Perm (Fin 5)) :
    trefoilFive.maslov x = trefoilFiveMaslov x := by
  revert x
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Alexander function of `Grid.Diagram.trefoilFive` is given by its table. -/
theorem trefoilFive_alexander (x : Equiv.Perm (Fin 5)) (c : trefoilFive.Component) :
    trefoilFive.alexander x c = trefoilFiveAlexander x := by
  revert x c
  decide +kernel

end Diagram

end Grid
