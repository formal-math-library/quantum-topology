import Canon.Grid.Moves
import Canon.KnotFloer.Proofs.GenusOne.TopStates
import Canon.Published3.Grid.FigureEight
import Canon.Published3.Grid.TorusGrid

/-!
# Grid diagrams of the right trefoil and of the figure-eight knot

The diagrams with one top state in the proofs about genus one knots are the official diagram of the
figure-eight knot and the standard diagram of the torus knot `T(2, 3)`, whose rows are moved up by
one, the top row going to the bottom.
-/

namespace Published3.Links.GenusOneGrids

open KnotFloer.GenusOne

/-- **The right trefoil.** The diagram is the standard diagram of `T(2, 3)` with every decoration
one row higher, counted cyclically. -/
theorem rightTrefoilGrid_eq :
    rightTrefoilGrid.O = finCycle 1 * (Grid.torusGrid 2 3).O ∧
      rightTrefoilGrid.X = finCycle 1 * (Grid.torusGrid 2 3).X := by
  decide +kernel

/-- So it arises from the standard diagram by a cyclic permutation, a grid move. -/
theorem isCyclicPermutation_rightTrefoilGrid :
    (Grid.torusGrid 2 3).IsCyclicPermutation rightTrefoilGrid := by
  decide +kernel

/-- **The figure-eight knot.** The diagrams are equal. -/
theorem figureEightGrid_eq : figureEightGrid = Grid.figureEight := rfl

end Published3.Links.GenusOneGrids
