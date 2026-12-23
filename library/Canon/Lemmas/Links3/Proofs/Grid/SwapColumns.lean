import Canon.Lemmas.Links3.Proofs.Grid.Commutation
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Commute
import Canon.Published3.Grid.ElementaryMoves

/-!
# Exchanging two columns of a grid diagram

`Canon.GridDiagram.swapColumns`, with which the proofs about grid diagrams carry out commutations,
exchanges two columns as the official operation `Published3.Grid.swapColumns` does.
-/

namespace Published3.Links

/-- **Exchange of columns.** Under the identification of the two kinds of grid diagrams, the diagram
with the columns `i` and `j` exchanged is the official one. -/
theorem gridDiagram_swapColumns {n : ℕ} (G : Canon.GridDiagram n) (i j : Fin n) :
    gridDiagram (G.swapColumns i j) = Grid.swapColumns (gridDiagram G) i j :=
  rfl

end Published3.Links
