import Canon.Lemmas.Grid.TileSurface.AvoidingComplex
import Canon.Published3.Grid.MarkedSquares

/-!
# Rectangles that avoid the decorations of a grid

The condition that a rectangle contains no cell of a set, and the cells of the decorations, agree
with the official notions. Every set of cells of a toroidal grid is finite.

## Main results

* `avoids_iff`: rectangles that avoid a set of cells.
* `coe_markedSquares`: the cells of the decorations.
-/

namespace Published3.Links.MarkedSquares

variable {n : ℕ}

/-- A rectangle **avoids** a set of cells in the one sense if and only if it does so in the other.
-/
theorem avoids_iff (r : Grid.RectB n) (Q : Set (Fin n × Fin n)) [Fintype Q] :
    r.Avoids Q ↔ Published3.Grid.Avoids r Q.toFinset := by
  simp only [Grid.RectB.Avoids, Published3.Grid.Avoids, Set.mem_toFinset]

/-- The cells of the decorations are the **marked squares**. -/
theorem coe_markedSquares (G : Grid.Diagram n) :
    (Published3.Grid.markedSquares G : Set (Fin n × Fin n)) = G.markCells := by
  ext s
  simp [Published3.Grid.markedSquares, Grid.Diagram.markCells, eq_comm, or_comm]

end Published3.Links.MarkedSquares
