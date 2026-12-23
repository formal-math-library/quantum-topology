/-
The edges of a polygon of the Conway knot at the crossings of its diagram.
-/
import Canon.Knot.ConwayKnot

/-!
# The edges at the crossings of the polygon of the Conway knot

The tables shared by the polygon of the mutation and the start polygon of the chain of dual
handles: for each crossing of the diagram of the Conway knot the edge of the lower and of the
upper passage, and the direction of the lower one.

## Main definitions

* `Knot.ConwayKnotMutant.lowerEdge`, `Knot.ConwayKnotMutant.upperEdge`: the edges at the crossings.
* `Knot.ConwayKnotMutant.lowerDirection`: the directions of the lower passages.
-/

open Diagram

noncomputable section

namespace Knot.ConwayKnotMutant

/-- The edges with the lower passages of the diagram of the Conway knot. -/
def lowerEdge : Fin conwayKnotDiagram.numCrossings → Fin (55 + 1) :=
  ![55, 3, 7, 11, 15, 21, 25, 33, 37, 41, 45]

/-- The edges with the upper passages of the diagram of the Conway knot. -/
def upperEdge : Fin conwayKnotDiagram.numCrossings → Fin (55 + 1) :=
  ![9, 27, 53, 1, 39, 35, 5, 43, 49, 31, 17]

/-- The directions of the lower passages of the diagram of the Conway knot. -/
def lowerDirection : Fin conwayKnotDiagram.numCrossings → ℤˣ :=
  ![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

end Knot.ConwayKnotMutant

end
