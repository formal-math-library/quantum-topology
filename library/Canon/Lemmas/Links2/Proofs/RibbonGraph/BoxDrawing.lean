/-
The drawing of a closed diagram in the box of space.
-/
import Canon.Bridge.Proofs.CGP.Picture.Shown
import Canon.Published2.ColouredRibbonGraph.Presented

/-!
# The drawing of a closed diagram in the box

The proofs draw a closed ribbon diagram of the cube in the box of space between the heights `-1` and
`1`.  `Published2.ColouredRibbonGraph.presentedIn` is the ribbon graph that a closed diagram
presents in a coordinate cube of an oriented 3-manifold.  The map of the cube onto the box is a
coordinate cube of space, and the drawing shows the ribbon graph that the diagram presents there.

## Main results

* `Published2.Links.RibbonGraph.graph_boxDrawing`: the graph of the drawing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

open Published2.ColouredRibbonGraph (presentedIn)
open RibbonGraphB (Boundary Diagram)
open RibbonSkein.OtherBridge (boxDrawing boxSpace isPositiveEmbedding_id_euclidean)

/-- The map of the cube onto the box of space between the heights `-1` and `1` is an oriented
coordinate cube of space. -/
theorem isOrientedCube_boxSpace : RibbonGraphB.IsOrientedCube (Manifold.Orientation.euclidean 3)
    (boxSpace isPositiveEmbedding_id_euclidean).chart :=
  ⟨contMDiffOn_univ.1 (boxSpace isPositiveEmbedding_id_euclidean).contMDiffOn,
    fun p => (boxSpace isPositiveEmbedding_id_euclidean).preservesAt p trivial,
    (boxSpace isPositiveEmbedding_id_euclidean).injOn.mono (Set.subset_univ _)⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The drawing of a closed diagram in the box of space shows the ribbon graph that the diagram
presents in space, with the map of the cube onto the box as coordinate cube, for every closed
diagram. -/
theorem graph_boxDrawing (D : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    (boxDrawing D).graph = presentedIn isOrientedCube_boxSpace D :=
  RibbonGraphB.InManifold.ext_figure rfl

end Published2.Links.RibbonGraph
