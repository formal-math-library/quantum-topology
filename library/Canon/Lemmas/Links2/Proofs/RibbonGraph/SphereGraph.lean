/-
The ribbon graph of the 3-sphere which a closed diagram presents.
-/
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Published2.ColouredRibbonGraph.Presented

/-!
# Ribbon graphs of the 3-sphere presented by diagrams

In the proofs a closed ribbon diagram of the cube presents the ribbon graph
`RibbonGraphB.sphereGraph` of the 3-sphere, by the inverse of the stereographic projection.
Officially a diagram presents a ribbon graph in every oriented coordinate cube of an oriented
3-manifold, `Published2.ColouredRibbonGraph.presentedIn`.

## Main results

* `Published2.Links.RibbonGraph.isOrientedCube_stereoInv`: the inverse of the stereographic
  projection is an oriented coordinate cube of the 3-sphere.
* `Published2.Links.RibbonGraph.sphereGraph_eq`: the two ribbon graphs of the 3-sphere are equal.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

namespace Published2.Links.RibbonGraph

/-- The inverse of the stereographic projection is an oriented coordinate cube of the 3-sphere. -/
theorem isOrientedCube_stereoInv :
    RibbonGraphB.IsOrientedCube (Manifold.sphereOrientation 3)
      fun p : ℝ × ℝ × ℝ => Knot.stereoInv !₂[p.1, p.2.1, p.2.2] := by
  refine ⟨RibbonGraphB.contMDiff_stereoInv_coords, RibbonGraphB.preserves_stereoInv_coords, ?_⟩
  rw [RibbonGraphB.stereoInv_coords_eq]
  exact RibbonGraphB.injective_stereoInv_ofCoords3.injOn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon graph of the 3-sphere which a closed diagram presents in the proofs is the one which
it officially presents in this coordinate cube. -/
theorem sphereGraph_eq (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
    RibbonGraphB.Boundary C) RibbonGraphB.Boundary.empty) :
    RibbonGraphB.sphereGraph D =
      ColouredRibbonGraph.presentedIn isOrientedCube_stereoInv D :=
  rfl

end Published2.Links.RibbonGraph
