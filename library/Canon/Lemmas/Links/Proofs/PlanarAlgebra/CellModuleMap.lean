import Canon.PlanarAlgebra.AnnularTL.CellModule.Proofs
import Canon.Published.PlanarAlgebra.CellModuleMap

/-!
# Maps from the cell modules: the two definitions

`Published.PlanarAlgebra.cellModuleMap` is the map from a cell module to a linear representation of
the annular Temperley–Lieb category, for any choice of circles as objects.
`AnnularTL.CellModule.eval` is defined for the Hilbert representations of the category whose circles
have an even number of points. Such a representation has an underlying linear one, and for this one
the two maps are equal.

## Main results

* `Published.Links.CellModuleMap.eval_eq`: the two maps agree on Hilbert representations.
-/

universe u

namespace Published.Links.CellModuleMap

open AnnularTL

variable {δ : ℝ} (V : UnshadedRep.{u} δ)

/-- The linear representation that underlies a Hilbert representation: the same spaces and the same
operators. -/
def linearRep : PlanarAlgebra.AnnularRep.{u} unshadedSize (δ : ℂ) where
  space := V.space
  map D := (V.mapDiagram D).toLinearMap
  map_id m := LinearMap.ext (V.mapDiagram_id m)
  map_comp E D := LinearMap.ext (V.mapDiagram_comp E D)

variable {k : ℕ} {z : ℂˣ} (ξ : V.space k)

/-- The two definitions ask the same of the vector: the rotation by one point multiplies it by `z`,
unless there is no marked point. -/
theorem rotation_iff :
    (0 < unshadedSize k →
      (linearRep V).map (x := k) (y := k) (Diagram.rotation (unshadedSize k) 1) ξ = (z : ℂ) • ξ) ↔
    (0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) :=
  imp_congr_left (Nat.mul_pos_iff_of_pos_left two_pos)

/-- **The maps from a cell module agree**: for a Hilbert representation of the category with an even
number of points on every circle, `AnnularTL.CellModule.eval` is the map
`Published.PlanarAlgebra.cellModuleMap` of the underlying linear representation. -/
theorem eval_eq (hξ : 0 < k → V.mapDiagram (Diagram.rotation (2 * k) 1) ξ = (z : ℂ) • ξ) (m : ℕ) :
    CellModule.eval V ξ hξ m =
      PlanarAlgebra.cellModuleMap (linearRep V) (x := k) z ξ ((rotation_iff V ξ).2 hξ) m :=
  rfl

end Published.Links.CellModuleMap
