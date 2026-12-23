import Canon.Lemmas.HigherFusion.Ribbon.Regions.CellTotalSpace
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composite

/-!
# Composites of framed maps of cells are bundles over the 2-simplex

## Main results

* `HigherFusion.Cell.existsUnique_isTriangle_iff`: the framed maps of the stratified spaces of cells
  that are the retractions of a bundle over the 2-simplex near a vertex.
-/

open HigherBord

noncomputable section

namespace HigherFusion.Cell

open ParameterSpace (simplex)

open Region

/-- The stratified space of a standard cell, as a constant family over a simplex. -/
abbrev constantRegion (len : Fin 3 → ℕ) (l : ℕ) : Region (simplex l) :=
  (Cell.standard len).region.pull (ExtSimplex.map (OrderHom.const _ 0))

/-- **Framed maps from a cell to a standard cell, from this to another one and from the cell to the
latter bound a bundle over the 2-simplex if and only if the third is the composite of the others.**
The total space of the bundle is unique. -/
theorem existsUnique_isTriangle_iff (J : Cell) {len len' : Fin 3 → ℕ}
    (f : Map J.region (constantRegion len J.dim))
    (g : Map (constantRegion len J.dim) (constantRegion len' J.dim))
    (h : Map J.region (constantRegion len' J.dim)) :
    (∃! τ, IsTriangle f g h τ) ↔ h = f.comp g :=
  let K := (Cell.standard len).restrictParam (OrderHom.const (Fin (J.dim + 1)) 0)
  let K' := (Cell.standard len').restrictParam (OrderHom.const (Fin (J.dim + 1)) 0)
  @Region.existsUnique_isTriangle_iff_eq_comp (simplex J.dim) J.region K.region K'.region
    K.locallyCompactSpace_region K'.locallyCompactSpace_region f g h J.exists_isCompact_region rfl
      K.exists_isCompact_region rfl

end HigherFusion.Cell

end
