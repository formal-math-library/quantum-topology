/-
Grids of double loops over the twofold looping.
-/
import Canon.HigherCat.Looping
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.GridMaps
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.InducedIsos

/-!
# Grids over the twofold looping

The grids of endomorphisms of the identity of an object are a functor of their two lengths, whose
value at one cell is the twofold looping of the multiple simplicial space at the object.

## Main definitions

* `HigherFusion.gridSpaces X x`: the grids with their maps, a bisimplicial object.

## Main results

* `HigherFusion.nonempty_gridSpaces_iso_iteratedLooping`: its value at one cell.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- The grids of endomorphisms of the identity of `x`, as a bisimplicial object. -/
def gridSpaces : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj p := gridSpace X x p.1.unop p.2.unop
  map f := gridMap X x f.1.unop f.2.unop
  map_id p := (congrArg₂ (· ≫ ·) ((endChainsPush_congr ((endChains X x).map_id p.1) _ rfl _).trans
    (endChainsPush_id _ _ _)) ((endChains _ _).map_id p.2)).trans (Category.comp_id _)
  map_comp f g := (gridMap_comp_gridMap f.1.unop g.1.unop f.2.unop g.2.unop).symm

/-- **The grids of one cell are the twofold looping** of `X` at `x`. -/
theorem nonempty_gridSpaces_iso_iteratedLooping :
    Nonempty ((gridSpaces X x).obj (op ⦋1⦌, op ⦋1⦌) ≅ iteratedLooping 2 (n := n + 1) X x) :=
  ⟨@asIso _ _ _ _ _ (isIso_gridColumn_id X x ⦋1⦌) ≪≫
    @asIso _ _ _ _ _ (isIso_endChainsOneToHom (X.idHom x))⟩

end HigherFusion

end
