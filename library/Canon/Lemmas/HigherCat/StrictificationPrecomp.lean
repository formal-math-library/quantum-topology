import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.Strictification

/-!
# Strict models of restricted homotopy coherent maps

The strict model of a homotopy coherent map of `Γ`-objects is natural in the source: for a
natural transformation `ι : F' ⟶ F` and a homotopy coherent map `Z` from `F` to `A`, the
strict model of the restriction of `Z` along `ι` is `ι` followed by the strict model of `Z`.
Nothing is assumed of `Z`, which need not come from a natural transformation.

## Main results

* `HigherCat.symmMonoidalFun.strictify_precomp`: the strict model of the restriction.
* `HigherCat.symmMonoidalFun.closedCellsMap_strictify_precomp`: on closed cells, the strict
  model of the restriction is the map induced by `ι` followed by the strict model of `Z`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The identification of the diagram of a functor with its product with the walking cell of
multi-index `(0, …, 0)` is natural in the functor. -/
theorem symmMonoidalFun.pointCell_naturality {F' F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : F' ⟶ F) :
    symmMonoidalFun.pointCell F' ≫
        Functor.uncurry.map ι ▷ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) =
      Functor.uncurry.map ι ≫ symmMonoidalFun.pointCell F := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [symmMonoidalFun.pointCell]
  · simp only [symmMonoidalFun.pointCell, Category.assoc, whiskerRight_snd, lift_snd]
    rfl

/-- The strict model of the restriction of a homotopy coherent map `Z` of `Γ`-objects along a
natural transformation `ι` of the sources is `ι` followed by the strict model of `Z`. -/
theorem symmMonoidalFun.strictify_precomp {F' F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : F' ⟶ F) (Z : (symmMonoidalFun F A).Obj) :
    symmMonoidalFun.strictify (objMap (symmMonoidalFun.precomp ι A) Z) =
      ι ≫ symmMonoidalFun.strictify Z := by
  have h : symmMonoidalFun.pointCell F' ≫
      cobar.transpose (objMap (symmMonoidalFun.precomp ι A) Z) ≫
        Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit =
      Functor.uncurry.map ι ≫ symmMonoidalFun.pointCell F ≫ cobar.transpose Z ≫
        Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit := by
    have e : cobar.transpose (objMap (symmMonoidalFun.precomp ι A) Z) =
        Functor.uncurry.map ι ▷ (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) ≫
          cobar.transpose Z :=
      cobar.transpose_precomp _ Z
    rw [e, ← Category.assoc, ← Category.assoc, symmMonoidalFun.pointCell_naturality]
    simp only [Category.assoc]
  exact (congrArg curryHom h).trans (curryHom_comp ι _)

/-- On closed cells, the strict model of the restriction of `Z` along `ι` is the map induced
by `ι` followed by the map induced by the strict model of `Z`. -/
theorem symmMonoidalFun.closedCellsMap_strictify_precomp (k : ℕ)
    {F' F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (ι : F' ⟶ F)
    (Z : (symmMonoidalFun F A).Obj) :
    closedCellsMap k (symmMonoidalFun.strictify (objMap (symmMonoidalFun.precomp ι A) Z)) =
      closedCellsMap k ι ≫ closedCellsMap k (symmMonoidalFun.strictify Z) := by
  rw [symmMonoidalFun.strictify_precomp, closedCellsMap_comp]

end HigherCat
