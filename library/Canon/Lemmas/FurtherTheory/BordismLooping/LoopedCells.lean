import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Lemmas.FurtherTheory.BordismLooping.CellLift

/-!
# Cells with empty boundary as looped bordisms

The cells with empty boundary of the bordisms cut along `d + k` directions lift to the `k`-fold
looping at the empty bordism, and looped bordisms have such cells. So bordisms cut along one
direction, held at height `0` in `k` new directions, are looped bordisms.

## Main definitions

* `FurtherTheory.emptyCells n d k`: the `Γ`-object of these cells.
* `FurtherTheory.emptyLooping n d k`: their looping, in the looping of all bordisms.
* `FurtherTheory.cellLooping n d k`: the lift of the cells to the looping.
* `FurtherTheory.heightLooping k`: the map that holds bordisms cut along one direction at height `0`.

## Main results

* `FurtherTheory.toCell_cellLooping`: the cell under the lift of a cell.
-/

open CategoryTheory Opposite Simplicial
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace FurtherTheory

/-- The cells of the looping of a `Γ`-object. -/
def loopGammaCells {d : ℕ} (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + k))
    (e : (A.obj (0 : ℕ)).Obj) :
    loopGamma k A e ⟶ A ⋙ (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor k).op where
  app m := loopCells k (A.obj m) (gammaBase A e m)
  naturality _ _ f := by
    ext K : 2
    exact iteratedLoopingMap_app_comp_toCell k (A.map f) (objMap_map_gammaBase A e f) K.unop

section

variable (n d k : ℕ)

/-- The cells of multi-index `(1, …, 1, K)` with empty boundary of the tuples of `n`-dimensional
bordisms cut along `d + k` directions. -/
abbrev emptyCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} d :=
  emptyBoundary (n := d) k (PBordGamma n (d + k)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (loopIndexFunctor k).op

/-- The looping of the bordisms with empty boundary, in the looping of all bordisms. -/
abbrev emptyLooping :
    loopGamma k (emptyBoundary (n := d) k (PBordGamma n (d + k)))
        (emptyBoundaryObj k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)) ⟶
      loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) :=
  loopGammaMap k (emptyBoundaryIncl k (PBordGamma n (d + k))) rfl

/-- Looped bordisms have empty boundary. -/
instance : IsIso (emptyLooping n d k) := by
  have (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (q) :
      IsIso ((((emptyLooping n d k).app m).app K).app q) := (isIso_iff_bijective _).2
    (bijective_iteratedLoopingMap_app k _ (PBordGamma.isComponentwiseMono_emptyBoundaryIncl n m)
      (isFull_emptyBoundaryIncl (PBordGamma n (d + k)) m) _ K.unop q.unop)
  have (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
      IsIso (((emptyLooping n d k).app m).app K) := NatIso.isIso_of_isIso_app _
  have (m : SegalGamma) : IsIso ((emptyLooping n d k).app m) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Cells with empty boundary, as looped bordisms. -/
abbrev cellLooping :
    emptyCells n d k ⟶ loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) :=
  cellLift k _ (PBordGamma.emptyContraction n (d + k)) ≫ emptyLooping n d k

end

variable {n d k m : ℕ}

/-- The cell under a looped bordism with empty boundary. -/
theorem toCell_emptyLooping {K : Fin d → SimplexCategory} {L : SimplexCategoryᵒᵖ}
    (q : (((loopGamma k (emptyBoundary (n := d) k (PBordGamma n (d + k)))
      (emptyBoundaryObj k _ (PBordGamma.empty n (d + k) 0))).obj m).obj (op K)).obj L) :
    (iteratedLooping.toCell k _ _ K).app L ((((emptyLooping n d k).app m).app (op K)).app L q) =
      ((iteratedLooping.toCell k ((emptyBoundary (n := d) k (PBordGamma n (d + k))).obj m)
        (gammaBase _ (emptyBoundaryObj k _ (PBordGamma.empty n (d + k) 0)) m) K).app L q).1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (iteratedLoopingMap_app_comp_toCell k
    ((emptyBoundaryIncl k (PBordGamma n (d + k))).app m)
    (objMap_app_gammaBase_of_eq (emptyBoundaryIncl k (PBordGamma n (d + k))) rfl m) K) L) q

/-- The cell under the lift of a cell with empty boundary is that cell. -/
theorem toCell_cellLooping {K : Fin d → SimplexCategory} {L : SimplexCategoryᵒᵖ}
    (q : (((emptyCells n d k).obj m).obj (op K)).obj L) :
    (iteratedLooping.toCell k _ _ K).app L ((((cellLooping n d k).app m).app (op K)).app L q) =
      q.1 :=
  (toCell_emptyLooping _).trans (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (cellLift_comp_cells k (PBordGamma n (d + k))
      (PBordGamma.emptyContraction n (d + k)) m) (op K)) L) q))

/-- Bordisms cut along one direction, held at height `0` in `k` new directions, as looped
bordisms. -/
abbrev heightLooping (k : ℕ) :
    loopGamma 0 (PBordGamma (1 + k) (1 + 0)) (PBordGamma.empty (1 + k) (1 + 0) 0) ⟶
      loopGamma k (PBordGamma (1 + k) (1 + k)) (PBordGamma.empty (1 + k) (1 + k) 0) :=
  PBordGamma.heightGamma k ≫ cellLooping (1 + k) 1 k

end FurtherTheory
