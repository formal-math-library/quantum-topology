/-
The cell under a loop at the unit, regarded as a closed cell.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete

/-!
# Cells under loops at the unit

A point of the `k`-fold looping of `A⟨1⟩` at the image of an object of the unit part has an
underlying cell of multi-index `(1, …, 1, K)`, and so has its closed cell. This file proves that
the two cells are equal: regarding loops as closed cells only adds the cells of the unit part on
the faces.

## Main results

* `HigherCat.closedCells.ofLoop_app_toCell`: the cell under the closed cell of a loop is the
  cell under the loop.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- A map that respects base objects commutes with taking the cell under a point of an
iterated looping. -/
theorem iteratedLoopingMap_comp_toCell :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj}
      {y : Y.Obj} (h : objMap f x = y) (K : Fin n → SimplexCategory),
      (iteratedLoopingMap k f h).app (op K) ≫ iteratedLooping.toCell k Y y K =
        iteratedLooping.toCell k X x K ≫ f.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, Y, f, x, y, h, K => by
      have hfst : (homSpaceMapOfEq f h h).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ ≫ f.app (op (loopIndex (k + 1) K)) := by
        dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
        exact hoPullback.map_fst _ _ _ _ _
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _)
        (iteratedLoopingMap_comp_toCell k (homSpaceMapOfEq f h h)
          (objMap_homSpaceMapOfEq_idHom f h) K))).trans ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (iteratedLooping.toCell k (X.homSpace x x) (X.idHom x) K ≫ ·) hfst).trans
          (Category.assoc _ _ _).symm)

/-- The cell under the closed cell of a point of the looping at an object of the source is the
cell under that point. -/
theorem loopToRel_app_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (e : U.Obj)
      (K : Fin n → SimplexCategory),
      (loopToRel k u e).app (op K) ≫ relLooping.toCell k u K =
        iteratedLooping.toCell k X (objMap u e) K
  | 0, _, _, _, _, _, _ => Category.id_comp _
  | k + 1, _, U, X, u, e, K => by
      have hfst : (homSpaceToRelHom u e e).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          hoPullback.fst _ _ := by
        dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
        exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)
      have hm := iteratedLoopingMap_comp_toCell k (homSpaceToRelHom u e e)
        (objMap_homSpaceToRelHom_idHom u e) K
      have ih := loopToRel_app_toCell k (relUnit u) (U.idArrow e) K
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ hoPullback.fst _ _) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ih).trans hm))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfst)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-- The cell under the closed cell of a loop at the unit is the cell under the loop. -/
theorem closedCells.ofLoop_app_toCell (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (K : Fin n → SimplexCategory) :
    (closedCells.ofLoop k A e).app (op K) ≫ closedCells.toCell k A K =
      iteratedLooping.toCell k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) K :=
  loopToRel_app_toCell k _ e K

end HigherCat
