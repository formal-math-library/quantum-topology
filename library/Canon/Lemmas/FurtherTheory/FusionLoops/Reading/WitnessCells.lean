import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.CellCalculus
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.HomSquare
import Canon.TensorCat.TC.Presentation
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The 1-cells of composition witnesses and of identities

* `cellOfArrow`: the 1-cell of an arrow between two objects.
* `cellOfArrow_idHom`: the 1-cell of an identity arrow is degenerate.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open _root_.HigherCat HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

open _root_.TensorCat.TCPresentation (homSpaceArrow)

open scoped Bicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- The index of 1-simplices of a given size of 1-cells is that size followed by zeros. -/
def simplexIndexIso (n : ℕ) (a : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, ⦋0⦌) ≅
      (consFunctor (n + 1)).obj (a, zeroIndex (n + 1)) :=
  Pi.isoMk fun i => eqToIso (by
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl)

/-- The 1-cell of an arrow between two objects. -/
noncomputable def cellOfArrow {x y : X.Obj} (g : (X.homSpace x y).Obj) :
    levelPoint (X.cells 1) 1 :=
  (X.map (simplexIndexIso n ⦋1⦌).hom.op).app (op ⦋0⦌) (objMap (homSpaceArrow X x y) g)

end BraidedDualizability

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

noncomputable section

universe v

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open _root_.TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.Reading

variable {n : ℕ}

/-- Operators of the first direction commute with the identification of indices. -/
theorem simplexIndexIso_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom θ (𝟙 (⦋0⦌ : SimplexCategory))) ≫
        (simplexIndexIso n b).hom =
      (simplexIndexIso n a).hom ≫
        (consFunctor (n + 1)).map (Prod.mkHom θ (𝟙 (zeroIndex (n + 1)))) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (Category.comp_id θ).trans (Category.id_comp θ).symm
  · exact ((SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm)

variable {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- A point of a level of the first direction as a point of that level of the 1-cells. -/
def simplexOfPoint {k : ℕ} (p : (X.curry _⦋k⦌).Obj) : levelPoint (X.cells 1) k :=
  (X.map (simplexIndexIso n ⦋k⦌).hom.op).app (op ⦋0⦌) p

/-- Taking points as simplices of 1-cells commutes with operators of the first direction. -/
theorem levelMap_simplexOfPoint {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (p : (X.curry _⦋k⦌).Obj) :
    levelMap θ (simplexOfPoint p) = simplexOfPoint (objMap (X.curry.map θ.op) p) := by
  refine (map_app_map_app X _ _ p).trans (Eq.trans ?_ (map_app_map_app X _ _ p).symm)
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) p) (simplexIndexIso_natural θ)

/-- The 1-cell of an identity arrow is degenerate. -/
theorem cellOfArrow_idHom (x : X.Obj) :
    ∃ w : levelPoint (X.cells 1) 0,
      cellOfArrow (X.idHom x) = levelMap (SimplexCategory.σ (0 : Fin 1)) w := by
  refine ⟨simplexOfPoint
    (((X.objPoint x).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))),
    Eq.trans (congrArg simplexOfPoint ?_) (levelMap_simplexOfPoint _ _).symm⟩
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))).trans ?_
  exact ((congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans
    (SSet.yonedaEquiv_comp _ _)).trans rfl

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops
