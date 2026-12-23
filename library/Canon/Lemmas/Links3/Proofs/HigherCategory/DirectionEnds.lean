import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifySlice
import Canon.Published2.HigherCat.ArrowEnds

/-!
# The ends along a later direction are the source–target map

The proofs take the pair of ends of an (n+1)-uple simplicial space `W` along one of its later
directions, with values in a fibre product over the point.  The source–target map of `W` is a map
of n-uple simplicial spaces, with values in a product.  We show that the first is the second,
restricted to a line in the given direction.

## Main definitions

* `lineIso`: the line in a direction of a level of `W` is the line in the next direction of `W`.
* `baseIso`: the fibre product over the point is the product.

## Main results

* `lineIso_hom_comp_endsMap`: under these isomorphisms the source–target map, restricted to a line,
  is the pair of ends along that line.
-/

universe u

namespace Published3.Links.DirectionEnds

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open Canon Canon.MultiSimplicialSpace HigherCat Published2.ArrowEnds

variable {n : ℕ} (j : Fin n) (k : Fin n → SimplexCategory)
  (W : NUpleSimplicialSpace.{u} (n + 1))

/-- The line in direction `j` of the level `b` of `W` is the line in the next direction of `W` over
the index `(b, k)`. -/
def lineIso (b : SimplexCategory) :
    (W.curry.obj (op b)).slice j k ≅ laterLine j k W b :=
  Functor.isoWhiskerLeft (sliceFunctor j k).op ((sliceIso W).app (op b)).symm ≪≫
    sliceDirectionIso W b j k

/-- A face of `W` in the first direction, restricted to a line, is the map of lines of that face. -/
theorem lineIso_hom_comp_laterLineMap (θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    (lineIso j k W ⦋1⦌).hom ≫ laterLineMap j k W θ =
      Functor.whiskerLeft (sliceFunctor j k).op (W.curry.map θ.op) ≫ (lineIso j k W ⦋0⦌).hom := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (laterLineMap_app_consDirectionIso θ a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  exact NatTrans.congr_app ((sliceIso W).inv.naturality θ.op).symm _

/-- The product of the objects with themselves, restricted to a line, is the fibre product of the
lines over the point. -/
noncomputable def baseIso :
    ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).slice j k) ≅ endsBase j k W where
  hom := pullback.lift
    (Functor.whiskerLeft (sliceFunctor j k).op (fst _ _) ≫ (lineIso j k W ⦋0⦌).hom)
    (Functor.whiskerLeft (sliceFunctor j k).op (snd _ _) ≫ (lineIso j k W ⦋0⦌).hom)
    (SimplicialSpace.isTerminalPoint.hom_ext _ _)
  inv := lift (T := endsBase j k W) (X := (W.curry _⦋0⦌).slice j k) (Y := (W.curry _⦋0⦌).slice j k)
    (pullback.fst _ _ ≫ (lineIso j k W ⦋0⦌).inv) (pullback.snd _ _ ≫ (lineIso j k W ⦋0⦌).inv)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext (X := (W.curry _⦋0⦌).slice j k)
      (Y := (W.curry _⦋0⦌).slice j k) _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The ends along a later direction are the source–target map.** -/
theorem lineIso_hom_comp_endsMap :
    (lineIso j k W ⦋1⦌).hom ≫ endsMap j k W =
      Functor.whiskerLeft (sliceFunctor j k).op (endpoints W) ≫ (baseIso j k W).hom := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  rw [endpoints, h₀, h₁]
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (lineIso_hom_comp_laterLineMap j k W _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (Functor.whiskerLeft (sliceFunctor j k).op · ≫ _) (lift_fst _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (lineIso_hom_comp_laterLineMap j k W _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (Functor.whiskerLeft (sliceFunctor j k).op · ≫ _) (lift_snd _ _).symm

end Published3.Links.DirectionEnds
