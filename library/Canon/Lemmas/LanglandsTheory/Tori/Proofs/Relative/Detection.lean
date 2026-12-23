import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# Pullbacks that jointly detect isomorphisms on products

Maps of prestacks through whose sources all dg points lift give pullbacks of sheaves that jointly
detect isomorphisms, values at a point being those of the pullback at a lift.  Lifting passes to
products with a further factor, so the pullbacks to the slices of `T`, times `W`, detect
isomorphisms of sheaves on `T × W`.

## Main results

* `LanglandsTheory.isIso_of_forall_sheafPullback`: jointly surjective maps detect.
* `LanglandsTheory.isIso_of_forall_sheafPullback_slice_prod`: the slices of a product.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback followed by the value at a dg point is the value at its image. -/
theorem underlyingPullback_comp_underlyingEvaluation {U Y : Prestack k} (r : U ⟶ Y)
    (x : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    underlyingPullback r ≫ underlyingEvaluation U x =
      underlyingEvaluation Y ((dgPointsMap r).app _ x) := by
  refine (cancel_mono ((underlying (modProj ((dgPoints.algebra U).app _ x))).ι ≫
    (Mod ((dgPoints.algebra U).app _ x)).ι)).1 ?_
  have h₁ : underlyingEvaluation U x ≫
      (underlying (modProj ((dgPoints.algebra U).app _ x))).ι =
        (QCoh U).ι ≫ evaluation U x := Subcomplex.lift_ι _ _
  have h₂ : underlyingPullback r ≫ (QCoh U).ι = (QCoh Y).ι ≫ pullback r := Subcomplex.lift_ι _ _
  have h₃ : underlyingEvaluation Y ((dgPointsMap r).app _ x) ≫
      (underlying (modProj ((dgPoints.algebra Y).app _ ((dgPointsMap r).app _ x)))).ι =
        (QCoh Y).ι ≫ evaluation Y ((dgPointsMap r).app _ x) := Subcomplex.lift_ι _ _
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, pullback_evaluation_ι r x]
  exact ((Category.assoc _ _ _).symm.trans (eq_whisker h₃.symm _)).trans (Category.assoc _ _ _)

/-- Pullbacks along maps through whose sources all dg points lift detect isomorphisms. -/
theorem isIso_of_forall_sheafPullback {Y : Prestack k} {ι : Type*} {U : ι → Prestack k}
    (r : ∀ j, U j ⟶ Y)
    (hr : ∀ y, ∃ j x, (dgPointsMap (r j)).app (op ⦋0⦌) x = y)
    {M N : qcohHo.obj (op Y)} (f : M ⟶ N) (h : ∀ j, IsIso ((sheafPullback (r j)).map f)) :
    IsIso f := by
  refine isIso_of_forall_evaluation Y f fun y => ?_
  obtain ⟨j, x, rfl⟩ := hr y
  have h₁ : IsIso ((sheafPullback (r j) ⋙
      (hoFunctor.map (underlyingEvaluation (U j) x)).toFunctor).map f) :=
    ((hoFunctor.map (underlyingEvaluation (U j) x)).toFunctor.mapIso
      (@asIso _ _ _ _ ((sheafPullback (r j)).map f) (h j))).isIso_hom
  have he : (hoFunctor.map (underlyingEvaluation Y ((dgPointsMap (r j)).app _ x))).toFunctor =
      sheafPullback (r j) ⋙ (hoFunctor.map (underlyingEvaluation (U j) x)).toFunctor :=
    (congrArg (fun φ => (hoFunctor.map φ).toFunctor)
      (underlyingPullback_comp_underlyingEvaluation (r j) x)).symm.trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  exact (congrArg (fun F : _ ⥤ _ => IsIso (F.map f)) he).mpr h₁

omit [CharZero k] in
/-- Dg points lift to a product with a further factor. -/
theorem exists_dgPoint_prodMap {T U : Prestack k} (r : U ⟶ T) (W : Prestack k)
    (y : (dgPoints (prod T W) : SSet.{u + 1}) _⦋0⦌) (t : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
    (ht : (dgPointsMap r).app _ t = (dgPointsMap (prod.fst T W)).app _ y) :
    ∃ x, (dgPointsMap (prod.map r (𝟙 W))).app (op ⦋0⦌) x = y := by
  have hU := (isPullback_dgPointsMap_prod (S := U) W).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  have hT := (isPullback_dgPointsMap_prod (S := T) W).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  let w := (dgPointsMap (prod.snd T W)).app _ y
  have hw : (dgPoints.algebra W).app _ w = (dgPoints.algebra U).app _ t :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) y) (dgPointsMap_algebra (prod.snd T W))).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) y) (dgPointsMap_algebra (prod.fst T W))).symm.trans
        ((congrArg ((dgPoints.algebra T).app _) ht).symm.trans
          (congrArg (fun φ => φ.app (op ⦋0⦌) t) (dgPointsMap_algebra r))))
  obtain ⟨x, hx₁, hx₂⟩ := Limits.Types.exists_of_isPullback hU w t hw
  refine ⟨x, Limits.Types.ext_of_isPullback hT ?_ ?_⟩
  · have h := congrArg (fun φ => φ.app (op ⦋0⦌) x)
      (congrArg (fun φ : prod U W ⟶ W => dgPointsMap φ) (prod.map_snd r (𝟙 W)))
    simp only [dgPointsMap_comp, NatTrans.comp_app_apply, dgPointsMap_id] at h
    exact h.trans hx₁
  · have h := congrArg (fun φ => φ.app (op ⦋0⦌) x)
      (congrArg (fun φ : prod U W ⟶ T => dgPointsMap φ) (prod.map_fst r (𝟙 W)))
    simp only [dgPointsMap_comp, NatTrans.comp_app_apply] at h
    exact h.trans ((congrArg ((dgPointsMap r).app _) hx₂).trans ht)

/-- Pullbacks to the slices of `T`, times `W`, detect isomorphisms on `T × W`. -/
theorem isIso_of_forall_sheafPullback_slice_prod {T W : Prestack k}
    {M N : qcohHo.obj (op (prod T W))} (f : M ⟶ N)
    (h : ∀ t : (dgPoints T : SSet.{u + 1}) _⦋0⦌,
      IsIso ((sheafPullback (prod.map (pointSlice.toBase T t.1.1) (𝟙 W))).map f)) :
    IsIso f :=
  isIso_of_forall_sheafPullback
    (U := fun t : (dgPoints T : SSet.{u + 1}) _⦋0⦌ => prod (pointSlice T t.1.1) W)
    (fun t => prod.map (pointSlice.toBase T t.1.1) (𝟙 W))
    (fun y =>
      let t := (dgPointsMap (prod.fst T W)).app (op ⦋0⦌) y
      ⟨t, exists_dgPoint_prodMap (pointSlice.toBase T t.1.1) W y (pointSlice.identityDGPoint T t)
        (pointSlice.dgPointsMap_identityDGPoint T t)⟩) f h

end LanglandsTheory
