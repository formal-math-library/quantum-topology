import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback
import Canon.Lemmas.FurtherTheory.ExternalProduct.ModuleEquivalence

/-!
# Pullback of sheaves and the external product

The pullback of sheaves along a map of prestacks, on the infinity-categories of sheaves.  Pullback
along the constant paths `Z ⟶ Y^[0,1] ×_Y Z` of a map `g : Z ⟶ Y` is an equivalence, and so is the
map of bar constructions `FurtherTheory.constantPathsPullback` that it gives.

## Main definitions and results

* `FurtherTheory.sheafPullback`
* `FurtherTheory.sheafPullback_toPathReplacement`
* `FurtherTheory.isEquivalence_constantPathsPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory

/-- The identity functor, on the action of a monoidal infinity-category on itself. -/
theorem selfTensoredMap_id {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1} (h : IsMonoidalFunctor q q (𝟙 E)) :
    selfTensoredMap h = 𝟙 _ := by
  rw [← cancel_mono (selfTensored q).ι, selfTensoredMap, Subcomplex.lift_ι,
    CategoryTheory.Functor.map_id]
  rfl

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- The sheaves on a prestack form a monoidal infinity-category. -/
theorem isDeltaMonoidal_qc (X : Prestack k) : IsDeltaMonoidal 1 (associativeMonoidal (qcProj X)) :=
  (isMonoidalFunctor_associativeFunctor_qcPullback (𝟙 X)).1

/-- The sheaves on a prestack form an infinity-category. -/
theorem quasicategory_qc (X : Prestack k) :
    Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1}) := by
  have := (isDeltaMonoidal_qc X).isCoCartesianFibration.1
  exact InfinityCat.quasicategory_fibre _ _

/-- **Pullback of sheaves** along a map of prestacks. -/
def sheafPullback (f : X ⟶ Y) :
    (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1}) :=
  fibreMap (associativeFunctor (qcPullback f) (qcPullback_proj f))
    (isMonoidalFunctor_associativeFunctor_qcPullback f).2.2.1 _

/-- The pullback of sheaves, read in the monoidal infinity-categories. -/
theorem sheafPullback_ι (f : X ⟶ Y) : sheafPullback f ≫ (deltaUnderlying 1 _).ι =
    (deltaUnderlying 1 _).ι ≫ associativeFunctor (qcPullback f) (qcPullback_proj f) := by
  rw [sheafPullback, fibreMap, Subcomplex.lift_ι]

/-- Pullbacks of sheaves compose. -/
theorem sheafPullback_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    sheafPullback (a ≫ b) = sheafPullback b ≫ sheafPullback a := by
  rw [← cancel_mono (deltaUnderlying 1 _).ι, Category.assoc, sheafPullback_ι, sheafPullback_ι,
    reassoc_of% (sheafPullback_ι b), associativeFunctor_qcPullback_comp rfl]

/-- Pullback along the identity is the identity. -/
theorem sheafPullback_id (X : Prestack k) : sheafPullback (𝟙 X) = 𝟙 _ := by
  have e : qcPullback (𝟙 X) = 𝟙 _ := by
    rw [← cancel_mono (QCTensor X).ι, qcPullback_ι, simplicialPointsMap_id, Category.id_comp,
      MonoidalClosed.pre_id, NatTrans.id_app, id_whiskerRight, Category.comp_id]
  have e' : associativeFunctor (qcPullback (𝟙 X)) (qcPullback_proj _) = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [associativeFunctor, pullback.lift_fst, e, Category.comp_id, Category.id_comp]
    · rw [associativeFunctor, pullback.lift_snd, Category.id_comp]
  rw [← cancel_mono (deltaUnderlying 1 _).ι, sheafPullback_ι, e', Category.comp_id,
    Category.id_comp]

/-- Pullback along constant paths is a monoidal equivalence. -/
theorem isEquivalence_associativeFunctor_incl (g : Z ⟶ Y) : InfinityCat.IsEquivalence
    (associativeFunctor (qcPullback (pathReplacement.incl g)) (qcPullback_proj _)) := by
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : Quasicategory NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_qcMonoidalPullback_incl g

/-- **Pullback along constant paths** is an equivalence of the infinity-categories of sheaves. -/
theorem isEquivalence_sheafPullback_incl (g : Z ⟶ Y) :
    InfinityCat.IsEquivalence (sheafPullback (pathReplacement.incl g)) := by
  have h := isMonoidalFunctor_associativeFunctor_qcPullback (pathReplacement.incl g)
  have := quasicategory_nDelta_one.{u + 1}
  have := h.1.isCoCartesianFibration.1
  have := h.2.1.isCoCartesianFibration.1
  exact ((isEquivalence_associativeFunctor_incl g).isEquivalenceOver h.1.isCoCartesianFibration
    h.2.1.isCoCartesianFibration h.2.2.1).isEquivalence_fibreMap _

/-- The map from the fibre product to the path replacement of `g : Z ⟶ Y` and the constant paths
give the pullback along the projection to `Z`. -/
theorem sheafPullback_toPathReplacement (f : X ⟶ Y) (g : Z ⟶ Y) :
    AreNaturallyEquivalent (sheafPullback (fibreProduct.toPathReplacement f g))
      (sheafPullback (pathReplacement.incl g) ≫ sheafPullback (fibreProduct.snd f g)) := by
  obtain ⟨h₁, h₂, K, hK, hK'⟩ := isEquivalence_sheafPullback_incl g
  have := quasicategory_qc (fibreProduct f g)
  have e₁ : sheafPullback (fibreProduct.snd (𝟙 Y) g) ≫ sheafPullback (pathReplacement.incl g) =
      𝟙 _ := by
    rw [← sheafPullback_comp, pathReplacement.incl_snd, sheafPullback_id]
  have e₂ := hK.comp_left
    (sheafPullback (pathReplacement.incl g) ≫ sheafPullback (fibreProduct.snd (𝟙 Y) g))
  simp only [Category.assoc, reassoc_of% e₁, Category.comp_id] at e₂
  have e₃ := (hK.trans e₂.symm).comp_right (sheafPullback (fibreProduct.toPathReplacement f g))
  rw [Category.assoc, ← sheafPullback_comp, fibreProduct.toPathReplacement_snd,
    Category.id_comp] at e₃
  exact e₃

/-- **Pullback along constant paths is an equivalence of bar constructions.** -/
theorem isEquivalence_constantPathsPullback (f : X ⟶ Y) (g : Z ⟶ Y) :
    InfinityCat.IsEquivalence (constantPathsPullback f g) := by
  have hX := isMonoidalFunctor_associativeFunctor_qcPullback f
  have hp := isMonoidalFunctor_associativeFunctor_qcPullback (pathReplacement.proj g)
  have hi := isMonoidalFunctor_associativeFunctor_qcPullback (pathReplacement.incl g)
  refine isEquivalence_barMap (φ := pullback.map _ _ _ _ (𝟙 _) (selfTensoredMap hi.2.2) _
      ((associativeFunctor_qcPullback_comp (pathReplacement.incl_proj g)).trans
        (Category.id_comp _).symm) (selfTensoredMap_toOperad _).symm)
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hX.1.reversedMonoidal
      hX.2.1.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hX.2.2)).isIsofibration
    (isEquivalence_moduleMap hp.1 hp.2.1 hi.2.1 hp.2.2 hi.2.2
      (isEquivalence_associativeFunctor_incl g)
      (associativeFunctor_qcPullback_comp (pathReplacement.incl_proj g))
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) ?_)
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) ?_ (pullback.lift_snd _ _ _)
  · rw [leftModuleOfFunctor.arrow, leftModuleOfFunctor.arrow, Category.assoc]
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (pullback.snd _ _ ≫ ·) (Subcomplex.lift_ι _ _)
  · refine (pullback.lift_fst _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) ?_).trans
      (Category.comp_id _))
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [pullback.lift_snd, selfTensoredMap_id, Category.comp_id, Category.id_comp]

end FurtherTheory
