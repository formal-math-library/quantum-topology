import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.CocontinuousPrecomposition
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Composition of colimit-preserving functors

Composition is a functor of two variables `Fun^L(U, C) × Fun^L(A, U) ⟶ Fun^L(A, C)` that
preserves small colimits in each variable when the targets are cocomplete.  It commutes strictly
with composition on the outside with a functor `C ⟶ C'`, and with the transformations induced by
one, so an adjunction of cocontinuous functors gives two adjunctions that correspond under it.

See more: Lurie, *Higher algebra*, Remark 4.8.1.18.

## Main definitions and results

* `InfinityCat.cocontinuousPostcomp`: composition on the outside.
* `InfinityCat.cocontinuousComposition`: composition.
* `InfinityCat.preservesColimitsInEachVariable_compositionHom`.
* `InfinityCat.Adjunction.exists_cocontinuousPostcomp_pair`: the two adjunctions, with the mate.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

/-- The composition of internal homs. -/
def compositionMap (A U C : SSet.{u}) :
    (ihom U).obj C ⊗ (ihom A).obj U ⟶ (ihom A).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev A).app U) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev U).app C)

/-- The composition with a fixed inner functor, evaluated. -/
theorem compositionMap_evalAt_left {A U C : SSet.{u}} (g : ((ihom A).obj U) _⦋0⦌) (a : A _⦋0⦌) :
    lift (𝟙 _) (SSet.const g) ≫ compositionMap A U C ≫ SSet.evalAt C a =
      SSet.evalAt C ((homOfVertex g).app _ a) := by
  have key : lift (SSet.const a) (SSet.const g) ≫ (ihom.ev A).app U =
      (SSet.const ((SSet.evalAt U a).app _ g) : (ihom U).obj C ⟶ U) := by
    rw [← SSet.const_comp g (SSet.evalAt U a), SSet.evalAt, ← Category.assoc, comp_lift,
      SSet.comp_const, Category.comp_id]
  rw [comp_evalAt, compositionMap, MonoidalClosed.uncurry_curry,
    ← evalAt_app_eq_homOfVertex_app g a]
  ext m h
  exact congrArg (fun k : (ihom U).obj C ⟶ U => ((ihom.ev U).app C).app m (k.app m h, h)) key

/-- The composition with a fixed outer functor, evaluated. -/
theorem compositionMap_evalAt_right {A U C : SSet.{u}} (h : ((ihom U).obj C) _⦋0⦌) (a : A _⦋0⦌) :
    lift (SSet.const h) (𝟙 _) ≫ compositionMap A U C ≫ SSet.evalAt C a =
      SSet.evalAt U a ≫ homOfVertex h := by
  rw [comp_evalAt, compositionMap, MonoidalClosed.uncurry_curry]
  ext m g
  rfl

/-- The composite of two vertices is the composite of their maps. -/
theorem homOfVertex_compositionMap_app {A U C : SSet.{u}} (h : ((ihom U).obj C) _⦋0⦌)
    (g : ((ihom A).obj U) _⦋0⦌) :
    homOfVertex ((compositionMap A U C).app _ (h, g)) = homOfVertex g ≫ homOfVertex h := by
  refine (homOfVertex_app_eq (compositionMap A U C)
    ((h, g) : ((ihom U).obj C ⊗ (ihom A).obj U : SSet.{u}) _⦋0⦌)).trans ?_
  rw [compositionMap, MonoidalClosed.uncurry_curry]
  ext m a
  rfl

section

variable {A U C : SSet.{u}}

/-- Composition, on the full parts of the maps that preserve small colimits. -/
def compositionHom (A U C : SSet.{u}) :
    (fullSubcomplex _ (cocontinuousMaps.{w} U C) : SSet.{u}) ⊗
        (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{u}) ⟶
      fullSubcomplex _ (cocontinuousMaps.{w} A C) :=
  Subcomplex.lift (((fullSubcomplex _ (cocontinuousMaps.{w} U C)).ι ⊗ₘ
      (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι) ≫ compositionMap A U C)
    (range_le_fullSubcomplex _ fun x => by
      obtain ⟨h, g⟩ := x
      change SSet.PreservesSmallColimits.{w}
        (homOfVertex ((compositionMap A U C).app _ (h.1, g.1)))
      rw [homOfVertex_compositionMap_app]
      exact PresentableObj.preservesSmallColimits_comp ((vertex_mem_fullSubcomplex_iff _).1 g.2)
        ((vertex_mem_fullSubcomplex_iff _).1 h.2))

/-- Composition lies over the composition of all maps. -/
theorem compositionHom_ι : compositionHom.{w} A U C ≫
      (fullSubcomplex _ (cocontinuousMaps.{w} A C)).ι =
    ((fullSubcomplex _ (cocontinuousMaps.{w} U C)).ι ⊗ₘ
      (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι) ≫ compositionMap A U C :=
  Subcomplex.lift_ι _ _

variable [Quasicategory A] [Quasicategory U] [Quasicategory C]

/-- The inclusion of the colimit-preserving functors and evaluation preserve colimits. -/
theorem preservesSmallColimits_cocontinuous_ι
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C)
    (a : A _⦋0⦌) :
    SSet.PreservesSmallColimits.{w}
      ((fullSubcomplex _ (cocontinuousMaps.{w} A C)).ι ≫ SSet.evalAt C a) := by
  refine (preservesSmallColimits_into_functors_iff hC _).1 ?_ a
  simpa only [Category.id_comp] using (preservesSmallColimits_fullSubcomplex_lift_iff
    (fun K hK => hasColimitsOfShape_functors (hC K hK)) (cocontinuousMaps.{w} A C)
    (cocontinuousMaps_closed hC) (𝟙 _)).1 (PresentableObj.preservesSmallColimits_id _)

/-- **Composition preserves colimits in each variable.** -/
theorem preservesColimitsInEachVariable_compositionHom
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C)
    (hU : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K U) :
    PreservesColimitsInEachVariable.{w} (compositionHom.{w} A U C) := by
  refine ⟨fun g => ?_, fun h => ?_⟩ <;>
  refine (preservesSmallColimits_fullSubcomplex_lift_iff
    (fun K hK => hasColimitsOfShape_functors (hC K hK)) (cocontinuousMaps.{w} A C)
    (cocontinuousMaps_closed hC) _).2 ?_ <;>
  rw [Category.assoc, compositionHom_ι, preservesSmallColimits_into_functors_iff hC] <;>
  intro a
  · have e : lift (𝟙 _) (SSet.const g) ≫ ((fullSubcomplex _ (cocontinuousMaps.{w} U C)).ι ⊗ₘ
          (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι) =
        (fullSubcomplex _ (cocontinuousMaps.{w} U C)).ι ≫ lift (𝟙 _) (SSet.const g.1) := by
      ext m x <;> rfl
    rw [reassoc_of% e, Category.assoc, Category.assoc, compositionMap_evalAt_left]
    exact preservesSmallColimits_cocontinuous_ι hC _
  · have e : lift (SSet.const h) (𝟙 _) ≫ ((fullSubcomplex _ (cocontinuousMaps.{w} U C)).ι ⊗ₘ
          (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι) =
        (fullSubcomplex _ (cocontinuousMaps.{w} A U)).ι ≫ lift (SSet.const h.1) (𝟙 _) := by
      ext m x <;> rfl
    rw [reassoc_of% e, Category.assoc, Category.assoc, compositionMap_evalAt_right,
      ← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_cocontinuous_ι hU a)
      ((vertex_mem_fullSubcomplex_iff _).1 h.2)

end

variable {A U C C' : SSet.QCat.{u}}

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

/-- Composition on the outside with a cocontinuous functor keeps cocontinuity. -/
theorem funQCatMap_mem (X : SSet.QCat.{u}) {F : C ⟶ C'}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) (g : (funQCat X.obj C).obj _⦋0⦌)
    (hg : SSet.PreservesSmallColimits.{w} ((homVertexEquiv X.obj C.obj).symm g)) :
    SSet.PreservesSmallColimits.{w} ((homVertexEquiv X.obj C'.obj).symm
      ((funQCatMap X.obj F).hom.app _ g)) := by
  rw [show (homVertexEquiv X.obj C'.obj).symm ((funQCatMap X.obj F).hom.app _ g) =
      (homVertexEquiv X.obj C.obj).symm g ≫ F.hom from homOfVertex_map F.hom g]
  exact PresentableObj.preservesSmallColimits_comp hg hF

/-- Composition on the outside, between colimit-preserving functors. -/
abbrev cocontinuousPostcomp (X : SSet.QCat.{u}) {F : C ⟶ C'}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) :
    cocontinuousQCat.{w} X C ⟶ cocontinuousQCat.{w} X C' :=
  fullQCatMap (funQCatMap X.obj F) (funQCatMap_mem X hF)

variable (A U C) in
/-- **Composition of colimit-preserving functors.** -/
def cocontinuousComposition :
    TwoCells.timesQCat (cocontinuousQCat.{w} U C) (cocontinuousQCat.{w} A U) ⟶
      cocontinuousQCat.{w} A C :=
  ObjectProperty.homMk (compositionHom.{w} A.obj U.obj C.obj)

/-- Composition commutes with composition on the outside. -/
theorem cocontinuousComposition_postcomp {F : C ⟶ C'}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) :
    cocontinuousComposition.{w} A U C ≫ cocontinuousPostcomp A hF =
      TwoCells.timesMap (cocontinuousPostcomp U hF) (cocontinuousQCat.{w} A U) ≫
        cocontinuousComposition.{w} A U C' := by
  refine ObjectProperty.hom_ext _ ((cancel_mono (fullSubcomplex _ _).ι).1
    (MonoidalClosed.uncurry_injective ?_))
  ext m ⟨a, x⟩
  rfl

/-- **An adjunction acts compatibly on both sides of composition.**  The mate of the strict
square of left adjoints is the strict square of right adjoints. -/
theorem Adjunction.exists_cocontinuousPostcomp_pair {F : C ⟶ C'} {G : C' ⟶ C}
    (adj : InfinityCat.Adjunction F G) (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) :
    ∃ (adj₀ : Bicategory.Adjunction
        (TwoCells.timesMap (cocontinuousPostcomp U hF) (cocontinuousQCat.{w} A U))
        (TwoCells.timesMap (cocontinuousPostcomp U hG) (cocontinuousQCat.{w} A U)))
      (adj₁ : Bicategory.Adjunction (cocontinuousPostcomp A hF) (cocontinuousPostcomp A hG)),
      IsIso (Bicategory.mateEquiv adj₀ adj₁
        (eqToHom (cocontinuousComposition_postcomp hF))) := by
  let W := cocontinuousQCat.{w} A U
  let a₀ : InfinityCat.Adjunction (cocontinuousPostcomp.{w} U hF) (cocontinuousPostcomp.{w} U hG) :=
    (adj.funQCat U.obj).restrict (funQCatMap_mem U hF) (funQCatMap_mem U hG)
  let a₁ : InfinityCat.Adjunction (cocontinuousPostcomp.{w} A hF) (cocontinuousPostcomp.{w} A hG) :=
    (adj.funQCat A.obj).restrict (funQCatMap_mem A hF) (funQCatMap_mem A hG)
  obtain ⟨σ, hσ⟩ := a₀.left_triangle
  obtain ⟨τ, hτ⟩ := a₀.right_triangle
  refine ⟨{
    unit := TwoCells.twoCell (TwoCells.timesHomotopy a₀.unit W.obj)
      (TwoCells.unit_ι₀ a₀.ι₀_unit W) (TwoCells.unit_ι₁ a₀.ι₁_unit W)
    counit := TwoCells.twoCell (TwoCells.timesHomotopy a₀.counit W.obj)
      (TwoCells.counit_ι₀ a₀.ι₀_counit W) (TwoCells.counit_ι₁ a₀.ι₁_counit W)
    left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 (TwoCells.left_prism σ hσ W)
    right_triangle :=
      (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 (TwoCells.right_prism τ hτ W) }, {
    unit := TwoCells.twoCell a₁.unit a₁.ι₀_unit a₁.ι₁_unit
    counit := TwoCells.twoCell a₁.counit a₁.ι₀_counit a₁.ι₁_counit
    left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 a₁.left_triangle
    right_triangle := (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 a₁.right_triangle }, ?_⟩
  rw [TwoCells.mateEquiv_eqToHom _ _ (cocontinuousComposition_postcomp hF)
    (cocontinuousComposition_postcomp hG).symm (TwoCells.timesHomotopy a₀.unit W.obj) a₁.unit
    _ _ _ _ rfl rfl ?_]
  · infer_instance
  refine (cancel_mono (fullSubcomplex _ _).ι).1 (MonoidalClosed.uncurry_injective ?_)
  ext m ⟨a, x⟩
  rfl

end InfinityCat
