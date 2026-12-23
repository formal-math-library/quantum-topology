import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.RibbonOfSpherical
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The neutral component of a ribbon crossed category

* `FurtherTheory.CrossedRibbon.isRibbon_of_component`: on a braided graded category a twist is a
  ribbon structure when it is self-dual on the homogeneous objects.
* `FurtherTheory.CrossedRibbon.neutralTwist_dual`: in degree `1` the crossed twist, followed by the
  unit isomorphism of the action, is self-dual.
* `FurtherTheory.CrossedRibbon.isRibbon_neutral`: the neutral component is a ribbon category.
-/

universe w w' v u

noncomputable section

namespace FurtherTheory.CrossedRibbon

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.GModular
open Functor.LaxMonoidal
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- A twist on a braided graded category is a ribbon structure when it is self-dual on the
homogeneous objects. -/
theorem isRibbon_of_component {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (γ : Grading G C)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (h : ∀ g X, γ.component g X →
      rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C)) : IsRibbon θ := by
  have := γ.monoidalPreadditive
  refine ⟨hθ, fun X => ?_⟩
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  let p : ∀ i, X ⟶ Y i := fun i => e.hom ≫ b.π i
  let q : ∀ i, Y i ⟶ X := fun i => b.ι i ≫ e.inv
  have hid : ∑ i, p i ≫ q i = 𝟙 X := by
    simpa only [p, q, Category.assoc] using Grading.sum_bicone_idem hb e
  have hmate : ∀ f : X ⟶ X,
      rightAdjointMate f = ∑ i, rightAdjointMate (q i) ≫ rightAdjointMate (f ≫ p i) := fun f => by
    conv_lhs => rw [← Category.comp_id f, ← hid, Preadditive.comp_sum, rightAdjointMate_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, comp_rightAdjointMate]
  calc rightAdjointMate (θ.hom.app X)
      = ∑ i, rightAdjointMate (q i) ≫ rightAdjointMate (𝟙 X ≫ p i) ≫ θ.hom.app (Xᘁ : C) := by
        rw [hmate]
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        have hnat : θ.hom.app X ≫ p i = p i ≫ θ.hom.app (Y i) := (θ.hom.naturality (p i)).symm
        rw [hnat, comp_rightAdjointMate, h _ _ (hY i), Category.id_comp]
        exact (θ.hom.naturality (rightAdjointMate (p i))).symm
    _ = θ.hom.app (Xᘁ : C) := by
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp]
        simp only [Category.id_comp]
        have h1 := hmate (𝟙 X)
        simp only [Category.id_comp, rightAdjointMate_id] at h1
        rw [← h1, Category.id_comp]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C)

/-- The crossed twists of an object for two equal degrees agree. -/
theorem crossedTwist_comp_eqToHom {g g' : G} (h : g = g') (X : C) (hX : S.grading.component g X)
    (hX' : S.grading.component g' X) :
    S.crossedTwist g X hX ≫ eqToHom (congrArg (fun m => (S.action.F m).obj X) h) =
      S.crossedTwist g' X hX' := by
  subst h
  simp

/-- In degree `1` the twist carried back to the dual is that of the dual. -/
theorem dualTwist_one {X : C} (hX : S.grading.component 1 (Xᘁ : C))
    (hY : S.grading.component 1⁻¹ ((S.action.F 1).obj (Xᘁ : C))) :
    S.dualTwist 1 X hY = S.action.unitIso.hom.app (Xᘁ : C) ≫ S.crossedTwist 1 (Xᘁ : C) hX ≫
      S.action.unitIso.hom.app (Xᘁ : C) := by
  have hY' : S.grading.component 1 ((S.action.F 1).obj (Xᘁ : C)) := by simpa using hY
  have h1 := S.crossedTwist_naturality 1 hY' hX (S.action.unitIso.hom.app (Xᘁ : C))
  have h2 := S.action.map_unitIso_hom_app (Xᘁ : C)
  rw [← Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ S.action.unitIso.hom.app (Xᘁ : C)) h1.symm)
  rw [BraidedGCrossed.dualTwist, BraidedGCrossed.invComp, h2, NatTrans.comp_app,
    GroupAction.congrIso_hom_app, ← crossedTwist_comp_eqToHom S inv_one _ hY hY',
    S.action.γ_congr inv_one rfl (Xᘁ : C)]
  simp

variable {S}

/-- **In degree `1` the twist followed by the unit isomorphism of the action is self-dual.** -/
theorem neutralTwist_dual (hS : S.IsGRibbon) {X : C} (hX : S.grading.component 1 X)
    (hX' : S.grading.component 1 (Xᘁ : C)) :
    (S.crossedTwist 1 (Xᘁ : C) hX' ≫ S.action.unitIso.hom.app (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ (S.crossedTwist 1 X hX ≫ S.action.unitIso.hom.app X) ≫ ε_ X (Xᘁ : C) := by
  have hY : S.grading.component 1⁻¹ ((S.action.F 1).obj (Xᘁ : C)) := by
    simpa using S.map_component 1 1 _ hX'
  have h : S.dualTwist 1 X hY ▷ X ≫ ε_ X (Xᘁ : C) =
      (S.action.F 1).obj (Xᘁ : C) ◁ S.crossedTwist 1 X hX ≫ μ (S.action.F 1) (Xᘁ : C) X ≫
        (S.action.F 1).map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η (S.action.F 1) :=
    hS.twist_dual 1 X hX hY
  have hu : Functor.OplaxMonoidal.η (S.action.F 1) = S.action.unitIso.hom.app (𝟙_ C) := by
    have hm := NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom)
    rw [← cancel_epi (ε (S.action.F 1)), Functor.Monoidal.ε_η]
    exact hm.symm
  have ht := NatTrans.IsMonoidal.tensor (τ := S.action.unitIso.hom) (Xᘁ : C) X
  have hn := S.action.unitIso.hom.naturality (ε_ X (Xᘁ : C))
  rw [dualTwist_one S hX' hY, hu, hn] at h
  rw [← cancel_epi (S.action.unitIso.hom.app (Xᘁ : C) ▷ X), ← comp_whiskerRight_assoc]
  refine h.trans ?_
  rw [reassoc_of% ht]
  simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc]

/-- **The neutral component of a ribbon crossed category is a ribbon category**: with the crossed
braiding and the crossed twist, both followed by the unit isomorphism of the action. -/
theorem isRibbon_neutral [MonoidalPreadditive C] (hS : S.IsGRibbon) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    ∃ θ : 𝟭 (S.grading.component 1).FullSubcategory ≅ 𝟭 _, IsRibbon θ ∧
      ∀ X, (θ.hom.app X).hom =
        S.crossedTwist 1 X.obj X.property ≫ S.action.unitIso.hom.app X.obj := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let θ := pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality
  have hθ : ∀ X, (θ.hom.app X).hom =
      S.crossedTwist 1 X.obj X.property ≫ S.action.unitIso.hom.app X.obj :=
    pivotalTwist_neutral_hom S
  refine ⟨θ, ⟨isTwist_pivotalTwist _, fun X => ?_⟩, hθ⟩
  refine rightAdjointMate_eq_of_whiskerRight_comp_evaluation _ _ (ObjectProperty.hom_ext _ ?_)
  have h := neutralTwist_dual hS X.property (Xᘁ : (S.grading.component 1).FullSubcategory).property
  change (θ.hom.app _).hom ▷ X.obj ≫ _ = _ ◁ (θ.hom.app X).hom ≫ _
  rw [hθ, hθ]
  exact h

end FurtherTheory.CrossedRibbon
