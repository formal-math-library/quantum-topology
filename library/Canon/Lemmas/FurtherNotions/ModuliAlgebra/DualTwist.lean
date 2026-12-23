import Canon.Lemmas.TensorCat.DualBraidedEquivalence
import Canon.TensorCat.Ribbon

/-!
# The dual of a twist

In a braided category with duals, the duals of the components of a twist are the components of a
twist at the dual objects.  The twist is a ribbon structure when the two agree.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_dual_twist`: the dual twist.
-/

universe v u

namespace FurtherNotions.ModuliAlgebra

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- An automorphism of the identity functor has a dual automorphism. -/
theorem exists_dual_automorphism (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ t : 𝟭 C ≅ 𝟭 C, ∀ X : C, t.hom.app (Xᘁ) = (show X ⟶ X from θ.hom.app X)ᘁ := by
  have : (unmopFunctor C).IsEquivalence := {}
  let F := rightDualOpFunctor C ⋙ unmopFunctor C
  let α : F ⋙ 𝟭 C ≅ F ⋙ 𝟭 C := Functor.isoWhiskerRight (NatIso.op θ) F
  exact ⟨((Functor.whiskeringLeft Cᵒᵖ C C).obj F).preimageIso α, fun X =>
    congr_app (((Functor.whiskeringLeft Cᵒᵖ C C).obj F).map_preimage α.hom) (op X)⟩

/-- **The dual of a twist** is a twist. -/
theorem exists_dual_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) :
    ∃ t : 𝟭 C ≅ 𝟭 C, IsTwist t ∧ ∀ X : C, t.hom.app (Xᘁ) = (show X ⟶ X from θ.hom.app X)ᘁ := by
  obtain ⟨t, ht⟩ := exists_dual_automorphism θ
  refine ⟨t, fun X Y => ?_, ht⟩
  have key : ∀ X Y : C, t.hom.app ((Xᘁ : C) ⊗ (Yᘁ : C)) = (β_ (Xᘁ : C) (Yᘁ)).hom ≫
      (β_ (Yᘁ : C) (Xᘁ)).hom ≫ (t.hom.app (Xᘁ) ⊗ₘ t.hom.app (Yᘁ)) := fun X Y => by
    let x : X ⟶ X := θ.hom.app X
    let y : Y ⟶ Y := θ.hom.app Y
    have h : (rightDualTensorIso Y X).inv ≫ t.hom.app ((Y ⊗ X)ᘁ) =
        t.hom.app ((Xᘁ : C) ⊗ (Yᘁ : C)) ≫ (rightDualTensorIso Y X).inv :=
      t.hom.naturality (rightDualTensorIso Y X).inv
    have hx := rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv x Y
    have hy := whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv y X
    have hxy : (show Y ⊗ X ⟶ Y ⊗ X from θ.hom.app (Y ⊗ X))ᘁ =
        (Y ◁ x)ᘁ ≫ (y ▷ X)ᘁ ≫ (β_ X Y).homᘁ ≫ (β_ Y X).homᘁ := by
      simp only [← comp_rightAdjointMate, Category.assoc, ← tensorHom_def]
      exact congrArg _ (hθ Y X)
    rw [← cancel_mono (rightDualTensorIso Y X).inv, ← h, ht, ht, ht, hxy, ← reassoc_of% hx,
      ← reassoc_of% hy, reassoc_of% rightDualTensorIso_inv_comp_rightAdjointMate_braiding Y X,
      rightDualTensorIso_inv_comp_rightAdjointMate_braiding X Y, ← tensorHom_def_assoc]
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_assoc, ← BraidedCategory.braiding_naturality_assoc]
    rfl
  have hs : ∀ Z : C, ∃ W : C, Nonempty ((Wᘁ : C) ≅ Z) := fun Z =>
    ⟨((rightDualOpFunctor C ⋙ unmopFunctor C).objPreimage Z).unop,
      ⟨(rightDualOpFunctor C ⋙ unmopFunctor C).objObjPreimageIso Z⟩⟩
  obtain ⟨X', ⟨i⟩⟩ := hs X
  obtain ⟨Y', ⟨j⟩⟩ := hs Y
  have h := t.hom.naturality (i.hom ⊗ₘ j.hom)
  have hi := t.hom.naturality i.hom
  have hj := t.hom.naturality j.hom
  simp only [Functor.id_obj, Functor.id_map] at h hi hj
  rw [← cancel_epi (i.hom ⊗ₘ j.hom), h, key]
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← hi, ← hj,
    BraidedCategory.braiding_naturality_assoc]

end FurtherNotions.ModuliAlgebra
