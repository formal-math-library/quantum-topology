import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineCrossing

/-!
# Crossings up to scalars

Morphisms of two lines may carry one crossing of an object to another one only up to a scalar. The
scalars multiply when objects, lines or morphisms are composed.

## Main definitions

* `FurtherProofs.EmergentFermions.Scales`: a pair of morphisms carries one crossing to another one
  up to a scalar.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]

/-- Morphisms of lines carry one crossing of an object to another one, up to a scalar. -/
def Scales {X Y W W' T T' : M} (z : ℂ) (γ' : W' ⟶ T') (γ : W ⟶ T) (s : X ⊗ W' ≅ W ⊗ Y)
    (t : X ⊗ T' ≅ T ⊗ Y) : Prop :=
  X ◁ γ' ≫ t.hom = z • s.hom ≫ γ ▷ Y

namespace Scales

variable {X Y Z X₁ Y₁ A A' B B' C C' W W' W'' T T' T'' V V' U U' : M} {z z' : ℂ}

theorem id (s : X ⊗ W' ≅ W ⊗ Y) : Scales 1 (𝟙 W') (𝟙 W) s s := by
  simp [Scales]

theorem comp {γ' : A' ⟶ B'} {γ : A ⟶ B} {δ' : B' ⟶ C'} {δ : B ⟶ C} {s : X ⊗ A' ≅ A ⊗ Y}
    {t : X ⊗ B' ≅ B ⊗ Y} {u : X ⊗ C' ≅ C ⊗ Y} (h : Scales z γ' γ s t) (h' : Scales z' δ' δ t u) :
    Scales (z * z') (γ' ≫ δ') (γ ≫ δ) s u := by
  unfold Scales at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h', Linear.comp_smul, ← Category.assoc, h,
    comp_whiskerRight, Linear.smul_comp, Category.assoc, smul_smul, mul_comm]

theorem whiskerRightIso {γ' : W' ⟶ T'} {γ : W ⟶ T} {s : X ⊗ W' ≅ W ⊗ Y} {t : X ⊗ T' ≅ T ⊗ Y}
    (h : Scales z γ' γ s t) (e : Z ≅ X) :
    Scales z γ' γ (MonoidalCategory.whiskerRightIso e W' ≪≫ s)
      (MonoidalCategory.whiskerRightIso e T' ≪≫ t) := by
  unfold Scales at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, h, Linear.comp_smul]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem tensor {γ'' : W'' ⟶ T''} {γ' : W' ⟶ T'} {γ : W ⟶ T} {s : X ⊗ W' ≅ W ⊗ X₁}
    {t : X ⊗ T' ≅ T ⊗ X₁} {s' : Y ⊗ W'' ≅ W' ⊗ Y₁} {t' : Y ⊗ T'' ≅ T' ⊗ Y₁}
    (h : Scales z γ' γ s t) (h' : Scales z' γ'' γ' s' t') :
    Scales (z * z') γ'' γ (crossTensor s s') (crossTensor t t') := by
  unfold Scales at *
  simp only [crossTensor_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ γ'' ≫ t'.hom) ⊗≫ t.hom ▷ Y₁ ⊗≫ 𝟙 _ := by monoidal
    _ = z' • (𝟙 _ ⊗≫ X ◁ s'.hom ⊗≫ (X ◁ γ' ≫ t.hom) ▷ Y₁ ⊗≫ 𝟙 _) := by
      rw [h']
      simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      congr 1
      monoidal
    _ = _ := by
      rw [h]
      simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        smul_smul, mul_comm z z']
      congr 1
      monoidal

theorem pair {γ' : W' ⟶ T'} {γ : W ⟶ T} {δ' : V' ⟶ U'} {δ : V ⟶ U} {s : X ⊗ W' ≅ W ⊗ Y}
    {t : X ⊗ T' ≅ T ⊗ Y} {s' : Y ⊗ V' ≅ V ⊗ Z} {t' : Y ⊗ U' ≅ U ⊗ Z} (h : Scales z γ' γ s t)
    (h' : Scales z' δ' δ s' t') :
    Scales (z * z') (γ' ⊗ₘ δ') (γ ⊗ₘ δ) (crossPair s s') (crossPair t t') := by
  unfold Scales at *
  simp only [crossPair_hom, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ γ' ▷ V' ⊗≫ ((X ⊗ T') ◁ δ' ≫ t.hom ▷ U') ⊗≫ T ◁ t'.hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ γ' ≫ t.hom) ▷ V' ⊗≫ T ◁ (Y ◁ δ' ≫ t'.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = (z * z') • (𝟙 _ ⊗≫ s.hom ▷ V' ⊗≫ (γ ▷ (Y ⊗ V') ≫ T ◁ s'.hom) ⊗≫ T ◁ δ ▷ Z ⊗≫ 𝟙 _) := by
      rw [h, h']
      simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm z' z]
      congr 1
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      congr 1
      monoidal

end Scales

end FurtherProofs.EmergentFermions
