import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Category.Ribbon.Equivalence
import Canon.TensorCat.RibbonEquivalence

/-!
# Equivalence of ribbon categories

A ribbon category in the sense of `Canon.RibbonCategory` is a braided category with duals and a
ribbon structure, its twist `TensorCat.otherTwist`. Two linear ribbon categories are ribbon tensor
equivalent in the sense of `Canon.RibbonTensorEquivalent` exactly when their twists are ribbon
equivalent in the sense of `TensorCat.IsRibbonEquivalent`.

## Main results

* `Published2.Links.RibbonEquivalence.ribbonCategoryEquivTwist`: ribbon categories and ribbon
  structures.
* `Published2.Links.RibbonEquivalence.ribbonTensorEquivalent_iff_isRibbonEquivalent`: the two
  notions of equivalence agree for all linear ribbon categories over a field.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.RibbonEquivalence

/-- A ribbon category in the sense of `Canon.RibbonCategory`, on a given braided category with
duals, is the same as a ribbon structure in the sense of `TensorCat.IsRibbon`. -/
def ribbonCategoryEquivTwist (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] :
    Canon.RibbonCategory C ≃ {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ} where
  toFun _ := ⟨otherTwist C, isRibbon_otherTwist C⟩
  invFun θ := toOtherRibbonCategory θ.1 θ.2
  left_inv _ := rfl
  right_inv _ := rfl

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- Two linear ribbon categories over a field are ribbon tensor equivalent in the sense of
`Canon.RibbonTensorEquivalent` exactly when they are ribbon equivalent, with their twists as
ribbon structures, in the sense of `TensorCat.IsRibbonEquivalent`. -/
theorem ribbonTensorEquivalent_iff_isRibbonEquivalent [Canon.RibbonCategory C]
    [Canon.RibbonCategory D] :
    Canon.RibbonTensorEquivalent k C D ↔ IsRibbonEquivalent k (otherTwist C) (otherTwist D) := by
  constructor
  · rintro ⟨F, _, hF, hadd, hlin, heq⟩
    exact ⟨isRibbon_otherTwist C, isRibbon_otherTwist D, F, { braided := hF.map_braiding },
      ⟨hadd, hlin, inferInstance, inferInstance, inferInstance⟩, heq, hF.map_twist⟩
  · rintro ⟨-, -, F, hF, ⟨hadd, hlin, -⟩, heq, htwist⟩
    exact ⟨F, inferInstance, ⟨hF.braided, htwist⟩, hadd, hlin, heq⟩

variable {C D}

/-- Two ribbon structures are ribbon equivalent in the sense of `TensorCat.IsRibbonEquivalent`
exactly when their ribbon categories are ribbon tensor equivalent in the sense of
`Canon.RibbonTensorEquivalent`. -/
theorem isRibbonEquivalent_iff_ribbonTensorEquivalent (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ)
    (θ' : 𝟭 D ≅ 𝟭 D) (hθ' : IsRibbon θ') :
    IsRibbonEquivalent k θ θ' ↔
      letI := toOtherRibbonCategory θ hθ
      letI := toOtherRibbonCategory θ' hθ'
      Canon.RibbonTensorEquivalent k C D :=
  letI := toOtherRibbonCategory θ hθ
  letI := toOtherRibbonCategory θ' hθ'
  (ribbonTensorEquivalent_iff_isRibbonEquivalent k C D).symm

end Published2.Links.RibbonEquivalence
