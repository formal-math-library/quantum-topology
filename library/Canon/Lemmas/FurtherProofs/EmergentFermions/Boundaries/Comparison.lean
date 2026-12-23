/-
Comparisons of the 2-morphisms between images of two pseudofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SeparatingPoint

/-!
# Comparisons of images

Two pseudofunctors `H` and `K` out of the same bicategory may have the same 2-morphisms between
images of 1-morphisms, compatibly with both compositions.

* `FurtherProofs.EmergentFermions.ImageComparison`: such comparisons.
* `FurtherProofs.EmergentFermions.ImageComparison.symm`: the inverse of a comparison.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- A comparison of the 2-morphisms between images of two pseudofunctors. -/
structure ImageComparison (H : A ⥤ᵖ M) (K : A ⥤ᵖ D) where
  /-- The comparison. -/
  equiv {a b : A} (f g : a ⟶ b) : (H.map f ⟶ H.map g) ≃ (K.map f ⟶ K.map g)
  map₂ {a b : A} {f g : a ⟶ b} (η : f ⟶ g) : equiv f g (H.map₂ η) = K.map₂ η
  comp {a b : A} {f g h : a ⟶ b} (φ : H.map f ⟶ H.map g) (ψ : H.map g ⟶ H.map h) :
    equiv f h (φ ≫ ψ) = equiv f g φ ≫ equiv g h ψ
  whiskerLeft {a b c : A} (x : a ⟶ b) {f g : b ⟶ c} (φ : H.map f ⟶ H.map g) :
    equiv (x ≫ f) (x ≫ g) (imageLeft H x φ) = imageLeft K x (equiv f g φ)
  whiskerRight {a b c : A} {f g : a ⟶ b} (φ : H.map f ⟶ H.map g) (x : b ⟶ c) :
    equiv (f ≫ x) (g ≫ x) (imageRight H φ x) = imageRight K (equiv f g φ) x

/-- The inverse of a comparison. -/
@[simps]
def ImageComparison.symm {H : A ⥤ᵖ M} {K : A ⥤ᵖ D} (β : ImageComparison H K) :
    ImageComparison K H where
  equiv f g := (β.equiv f g).symm
  map₂ η := by simp [Equiv.symm_apply_eq, β.map₂]
  comp φ ψ := by simp [Equiv.symm_apply_eq, β.comp]
  whiskerLeft x φ := by simp [Equiv.symm_apply_eq, β.whiskerLeft]
  whiskerRight φ x := by simp [Equiv.symm_apply_eq, β.whiskerRight]

end FurtherProofs.EmergentFermions
