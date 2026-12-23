import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Axioms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Cells

/-!
# The unit equations from their triangles

The second and the third unit equation of a monoidal bicategory hold if the pentagonator respects
the triangles that cancel the unit: the converses of `Checks.MonoidalBicategory.unitPrism₂_respects`
and `Checks.MonoidalBicategory.unitPrism₃_respects`.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e s t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
  {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {k : s ⟶ t}

/-- The second unit equation over plain cells. -/
private theorem prism₂_of_respects {p₁ : a ⟶ s} {p₂ : b ⟶ s} {p₃ : c ⟶ t} {p₄ : d ⟶ t}
    {p₅ p₅' : e ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p₁} {n₂ : p₂ ≫ k ≅ x₂ ≫ p₃} {φ₃ : x₃ ≫ p₄ ≅ p₃}
    {n₁ : p₁ ≫ k ≅ y₁ ≫ p₅'} {i : p₅' ≅ p₅} {ψ₂ : y₂ ≫ p₄ ≅ p₅}
    (h : Respects (triComp (triPost φ₁ k) (triComp n₂.symm φ₃))
      (triComp (n₁ ≪≫ whiskerLeftIso y₁ i).symm ψ₂) π.hom) :
    (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom =
      𝟙 _ ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ n₁.hom ⊗≫ y₁ ◁ i.hom ⊗≫ 𝟙 _ := by
  have e : π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom =
      (triComp (triPost φ₁ k) (triComp n₂.symm φ₃)).hom ≫ (n₁ ≪≫ whiskerLeftIso y₁ i).hom := by
    generalize n₁ ≪≫ whiskerLeftIso y₁ i = n at h ⊢
    rw [← show _ = _ from h]
    simp only [triComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
      Iso.inv_hom_id]
    bicategory
  calc
    _ = (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ (π.hom ▷ p₄ ⊗≫ y₁ ◁ ψ₂.hom) := by bicategory
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ (φ₃.inv ≫ φ₃.hom) ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ n₁.hom ⊗≫
        y₁ ◁ i.hom ⊗≫ 𝟙 _ := by
      rw [e]
      simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The third unit equation over plain cells. -/
private theorem prism₃_of_respects {p₁ : a ⟶ s} {p₂ : b ⟶ s} {p₃ : c ⟶ t} {p₄ : d ⟶ t}
    {p₅ p₅' : e ⟶ s} {φ₁ : x₁ ≫ p₂ ≅ p₁} {n₂ : p₂ ≫ k ≅ x₂ ≫ p₃} {φ₃ : x₃ ≫ p₄ ≅ p₃}
    {ψ₁ : y₁ ≫ p₅ ≅ p₁} {i : p₅ ≅ p₅'} {n : p₅' ≫ k ≅ y₂ ≫ p₄}
    (h : Respects (triComp (triPost φ₁ k) (triComp n₂.symm φ₃))
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm) π.hom) :
    (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ π.hom ▷ p₄ =
      𝟙 _ ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ ψ₁.inv ▷ k ⊗≫ y₁ ◁ (i.hom ▷ k ≫ n.hom) ⊗≫ 𝟙 _ := by
  have e : π.hom ▷ p₄ = (triComp (triPost φ₁ k) (triComp n₂.symm φ₃)).hom ≫
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm).inv :=
    (Iso.eq_comp_inv _).2 h
  calc
    _ = 𝟙 _ ⊗≫ (x₁ ≫ x₂) ◁ (φ₃.inv ≫ φ₃.hom) ⊗≫ x₁ ◁ n₂.inv ⊗≫ φ₁.hom ▷ k ⊗≫ ψ₁.inv ▷ k ⊗≫
        y₁ ◁ (i.hom ▷ k ≫ n.hom) ⊗≫ 𝟙 _ := by
      rw [e]
      simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Plain

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {ν : TwoUnitors U} {π : Pentagonator S}

/-- The second unit equation holds if the pentagonator at `A, I, C, D` respects the triangles that
cancel `I`. -/
theorem unitPrism₂_of_respects
    (h : ∀ A C D, MiddlePrism π (ν.middleApp A C) (ν.middleApp A (S.tensorObj C D))
      (ν.leftApp C D)) : ν.UnitPrism₂ π :=
  fun A C D => prism₂_of_respects (h A C D)

/-- The third unit equation holds if the pentagonator at `A, B, I, D` respects the triangles that
cancel `I`. -/
theorem unitPrism₃_of_respects
    (h : ∀ A B D, RightPrism π (ν.rightApp A B) (ν.middleApp B D)
      (ν.middleApp (S.tensorObj A B) D)) : ν.UnitPrism₃ π :=
  fun A B D => prism₃_of_respects (h A B D)

end FurtherProofs.EmergentFermions
