/-
2-morphisms between equivalences out of a simple unit are scalars.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject

/-!
# Scalars between equivalences

When the endomorphisms of `𝟙 I` are scalars, any 2-morphism between equivalences out of an object
equivalent to `I` is a multiple of any 2-isomorphism between them.

## Main results

* `HigherFusion.Reduction.exists_eq_smul`, `HigherFusion.Reduction.exists_eq_unit_smul`.
-/

universe w w₂ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  {I X Y : D} (hI : ∀ z : 𝟙 I ⟶ 𝟙 I, ∃ c : k, z = c • 𝟙 (𝟙 I))
  {e : I ⟶ X} (he : IsEquivalence e) {x y : X ⟶ Y} (hx : IsEquivalence x)

include hI he hx

/-- A 2-morphism between equivalences is a multiple of a 2-isomorphism. -/
theorem exists_eq_smul (Γ : x ≅ y) (Γ' : x ⟶ y) : ∃ c : k, Γ' = c • Γ.hom := by
  obtain ⟨w', ⟨u⟩, ⟨v⟩⟩ := he.comp hx
  obtain ⟨e', -, ⟨ε⟩⟩ := he
  let z : x ⟶ x := Γ' ≫ Γ.inv
  obtain ⟨c, hc⟩ := hI (u.hom ≫ (e ◁ z) ▷ w' ≫ u.inv)
  refine ⟨c, ?_⟩
  have h₁ : (e ◁ z) ▷ w' = (c • 𝟙 (e ≫ x)) ▷ w' := by
    rw [← cancel_epi u.hom, ← cancel_mono u.inv, Category.assoc, hc,
      LocallyLinear.smul_whiskerRight, id_whiskerRight]
    simp
  have h₂ : e ◁ z = e ◁ (c • 𝟙 x) := by
    rw [LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id]
    exact eq_of_whiskerRight v h₁
  have h₃ : z = c • 𝟙 x := eq_of_whiskerLeft ε h₂
  calc Γ' = z ≫ Γ.hom := by simp [z]
    _ = c • Γ.hom := by rw [h₃, Linear.smul_comp, Category.id_comp]

/-- A 2-isomorphism between equivalences is an invertible multiple of another. -/
theorem exists_eq_unit_smul (Γ Γ' : x ≅ y) : ∃ c : kˣ, Γ'.hom = (c : k) • Γ.hom := by
  obtain ⟨c, hc⟩ := exists_eq_smul hI he hx Γ Γ'.hom
  by_cases h : c = 0
  · obtain ⟨d, hd⟩ := exists_eq_smul hI he hx Γ' Γ.hom
    subst h
    rw [zero_smul] at hc
    rw [hc, smul_zero] at hd
    exact ⟨1, by rw [hc, hd, smul_zero]⟩
  · exact ⟨Units.mk0 c h, hc⟩

end HigherFusion.Reduction
