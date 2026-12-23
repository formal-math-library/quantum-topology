/-
Morphisms that take a neck away and put it back.
-/
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Necks

The Floer complex of a connected sum with `S¹ × S²` is twice that of the manifold. The two-handles
that take the sphere away and put it back are two morphisms `f` and `g` whose composite is the
action of the circle, and morphisms that this action kills factor through them.

## Main definitions

* `FurtherProofs.FloerNaturality.IsNeck`: the two morphisms.
* `FurtherProofs.FloerNaturality.IsComplementHom`: the second one and the action of the circle.

## Main results

* `FurtherProofs.FloerNaturality.IsComplementHom.isNeck`: these are enough for a neck.
* `FurtherProofs.FloerNaturality.IsNeck.of_square`: isomorphic objects.
* `FurtherProofs.FloerNaturality.IsNeck.exists_comp_eq`: morphisms from the connected sum.
* `FurtherProofs.FloerNaturality.IsNeck.exists_eq_comp`: morphisms to the connected sum.
-/

open CategoryTheory

universe u v

namespace FurtherProofs.FloerNaturality

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C}

/-- The morphism `f` has a section and `g` a retraction, and up to morphisms through `f ≫ g` the
identity is the composite with them. -/
structure IsNeck (f : X ⟶ Y) (g : Y ⟶ X) : Prop where
  exists_section : ∃ (e : Y ⟶ X) (s : X ⟶ X), e ≫ f = 𝟙 Y ∧ f ≫ e + s ≫ f ≫ g = 𝟙 X
  exists_retraction : ∃ (p : X ⟶ Y) (s : X ⟶ X), g ≫ p = 𝟙 Y ∧ p ≫ g + (f ≫ g) ≫ s = 𝟙 X

/-- The morphism `g` has a retraction `p`, the identity is the sum of `p ≫ g` and a morphism after
`a`, and `a ≫ p` has a section. -/
def IsComplementHom (a : X ⟶ X) (g : Y ⟶ X) : Prop :=
  ∃ (p : X ⟶ Y) (s : X ⟶ X) (e : Y ⟶ X), g ≫ p = 𝟙 Y ∧ p ≫ g + a ≫ s = 𝟙 X ∧ e ≫ a ≫ p = 𝟙 Y

/-- **A morphism that complements the action of the circle** is enough for a neck. -/
theorem IsComplementHom.isNeck {f : X ⟶ Y} {g : Y ⟶ X} (h : IsComplementHom (f ≫ g) g) :
    IsNeck f g := by
  obtain ⟨p, s, e, hp, hs, he⟩ := h
  have he' : e ≫ f = 𝟙 Y := by
    rwa [Category.assoc, hp, Category.comp_id] at he
  refine ⟨⟨e, (𝟙 X - f ≫ e) ≫ p ≫ e, he', ?_⟩, p, s, hp, hs⟩
  have h₁ : (𝟙 X - f ≫ e) ≫ p ≫ g = 𝟙 X - f ≫ e := by
    rw [eq_sub_of_add_eq hs, Preadditive.comp_sub, Category.comp_id, sub_eq_self,
      Preadditive.sub_comp, Category.id_comp]
    simp only [Category.assoc]
    rw [reassoc_of% he', sub_self]
  simp only [Category.assoc]
  rw [reassoc_of% he', h₁, add_sub_cancel]

namespace IsNeck

variable {f : X ⟶ Y} {g : Y ⟶ X}

/-- **Isomorphic objects.** -/
theorem of_square (h : IsNeck f g) {X' Y' : C} (i : X ≅ X') (j : Y ≅ Y') {f' : X' ⟶ Y'}
    {g' : Y' ⟶ X'} (hf : f ≫ j.hom = i.hom ≫ f') (hg : g ≫ i.hom = j.hom ≫ g') : IsNeck f' g' := by
  obtain rfl := (Iso.inv_comp_eq i).2 hf
  obtain rfl := (Iso.inv_comp_eq j).2 hg
  obtain ⟨⟨e, s, h₁, h₂⟩, p, t, h₃, h₄⟩ := h
  refine ⟨⟨j.inv ≫ e ≫ i.hom, i.inv ≫ s ≫ i.hom, ?_, ?_⟩, i.inv ≫ p ≫ j.hom, i.inv ≫ t ≫ i.hom,
    ?_, ?_⟩
  · simp [reassoc_of% h₁]
  · have := congrArg (fun a => i.inv ≫ a ≫ i.hom) h₂
    simpa using this
  · simp [reassoc_of% h₃]
  · have := congrArg (fun a => i.inv ≫ a ≫ i.hom) h₄
    simpa using this

/-- **Morphisms from the connected sum** that the action of the circle kills. -/
theorem exists_comp_eq (h : IsNeck f g) {φ : X ⟶ Z} (hφ : (f ≫ g) ≫ φ = 0) :
    ∃ χ : Y ⟶ Z, f ≫ χ = φ := by
  obtain ⟨e, s, -, hs⟩ := h.exists_section
  refine ⟨e ≫ φ, ?_⟩
  have h₁ := congrArg (· ≫ φ) hs
  simp only [Preadditive.add_comp, Category.assoc, Category.id_comp] at h₁ hφ
  rwa [hφ, Limits.comp_zero, add_zero] at h₁

/-- **Morphisms to the connected sum** that the action of the circle kills. -/
theorem exists_eq_comp (h : IsNeck f g) {φ : Z ⟶ X} (hφ : φ ≫ f ≫ g = 0) :
    ∃ χ : Z ⟶ Y, χ ≫ g = φ := by
  obtain ⟨p, s, -, hs⟩ := h.exists_retraction
  refine ⟨φ ≫ p, ?_⟩
  have h₁ := congrArg (φ ≫ ·) hs
  simp only [Preadditive.comp_add, Category.comp_id] at h₁
  rwa [← Category.assoc φ (f ≫ g), hφ, Limits.zero_comp, add_zero, ← Category.assoc] at h₁

end IsNeck

end FurtherProofs.FloerNaturality
