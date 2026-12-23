/-
Generalised inverses of endomorphisms of 1-cells into an object which splits through another.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Generalised inverses through a factorisation of the identity

If the identity of an object `a` maps to a composite `φ ≫ ψ` through an object `o` and back, then
a generalised inverse of an endomorphism of `X : o ⟶ a` whiskered with `φ` gives one of the
endomorphism, up to the endomorphism of `X` made from the composite.

* `HandleCalculus.exists_comp_comp_eq_of_factor`: this statement.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace HandleCalculus

variable {B : Type u} [Bicategory.{w, v} B] {o a : B}

/-- A generalised inverse of `R ▷ φ` and a map `p` of `𝟙 a` into `φ ≫ ψ` with a map `s` back give
an endomorphism `S` with `R ≫ S ≫ R` equal to `R` followed by the action of `p ≫ s`. -/
theorem exists_comp_comp_eq_of_factor {X : o ⟶ a} (R : X ⟶ X) (φ : a ⟶ o) (ψ : o ⟶ a)
    (p : 𝟙 a ⟶ φ ≫ ψ) (s : φ ≫ ψ ⟶ 𝟙 a) (y : X ≫ φ ⟶ X ≫ φ)
    (hy : R ▷ φ ≫ y ≫ R ▷ φ = R ▷ φ) :
    ∃ S : X ⟶ X, R ≫ S ≫ R = R ≫ (ρ_ X).inv ≫ X ◁ (p ≫ s) ≫ (ρ_ X).hom := by
  obtain ⟨l, hl'⟩ : ∃ l : X ⟶ (X ≫ φ) ≫ ψ, l = (ρ_ X).inv ≫ X ◁ p ≫ (α_ X φ ψ).inv :=
    ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r : (X ≫ φ) ≫ ψ ⟶ X, r = (α_ X φ ψ).hom ≫ X ◁ s ≫ (ρ_ X).hom := ⟨_, rfl⟩
  have hl : R ≫ l = l ≫ (R ▷ φ) ▷ ψ := by
    simp only [hl', Category.assoc, ← associator_inv_naturality_left]
    rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  have hr : r ≫ R = (R ▷ φ) ▷ ψ ≫ r := by
    simp only [hr', Category.assoc, associator_naturality_left_assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  refine ⟨l ≫ y ▷ ψ ≫ r, ?_⟩
  simp only [Category.assoc, hr, reassoc_of% hl]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hy,
    ← reassoc_of% hl]
  simp [hl', hr']

end HandleCalculus
