/-
Adjunctions from invertible zigzags, and zigzags tested by whiskering.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions from invertible zigzags

In a bicategory a unit and a counit whose two zigzags are invertible give an adjunction with the
same unit, the counit being corrected by the inverse of the first zigzag.

## Main results

* `FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag`: the correction.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The counit corrected by an endomorphism of the left adjoint. -/
def correctedCounit (φ : f ⟶ f) (ε : g ≫ f ⟶ 𝟙 b) : g ≫ f ⟶ 𝟙 b :=
  g ◁ φ ≫ ε

/-- Correcting the counit composes the left zigzag with the correction in front. -/
theorem leftZigzag_correctedCounit (η : 𝟙 a ⟶ f ≫ g) (φ : f ⟶ f) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η (correctedCounit φ ε) = 𝟙 a ◁ φ ≫ leftZigzag η ε := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ φ) ⊗≫ f ◁ ε := by
      dsimp only [leftZigzag, correctedCounit]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ φ ≫ η ▷ f) ⊗≫ f ◁ ε := by rw [whisker_exchange]
    _ = _ := by dsimp only [leftZigzag]; bicategory

/-- Two counits, one satisfying the left and the other the right triangle identity with the
same unit, are equal. -/
theorem counit_eq_of_triangles (η : 𝟙 a ⟶ f ≫ g) (ε ε' : g ≫ f ⟶ 𝟙 b)
    (hl : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv)
    (hr : rightZigzag η ε' = (ρ_ _).hom ≫ (λ_ _).inv) : ε' = ε := by
  calc ε' = 𝟙 _ ⊗≫ g ◁ leftZigzag η ε ⊗≫ ε' ⊗≫ 𝟙 _ := by rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ ((g ≫ f) ◁ ε ≫ ε' ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      dsimp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (ε' ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ rightZigzag η ε' ▷ f ⊗≫ ε ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]; bicategory
    _ = ε := by rw [hr]; bicategory

/-- **Invertible zigzags give an adjunction.** If both zigzags of a unit and a counit are
invertible, then `f` is left adjoint to `g`, with the same unit and with the counit corrected by
the inverse of the left zigzag. -/
theorem nonempty_adjunction_of_isIso_zigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (leftZigzag η ε)] [IsIso (rightZigzag η ε)] :
    ∃ adj : f ⊣ g, adj.unit = η := by
  -- the two zigzags as endomorphisms of `f` and of `g`
  let z : f ⟶ f := (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom
  have : IsIso z := by dsimp only [z]; infer_instance
  have hl : leftZigzag η (correctedCounit (inv z) ε) = (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [leftZigzag_correctedCounit]
    have : leftZigzag η ε = (λ_ f).hom ≫ z ≫ (ρ_ f).inv := by simp [z]
    rw [this, leftUnitor_naturality_assoc, IsIso.inv_hom_id_assoc]
  let z' : g ⟶ g := (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom
  have : IsIso z' := by dsimp only [z']; infer_instance
  have hr : rightZigzag η (inv z' ▷ f ≫ ε) = (ρ_ g).hom ≫ (λ_ g).inv := by
    have e : rightZigzag η (inv z' ▷ f ≫ ε) = inv z' ▷ 𝟙 a ≫ rightZigzag η ε := by
      calc _ = 𝟙 _ ⊗≫ (g ◁ η ≫ inv z' ▷ (f ≫ g)) ⊗≫ ε ▷ g := by
            dsimp only [rightZigzag]; bicategory
        _ = 𝟙 _ ⊗≫ (inv z' ▷ 𝟙 a ≫ g ◁ η) ⊗≫ ε ▷ g := by rw [← whisker_exchange]
        _ = _ := by dsimp only [rightZigzag]; bicategory
    have : rightZigzag η ε = (ρ_ g).hom ≫ z' ≫ (λ_ g).inv := by simp [z']
    rw [e, this, rightUnitor_naturality_assoc, IsIso.inv_hom_id_assoc]
  have heq := counit_eq_of_triangles η _ _ hl hr
  exact ⟨⟨η, correctedCounit (inv z) ε, hl, heq ▸ hr⟩, rfl⟩

end FusionFieldTheory.Dualizable
