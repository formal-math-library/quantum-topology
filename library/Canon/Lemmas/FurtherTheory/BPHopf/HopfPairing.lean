/-
The Hopf pairing inverse to a Hopf copairing.
-/
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# The Hopf pairing inverse to a Hopf copairing

A pairing that satisfies the zigzag identities with a multiplicative copairing is multiplicative in
both arguments: it turns the product into the coproduct.

## Main results

* `FurtherTheory.mul_pairing`, `FurtherTheory.pairing_mul`: the product in either argument.
* `FurtherTheory.one_pairing`, `FurtherTheory.pairing_one`: the unit in either argument.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [MonObj X] [ComonObj X]
  {w : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}

/-- The product in the first argument of the pairing. -/
theorem mul_pairing
    (h₁ : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X)
    (h₂ : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X)
    (hw : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
      (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    μ[X] ▷ X ≫ p = (α_ X X X).hom ≫
      X ◁ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ p := by
  symm
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ⊗≫
        X ◁ X ◁ Δ[X] ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        rw [h₁]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ▷ X ⊗≫ X ◁ X ◁ (X ◁ p ≫ Δ[X] ▷ 𝟙_ C) ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫
          X ◁ X ◁ X ◁ X ◁ p ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ▷ X ⊗≫ (X ⊗ X ⊗ X) ◁ w ▷ (X ⊗ X) ⊗≫
          ((X ⊗ X ⊗ X ⊗ X) ◁ (μ[X] ▷ X ≫ p) ≫ (X ◁ (α_ X X X).inv ≫ X ◁ p ▷ X) ▷ 𝟙_ C) ⊗≫ p := by
        rw [hw]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ w ▷ X ⊗≫ X ◁ ((X ⊗ X) ◁ w ≫ p ▷ (X ⊗ X)) ▷ (X ⊗ X) ⊗≫
          ((X ⊗ X) ◁ (μ[X] ▷ X ≫ p) ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ▷ X ⊗≫
          ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ▷ (X ⊗ X) ⊗≫
            μ[X] ▷ X ≫ p := by
        rw [whisker_exchange, whisker_exchange]
        monoidal
    _ = _ := by
        rw [h₂]
        monoidal

/-- The product in the second argument of the pairing. -/
theorem pairing_mul
    (h₁ : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X)
    (h₂ : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X)
    (hw : w ≫ X ◁ Δ[X] = w ≫ BPHopfObj.insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) :
    X ◁ μ[X] ≫ p = (α_ X X X).inv ≫
      (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ▷ X ≫ p := by
  symm
  calc _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ▷ (X ⊗ X) ⊗≫
        Δ[X] ▷ (X ⊗ X) ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        rw [h₂]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ (X ⊗ X) ⊗≫ (p ▷ X ≫ 𝟙_ C ◁ Δ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (w ≫ X ◁ Δ[X]) ▷ (X ⊗ X) ⊗≫ p ▷ (X ⊗ X ⊗ X ⊗ X) ⊗≫ X ◁ p ▷ X ⊗≫ p := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ w ▷ (X ⊗ X ⊗ X) ⊗≫
          ((X ◁ μ[X] ≫ p) ▷ (X ⊗ X ⊗ X ⊗ X) ≫ 𝟙_ C ◁ (X ◁ (α_ X X X).inv ≫ X ◁ p ▷ X)) ⊗≫ p := by
        rw [hw, BPHopfObj.insertCopairing]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (w ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ p) ▷ X ⊗≫
          ((X ◁ μ[X] ≫ p) ▷ (X ⊗ X) ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ▷ X ⊗≫
          (X ⊗ X) ◁ ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ⊗≫
            X ◁ μ[X] ≫ p := by
        rw [← whisker_exchange, ← whisker_exchange]
        monoidal
    _ = _ := by
        rw [h₁]
        monoidal

/-- The unit in the first argument of the pairing. -/
theorem one_pairing
    (h₁ : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X)
    (hw : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X]) : η[X] ▷ X ≫ p = (λ_ X).hom ≫ ε[X] := by
  calc _ = 𝟙 _ ⊗≫ w ▷ X ⊗≫ (ε[X] ▷ (X ⊗ X) ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by
        rw [← hw]
        monoidal
    _ = (λ_ X).hom ≫ ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ≫ ε[X] := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [h₁, Category.id_comp]

/-- The unit in the second argument of the pairing. -/
theorem pairing_one
    (h₂ : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X)
    (hw : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X]) : X ◁ η[X] ≫ p = (ρ_ X).hom ≫ ε[X] := by
  calc _ = 𝟙 _ ⊗≫ X ◁ w ⊗≫ ((X ⊗ X) ◁ ε[X] ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← hw]
        monoidal
    _ = (ρ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ ε[X] := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by rw [h₂, Category.id_comp]

end FurtherTheory
