import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EtalePoints
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The trace form of a commutative algebra

On a commutative algebra with a dual the trace of multiplication by an element is a linear form.
When the algebra has a central copairing that the product carries to the unit, this form and the
copairing are inverse to each other.

* `FurtherProofs.MultifusionClassification.Etale.traceForm`: the trace form.
* `FurtherProofs.MultifusionClassification.Etale.comp_traceForm`: it inverts the copairing.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

namespace FurtherProofs.MultifusionClassification.Etale


variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [BraidedCategory S]

/-- Straightening a loop. -/
theorem loop (X Y : S) [ExactPairing X Y] :
    (ρ_ X).inv ≫ X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫
      X ◁ ((β_ X Y).hom ≫ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X := by
  have h : (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom =
      (β_ X (X ⊗ Y)).hom ≫ (α_ X Y X).hom := by simp
  rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h,
    BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

variable (A A' : S) [MonObj A] [ExactPairing A A']

/-- The trace of multiplication by an element. -/
def traceForm : A ⟶ 𝟙_ S :=
  (ρ_ A).inv ≫ A ◁ η_ A A' ≫ (α_ A A A').inv ≫ μ ▷ A' ≫ (β_ A A').hom ≫ ε_ A A'

variable {A} [IsCommMonObj A] {e : 𝟙_ S ⟶ A ⊗ A}
  (hc : (λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A)
  (hd : e ≫ μ[A] = η[A])

include hc hd in
theorem comp_traceForm : e ≫ A ◁ traceForm A A' ≫ (ρ_ A).hom = η[A] := by
  let v := (β_ A A').hom ≫ ε_ A A'
  have h1 : e ≫ A ◁ traceForm A A' ≫ (ρ_ A).hom = η_ A A' ≫
      ((λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ A' ≫ (α_ A A A').hom ≫
        A ◁ v ≫ (ρ_ A).hom := by
    calc e ≫ A ◁ traceForm A A' ≫ (ρ_ A).hom = (ρ_ (𝟙_ S)).inv ≫ e ▷ 𝟙_ S ≫ (A ⊗ A) ◁ η_ A A' ≫
          (α_ A A (A ⊗ A')).hom ≫ A ◁ (α_ A A A').inv ≫ A ◁ μ ▷ A' ≫ A ◁ v ≫ (ρ_ A).hom := by
          simp only [traceForm, v]
          monoidal
      _ = _ := by
        rw [← whisker_exchange_assoc]
        monoidal
  have h2 : η_ A A' ≫ ((ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ A' ≫
      (α_ A A A').hom ≫ A ◁ v ≫ (ρ_ A).hom = e ≫ (β_ A A).hom ≫ μ[A] := by
    have h3 : (ρ_ A).inv ≫ A ◁ e = (λ_ A).inv ≫ e ▷ A ≫ (β_ (A ⊗ A) A).hom := by
      rw [BraidedCategory.braiding_naturality_left, leftUnitor_inv_braiding_assoc]
    have h4 : μ[A] ▷ A ▷ A' ≫ (α_ A A A').hom ≫ A ◁ v ≫ (ρ_ A).hom =
        (α_ (A ⊗ A) A A').hom ≫ (A ⊗ A) ◁ v ≫ (ρ_ (A ⊗ A)).hom ≫ μ := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    have h5 : (β_ A A).hom ▷ A ▷ A' ≫ (α_ (A ⊗ A) A A').hom ≫ (A ⊗ A) ◁ v ≫
        (ρ_ (A ⊗ A)).hom = (α_ (A ⊗ A) A A').hom ≫ (A ⊗ A) ◁ v ≫ (ρ_ (A ⊗ A)).hom ≫
          (β_ A A).hom := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    rw [reassoc_of% h3]
    simp only [comp_whiskerRight, Category.assoc]
    rw [h4, BraidedCategory.braiding_tensor_left_hom]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hom_inv_whiskerRight_assoc, reassoc_of% h5]
    have h6 : e = η_ A A' ≫ (λ_ A).inv ▷ A' ≫ e ▷ A ▷ A' ≫ (α_ A A A).hom ▷ A' ≫
        (A ◁ (β_ A A).hom) ▷ A' ≫ (α_ A A A).inv ▷ A' ≫ (α_ (A ⊗ A) A A').hom ≫ (A ⊗ A) ◁ v ≫
          (ρ_ (A ⊗ A)).hom := by
      calc e = e ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η_ A A' ≫ (α_ A A A').inv ≫ (β_ A A).hom ▷ A' ≫
            (α_ A A A').hom ≫ A ◁ v ≫ (ρ_ A).hom) := by rw [loop]; simp
        _ = (ρ_ (𝟙_ S)).inv ≫ e ▷ 𝟙_ S ≫ (A ⊗ A) ◁ η_ A A' ≫ (α_ A A (A ⊗ A')).hom ≫
            A ◁ ((α_ A A A').inv ≫ (β_ A A).hom ▷ A' ≫ (α_ A A A').hom ≫ A ◁ v ≫ (ρ_ A).hom) := by
          monoidal
        _ = _ := by
          rw [← whisker_exchange_assoc]
          monoidal
    conv_rhs => rw [h6]
    simp only [Category.assoc]
  rw [h1, hc, h2, IsCommMonObj.mul_comm, hd]

end FurtherProofs.MultifusionClassification.Etale
