/-
Strands of an algebra with both ends on the same object.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.FrobeniusPairing
import Canon.Lemmas.FurtherTheory.RTDefect.TensorModule

/-!
# Arcs

Let a separable Frobenius algebra and its opposite act on an object so that the two actions commute.
A strand of the algebra that is joined to the object at both ends, by one action after the other,
projects the morphisms to the object, and those from it, to the ones on which the two actions agree.

## Main results

* `FurtherNotions.RTDefect.comp_arc`, `FurtherNotions.RTDefect.arc_comp_eq_self`: morphisms from the object.
* `FurtherNotions.RTDefect.whiskerLeft_arc_comp`, `FurtherNotions.RTDefect.comp_arc_eq_self`: morphisms to
  the object.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj FurtherTheory.RTDefect

universe v u

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {A : B} [FrobeniusObj A] {X Y : B}

/-- A strand of an algebra with both ends joined to an object, first by `p` and then by `q`. -/
def arc (p q : A ⊗ X ⟶ X) : X ⟶ X :=
  (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ p ≫ q

variable {l r : A ⊗ X ⟶ X} (hl : IsAction ⟨A⟩ l)

include hl

/-- The arc does not change the morphisms from the object on which the two actions agree. -/
theorem arc_comp_eq_self (hA : Δ[A] ≫ μ[A] = 𝟙 A) {f : X ⟶ Y} (h : l ≫ f = r ≫ f) :
    arc l r ≫ f = f := by
  have hl₂ : A ◁ l ≫ l = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l := by rw [hl.2, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X ⊗≫ A ◁ l ≫ (r ≫ f) := by rw [arc]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X ⊗≫ (A ◁ l ≫ l) ≫ f := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A] ≫ μ[A]) ▷ X ≫ l ≫ f := by rw [hl₂]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ▷ X ≫ l) ≫ f := by rw [hA]; monoidal
    _ = _ := by rw [hl.1]; monoidal

/-- The arc does not change the morphisms to the object on which the two actions agree. -/
theorem comp_arc_eq_self (hA : Δ[A] ≫ μ[A] = 𝟙 A) {f : Y ⟶ X} (h : A ◁ f ≫ l = A ◁ f ≫ r) :
    f ≫ arc r l = f := by
  have hl₂ : A ◁ l ≫ l = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l := by rw [hl.2, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ f ≫ (η[A] ≫ Δ[A]) ▷ X) ⊗≫ A ◁ r ≫ l := by rw [arc]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ Y ⊗≫ A ◁ (A ◁ f ≫ r) ≫ l := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ Y ⊗≫ A ◁ A ◁ f ⊗≫ (A ◁ l ≫ l) := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ Y ⊗≫ ((A ⊗ A) ◁ f ≫ μ[A] ▷ X) ≫ l := by rw [hl₂]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A] ≫ μ[A]) ▷ Y ⊗≫ A ◁ f ≫ l := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ▷ Y ≫ A ◁ f) ≫ l := by rw [hA]; monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ (η[A] ▷ X ≫ l) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hl.1]; monoidal

variable [BraidedCategory B] (hr : IsAction (Mon.braidedOpposite ⟨A⟩) r)

include hr

/-- After the arc the two actions agree. -/
theorem whiskerLeft_arc_comp (h : BraidCommute l r) : A ◁ arc r l ≫ l = A ◁ arc r l ≫ r := by
  have hl₂ : A ◁ l ≫ l = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l := by rw [hl.2, Iso.inv_hom_id_assoc]
  have hr₂ : A ◁ r ≫ r = (α_ A A X).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ X ≫ r := by
    have := hr.2
    rw [← Iso.inv_comp_eq] at this
    exact this.symm
  rw [BraidCommute] at h
  trans Δ[A] ▷ X ≫ (α_ A A X).hom ≫ A ◁ r ≫ l
  · calc _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ X ⊗≫ A ◁ A ◁ r ⊗≫ (A ◁ l ≫ l) := by rw [arc]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ X ⊗≫ ((A ⊗ A) ◁ r ≫ μ[A] ▷ X) ≫ l := by
        rw [hl₂]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ X ⊗≫ A ◁ r ≫ l := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [copairing_mul_left]; monoidal
  · symm
    calc _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ X ⊗≫ A ◁ A ◁ r ⊗≫ (A ◁ l ≫ r) := by rw [arc]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ X ⊗≫ ((A ⊗ A) ◁ r ≫ (β_ A A).hom ▷ X) ⊗≫ A ◁ r ≫ l := by
        rw [h]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ▷ X ⊗≫ (β_ A A).hom ▷ (A ⊗ X) ⊗≫ A ◁ (A ◁ r ≫ r) ≫ l := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ ((β_ A A).hom ≫ μ[A])) ▷ X ⊗≫ A ◁ r ≫ l := by rw [hr₂]; monoidal
      _ = _ := by rw [← copairing_slide, copairing_mul_left]; monoidal

/-- Before the arc the two actions agree. -/
theorem comp_arc (h : BraidCommute r l) : l ≫ arc l r = r ≫ arc l r := by
  have hl₂ : A ◁ l ≫ l = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l := by rw [hl.2, Iso.inv_hom_id_assoc]
  have hr₂ : A ◁ r ≫ r = (α_ A A X).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ X ≫ r := by
    have := hr.2
    rw [← Iso.inv_comp_eq] at this
    exact this.symm
  have hc : (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
      ((β_ A A).hom ≫ μ[A]) ▷ A = (λ_ A).hom ≫ Δ[A] := by
    have h := BraidedCategory.braiding_naturality_left (η[A] ≫ Δ[A]) A
    rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    have h' := congrArg (· ≫ (α_ A A A).inv ≫ μ[A] ▷ A) h
    simp only [Category.assoc, Iso.hom_inv_id_assoc, copairing_mul_left] at h'
    simpa using h'
  rw [BraidCommute] at h
  trans Δ[A] ▷ X ≫ (α_ A A X).hom ≫ A ◁ l ≫ r
  · calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ l ≫ (η[A] ≫ Δ[A]) ▷ X) ⊗≫ A ◁ l ≫ r := by
          rw [arc]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ X) ⊗≫ A ◁ (A ◁ l ≫ l) ≫ r := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ X ⊗≫ A ◁ l ≫ r := by
        rw [hl₂]; monoidal
      _ = _ := by rw [copairing_mul_right]; monoidal
  · symm
    calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ r ≫ (η[A] ≫ Δ[A]) ▷ X) ⊗≫ A ◁ l ≫ r := by
          rw [arc]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ X) ⊗≫ A ◁ (A ◁ r ≫ l) ≫ r := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ X) ⊗≫ A ◁ (β_ A A).hom ▷ X ⊗≫ A ◁ A ◁ l ⊗≫
          (A ◁ r ≫ r) := by
        rw [h]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ X) ⊗≫ A ◁ (β_ A A).hom ▷ X ⊗≫ ((A ⊗ A) ◁ l ≫
          ((β_ A A).hom ≫ μ[A]) ▷ X) ≫ r := by
        rw [hr₂]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
          ((β_ A A).hom ≫ μ[A]) ▷ A) ▷ X ⊗≫ A ◁ l ≫ r := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [hc]; monoidal

end FurtherNotions.RTDefect
