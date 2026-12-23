import Canon.Lemmas.CategoryTheory.Monoidal.Curl

/-!
# A strand pulled to the right edge

Cut a strand of `X` between two morphisms, let its lower end run to the right edge in front of
the objects there and let a new strand run back. Closing the strand at the right edge gives the
two morphisms with a curl of `X` between them.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The last factor `X` and the factor `X` before `Q` change places, both passing `Q` on the same
side. -/
def exchange (P X Q : C) : ((P ⊗ X) ⊗ Q) ⊗ X ⟶ ((P ⊗ X) ⊗ Q) ⊗ X :=
  𝟙 _ ⊗≫ P ◁ (β_ X (Q ⊗ X)).hom ⊗≫ P ◁ (β_ X Q).inv ▷ X ⊗≫ 𝟙 _

/-- The exchange of two strands `X`: both cross `Q`, and they cross each other in between. -/
theorem exchange_eq (P X Q : C) :
    exchange P X Q = 𝟙 _ ⊗≫ P ◁ X ◁ (β_ X Q).inv ⊗≫ P ◁ (β_ X X).hom ▷ Q ⊗≫
      P ◁ X ◁ (β_ X Q).hom ⊗≫ 𝟙 _ := by
  have h := BraidedCategory.braiding_naturality_right X (β_ X Q).inv
  rw [BraidedCategory.braiding_tensor_right_hom X X Q] at h
  calc _ = 𝟙 _ ⊗≫ P ◁ ((β_ X (Q ⊗ X)).hom ≫ (β_ X Q).inv ▷ X) ⊗≫ 𝟙 _ := by
        simp only [exchange]
        monoidal
    _ = _ := by
        rw [← h]
        monoidal

/-- A minimum behind `Q` is a minimum before `Q` the second end of which passes `Q`. -/
theorem coevaluation_comp_braiding_inv {X X' : C} (Q : C) (η : 𝟙_ C ⟶ X ⊗ X') :
    𝟙 Q ⊗≫ Q ◁ η ⊗≫ (β_ X Q).inv ▷ X' ⊗≫ 𝟙 (X ⊗ (Q ⊗ X')) =
      𝟙 Q ⊗≫ η ▷ Q ⊗≫ X ◁ (β_ X' Q).hom := by
  have h := BraidedCategory.braiding_naturality_left η Q
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  calc _ = 𝟙 Q ⊗≫ (((λ_ Q).hom ≫ (ρ_ Q).inv) ≫ Q ◁ η) ⊗≫ (β_ X Q).inv ▷ X' ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 Q ⊗≫ η ▷ Q ⊗≫ X ◁ (β_ X' Q).hom ⊗≫ ((β_ X Q).hom ≫ (β_ X Q).inv) ▷ X' ⊗≫ 𝟙 _ := by
        rw [← h]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- A maximum behind `Q` is a maximum before `Q` the second end of which comes back past `Q`. -/
theorem braiding_comp_evaluation {X X' : C} (Q : C) (e : X ⊗ X' ⟶ 𝟙_ C) :
    𝟙 (X ⊗ (Q ⊗ X')) ⊗≫ (β_ X Q).hom ▷ X' ⊗≫ Q ◁ e ⊗≫ 𝟙 Q =
      X ◁ (β_ X' Q).inv ⊗≫ e ▷ Q ⊗≫ 𝟙 Q := by
  have h := BraidedCategory.braiding_naturality_left e Q
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  symm
  calc _ = X ◁ (β_ X' Q).inv ⊗≫ (e ▷ Q ≫ (λ_ Q).hom ≫ (ρ_ Q).inv) ⊗≫ 𝟙 Q := by monoidal
    _ = X ◁ ((β_ X' Q).inv ≫ (β_ X' Q).hom) ⊗≫ (β_ X Q).hom ▷ X' ⊗≫ Q ◁ e ⊗≫ 𝟙 Q := by
        rw [h]
        monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        monoidal

/-- A strand cut, pulled to the right edge and closed there is the strand with a curl. -/
theorem exchange_closed {X X' : C} (P Q : C) (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) :
    𝟙 _ ⊗≫ ((P ⊗ X) ⊗ Q) ◁ η ⊗≫ exchange P X Q ▷ X' ⊗≫ ((P ⊗ X) ⊗ Q) ◁ e ⊗≫ 𝟙 _ =
      (P ◁ Curl.curl η e) ▷ Q := by
  calc _ = 𝟙 _ ⊗≫ P ◁ X ◁ (𝟙 Q ⊗≫ Q ◁ η ⊗≫ (β_ X Q).inv ▷ X' ⊗≫ 𝟙 (X ⊗ (Q ⊗ X'))) ⊗≫
        P ◁ (β_ X X).hom ▷ (Q ⊗ X') ⊗≫
        P ◁ X ◁ (𝟙 (X ⊗ (Q ⊗ X')) ⊗≫ (β_ X Q).hom ▷ X' ⊗≫ Q ◁ e ⊗≫ 𝟙 Q) ⊗≫ 𝟙 _ := by
        rw [exchange_eq]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ X ◁ η ▷ Q ⊗≫ P ◁ ((X ⊗ X) ◁ (β_ X' Q).hom ≫ (β_ X X).hom ▷ (Q ⊗ X')) ⊗≫
        P ◁ X ◁ (X ◁ (β_ X' Q).inv ⊗≫ e ▷ Q ⊗≫ 𝟙 Q) ⊗≫ 𝟙 _ := by
        rw [coevaluation_comp_braiding_inv, braiding_comp_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ X ◁ η ▷ Q ⊗≫ P ◁ (β_ X X).hom ▷ (X' ⊗ Q) ⊗≫
        P ◁ X ◁ X ◁ ((β_ X' Q).hom ≫ (β_ X' Q).inv) ⊗≫ P ◁ X ◁ e ▷ Q ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        simp only [Curl.curl]
        monoidal

/-- The closure of a strand which was cut between two morphisms and pulled to the right edge. -/
theorem pull_closed {L M P X X' Q : C} (f : L ⟶ (P ⊗ X) ⊗ Q) (g : (P ⊗ X) ⊗ Q ⟶ M)
    (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) :
    𝟙 L ⊗≫ L ◁ η ⊗≫ (f ▷ X ≫ exchange P X Q ≫ g ▷ X) ▷ X' ⊗≫ M ◁ e ⊗≫ 𝟙 M =
      f ≫ (P ◁ Curl.curl η e) ▷ Q ≫ g := by
  calc _ = 𝟙 L ⊗≫ (L ◁ η ≫ f ▷ (X ⊗ X')) ⊗≫ exchange P X Q ▷ X' ⊗≫
        (g ▷ (X ⊗ X') ≫ M ◁ e) ⊗≫ 𝟙 M := by monoidal
    _ = f ⊗≫ (𝟙 ((P ⊗ X) ⊗ Q) ⊗≫ ((P ⊗ X) ⊗ Q) ◁ η ⊗≫ exchange P X Q ▷ X' ⊗≫
        ((P ⊗ X) ⊗ Q) ◁ e ⊗≫ 𝟙 ((P ⊗ X) ⊗ Q)) ⊗≫ g := by
        rw [whisker_exchange, ← whisker_exchange g e]
        monoidal
    _ = _ := by
        rw [exchange_closed]
        monoidal

/-- Morphisms on the two ends of the maximum of a curl slide to the ends of the curl. -/
theorem curl_tensorHom_comp {X X' : C} (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) (h r : X ⟶ X)
    (r' : X' ⟶ X') (hr : η ≫ r ▷ X' = η ≫ X ◁ r') :
    Curl.curl η ((h ⊗ₘ r') ≫ e) = h ≫ Curl.curl η e ≫ r := by
  simp only [Curl.curl, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ X ◁ η ⊗≫ ((β_ X X).hom ≫ X ◁ h) ▷ X' ⊗≫ X ◁ (X ◁ r' ≫ e) ⊗≫ 𝟙 X := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η ≫ h ▷ (X ⊗ X')) ⊗≫ ((β_ X X).hom ▷ X' ≫ (X ⊗ X) ◁ r') ⊗≫
        X ◁ e ⊗≫ 𝟙 X := by
        rw [← BraidedCategory.braiding_naturality_left]
        monoidal
    _ = h ⊗≫ X ◁ (η ≫ X ◁ r') ⊗≫ (β_ X X).hom ▷ X' ⊗≫ X ◁ e ⊗≫ 𝟙 X := by
        rw [whisker_exchange h η, ← whisker_exchange (β_ X X).hom r']
        monoidal
    _ = h ⊗≫ X ◁ η ⊗≫ (X ◁ r ≫ (β_ X X).hom) ▷ X' ⊗≫ X ◁ e ⊗≫ 𝟙 X := by
        rw [← hr]
        monoidal
    _ = h ⊗≫ X ◁ η ⊗≫ (β_ X X).hom ▷ X' ⊗≫ (r ▷ (X ⊗ X') ≫ X ◁ e) ⊗≫ 𝟙 X := by
        rw [BraidedCategory.braiding_naturality_right]
        monoidal
    _ = _ := by
        rw [← whisker_exchange r e]
        monoidal

/-- The closure of a pulled strand with further morphisms on its two sides. -/
theorem pull_closed_tensorHom {L M P X X' Q : C} (f : L ⟶ (P ⊗ X) ⊗ Q) (g : (P ⊗ X) ⊗ Q ⟶ M)
    (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) (h r : X ⟶ X) (r' : X' ⟶ X')
    (hr : η ≫ r ▷ X' = η ≫ X ◁ r') :
    (ρ_ L).inv ≫ L ◁ η ≫ (α_ L X X').inv ≫
        (((f ▷ X ≫ exchange P X Q ≫ g ▷ X) ≫ M ◁ h) ⊗ₘ r') ≫
        (α_ M X X').hom ≫ M ◁ e ≫ (ρ_ M).hom =
      f ≫ (P ◁ (h ≫ Curl.curl η e ≫ r)) ▷ Q ≫ g := by
  rw [← curl_tensorHom_comp η e h r r' hr, ← pull_closed]
  simp only [tensorHom_def]
  monoidal

/-- Cutting and pulling the empty object changes nothing. -/
theorem pull_unit {L M P Q : C} (f : L ⟶ (P ⊗ 𝟙_ C) ⊗ Q) (g : (P ⊗ 𝟙_ C) ⊗ Q ⟶ M) :
    (ρ_ L).inv ≫ (f ▷ 𝟙_ C ≫ exchange P (𝟙_ C) Q ≫ g ▷ 𝟙_ C) ≫ (ρ_ M).hom = f ≫ g := by
  have h := pull_closed f g (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom
  rw [Curl.curl_unit, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp] at h
  rw [← h]
  monoidal

end FurtherNotions.KirbyComponent
