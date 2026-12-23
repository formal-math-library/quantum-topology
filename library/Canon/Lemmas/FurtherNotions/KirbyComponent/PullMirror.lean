import Canon.Lemmas.FurtherNotions.KirbyComponent.PullSlide

/-!
# The band on the other side of a closed strand

A strand on the right of two parallels of a closed component is joined to the nearest parallel.
Seen from the left of the parallels this is the band on the left, conjugated by a crossing and a
curl of the parallels, which may be moved once around the component.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism which passes the pulled strand may be moved once around the closed component. -/
theorem pull_cyclic {L M P X X' Q : C} (f : L ⟶ (P ⊗ X) ⊗ Q) (g : (P ⊗ X) ⊗ Q ⟶ M)
    (η : 𝟙_ C ⟶ X ⊗ X') (e : X ⊗ X' ⟶ 𝟙_ C) (t : X ⟶ X) (ht : t ≫ Curl.curl η e = 𝟙 X)
    (k j : X ⟶ X) (j' : X' ⟶ X') (hj : η ≫ j ▷ X' = η ≫ X ◁ j')
    (hn : L ◁ j ≫ f ▷ X ≫ exchange P X Q ≫ g ▷ X =
      (f ▷ X ≫ exchange P X Q ≫ g ▷ X) ≫ M ◁ j) :
    f ≫ (P ◁ (k ≫ j)) ▷ Q ≫ g = f ≫ (P ◁ (j ≫ k)) ▷ Q ≫ g := by
  have h₁ := pull_closed_tensorHom f g η e (k ≫ t) j j' hj
  have h₂ := pull_closed_tensorHom f g η e (j ≫ k ≫ t) (𝟙 _) (𝟙 _) (by simp)
  have e₁ : (k ≫ t) ≫ Curl.curl η e ≫ j = k ≫ j := by
    rw [Category.assoc, reassoc_of% ht]
  have e₂ : (j ≫ k ≫ t) ≫ Curl.curl η e ≫ 𝟙 _ = j ≫ k := by
    simp only [Category.assoc, Category.comp_id, ht]
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [← h₁, ← h₂]
  generalize f ▷ X ≫ exchange P X Q ≫ g ▷ X = F at hn ⊢
  have h : ∀ G : L ⊗ X ⟶ M ⊗ X, L ◁ η ≫ (α_ L X X').inv ≫ (G ⊗ₘ j') =
      L ◁ η ≫ (α_ L X X').inv ≫ ((L ◁ j ≫ G) ⊗ₘ 𝟙 X') := fun G =>
    calc _ = L ◁ (η ≫ X ◁ j') ≫ (α_ L X X').inv ≫ G ▷ X' := by
          simp only [tensorHom_def']
          monoidal
      _ = _ := by
          rw [← hj]
          simp only [tensorHom_id]
          monoidal
  rw [reassoc_of% (h (F ≫ M ◁ (k ≫ t))), reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp]

section

variable {X : C} [ExactPairing X X]

/-- A strand that crosses the left end of a minimum from the left may cross its right end instead.
-/
theorem coevaluation_comp_braiding :
    X ◁ η_ X X ⊗≫ (β_ X X).hom ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X) =
      𝟙 (X ⊗ 𝟙_ C) ⊗≫ η_ X X ▷ X ⊗≫ X ◁ (β_ X X).inv := by
  have h := BraidedCategory.braiding_naturality_right X (η_ X X)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  symm
  calc _ = (((ρ_ X).hom ≫ (λ_ X).inv) ≫ η_ X X ▷ X) ⊗≫ X ◁ (β_ X X).inv := by monoidal
    _ = X ◁ η_ X X ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ (β_ X X).inv) := by
        rw [← h]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- A crossing slides around two nested minima. -/
theorem cupNest_comp_braiding :
    cupNest (η_ X X) (η_ X X) ≫ (β_ X X).hom ▷ (X ⊗ X) =
      cupNest (η_ X X) (η_ X X) ≫ (X ⊗ X) ◁ (β_ X X).hom := by
  have h₂ := coevaluation_comp_braiding_inv X (η_ X X)
  simp only [cupNest]
  calc _ = η_ X X ⊗≫ (X ◁ η_ X X ⊗≫ (β_ X X).hom ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X)) ▷ X ⊗≫
        𝟙 ((X ⊗ X) ⊗ X ⊗ X) := by monoidal
    _ = η_ X X ⊗≫ η_ X X ▷ (X ⊗ X) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫ 𝟙 ((X ⊗ X) ⊗ X ⊗ X) := by
        rw [coevaluation_comp_braiding]
        monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ η_ X X ≫ η_ X X ▷ (X ⊗ X)) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        𝟙 ((X ⊗ X) ⊗ X ⊗ X) := by monoidal
    _ = η_ X X ⊗≫ X ◁ (𝟙 X ⊗≫ X ◁ η_ X X ⊗≫ (β_ X X).inv ▷ X ⊗≫ 𝟙 (X ⊗ (X ⊗ X))) ⊗≫
        𝟙 ((X ⊗ X) ⊗ X ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [h₂]
        monoidal

end

omit [BraidedCategory C] in
/-- To commute with a morphism of the last strands does not depend on the brackets. -/
theorem whiskerLeft_comm_of_assoc {L M X A : C} (F : L ⊗ (X ⊗ A) ⟶ M ⊗ (X ⊗ A)) (j : A ⟶ A)
    (h : (L ⊗ X) ◁ j ≫ (α_ L X A).hom ≫ F ≫ (α_ M X A).inv =
      ((α_ L X A).hom ≫ F ≫ (α_ M X A).inv) ≫ (M ⊗ X) ◁ j) :
    L ◁ X ◁ j ≫ F = F ≫ M ◁ X ◁ j := by
  rw [← cancel_epi (α_ L X A).hom, ← cancel_mono (α_ M X A).inv]
  simpa using h

omit [BraidedCategory C] in
/-- A morphism between two composites, conjugated by an isomorphism. -/
theorem comp_conj_comp {L M P Q X Y : C} (f : L ⟶ (P ⊗ X) ⊗ Q) (g : (P ⊗ X) ⊗ Q ⟶ M) (b : X ≅ Y)
    (k : X ⟶ X) :
    (f ≫ (P ◁ b.hom) ▷ Q) ≫ (P ◁ (b.inv ≫ k ≫ b.hom)) ▷ Q ≫ (P ◁ b.inv) ▷ Q ≫ g =
      f ≫ (P ◁ k) ▷ Q ≫ g := by
  simp

omit [BraidedCategory C] in
/-- An isomorphism at some strands and its inverse above it cancel. -/
theorem comp_iso_comp {L M P Q X Y : C} (f : L ⟶ (P ⊗ X) ⊗ Q) (g : (P ⊗ X) ⊗ Q ⟶ M)
    (b : X ≅ Y) :
    (f ≫ (P ◁ b.hom) ▷ Q) ≫ (P ◁ b.inv) ▷ Q ≫ g = f ≫ g := by
  simp

omit [BraidedCategory C] in
/-- Inverses of morphisms which slide around a minimum slide around it. -/
theorem turn_inverse {A A' : C} (η : 𝟙_ C ⟶ A ⊗ A') {t k : A ⟶ A} {t' k' : A' ⟶ A'}
    (h : η ≫ t ▷ A' = η ≫ A ◁ t') (hk : t ≫ k = 𝟙 A) (hk' : t' ≫ k' = 𝟙 A') :
    η ≫ k ▷ A' = η ≫ A ◁ k' :=
  calc _ = η ≫ A ◁ (t' ≫ k') ≫ k ▷ A' := by
        rw [hk']
        simp
    _ = (η ≫ A ◁ t') ≫ k ▷ A' ≫ A ◁ k' := by
        rw [← whisker_exchange]
        simp
    _ = η ≫ (t ≫ k) ▷ A' ≫ A ◁ k' := by
        rw [← h]
        simp
    _ = _ := by
        rw [hk]
        simp

omit [BraidedCategory C] in
/-- A morphism on the inner bundle slides around nested minima. -/
theorem cupNest_comp_whiskerLeft {A A' B B' : C} (ηA : 𝟙_ C ⟶ A ⊗ A') (ηB : 𝟙_ C ⟶ B ⊗ B')
    (j : B ⟶ B) (j' : B' ⟶ B') (h : ηB ≫ j ▷ B' = ηB ≫ B ◁ j') :
    cupNest ηA ηB ≫ (A ◁ j) ▷ (B' ⊗ A') = cupNest ηA ηB ≫ (A ⊗ B) ◁ (j' ▷ A') := by
  simp only [cupNest]
  calc _ = ηA ⊗≫ A ◁ (ηB ≫ j ▷ B') ▷ A' ⊗≫ 𝟙 ((A ⊗ B) ⊗ B' ⊗ A') := by monoidal
    _ = _ := by
        rw [h]
        monoidal

/-- The morphism that takes the band on the left to the band on the right slides around two
nested minima. -/
theorem cupNest_comp_braiding_inv {X : C} [ExactPairing X X] {K : X ⟶ X}
    (hK : η_ X X ≫ K ▷ X = η_ X X ≫ X ◁ K) :
    cupNest (η_ X X) (η_ X X) ≫ ((β_ X X).inv ≫ X ◁ K) ▷ (X ⊗ X) =
      cupNest (η_ X X) (η_ X X) ≫ (X ⊗ X) ◁ (K ▷ X ≫ (β_ X X).inv) := by
  rw [comp_whiskerRight, reassoc_of% (turn_inverse _ (cupNest_comp_braiding (X := X))
    (β_ X X).hom_inv_id (β_ X X).hom_inv_id), whisker_exchange,
    reassoc_of% (cupNest_comp_whiskerLeft (η_ X X) (η_ X X) K K hK),
    MonoidalCategory.whiskerLeft_comp]

section

variable {X : C} [ExactPairing X X] (hX : Curl.curlRight X = Curl.curlLeft X)
include hX

/-- The last two of three strands joined, seen from the place where the last strand comes first. -/
theorem braiding_inv_comp_evaluation :
    (β_ (X ⊗ X) X).inv ≫ (α_ X X X).hom ≫ X ◁ ε_ X X ≫ (ρ_ X).hom =
      X ◁ (X ◁ Curl.curlRight X ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom := by
  have h := Curl.whiskerLeft_braiding_evaluation (X := X)
  have h' : (β_ X X).hom ≫ X ◁ Curl.curlRight X ≫ ε_ X X = ε_ X X := by
    rw [← Curl.curl_turn hX, Curl.braiding_curl_evaluation hX]
  rw [Iso.inv_comp_eq, BraidedCategory.braiding_tensor_left_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ X ◁ (β_ X X).hom ⊗≫ ((β_ X X).hom ▷ X ≫ (X ⊗ X) ◁ Curl.curlRight X) ⊗≫
        ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ X X).hom ≫ X ◁ Curl.curlRight X) ⊗≫
        ((β_ X X).hom ≫ (β_ X X).inv) ▷ X ⊗≫ X ◁ ε_ X X ⊗≫ 𝟙 X := by
        rw [h, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ X X).hom ≫ X ◁ Curl.curlRight X ≫ ε_ X X) ⊗≫ 𝟙 X := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = _ := by
        rw [h']
        monoidal

/-- A strand moves over a minimum to its other side, where the curl of one end is undone by `K`. -/
theorem coevaluation_comp_braiding_tensor {K : X ⟶ X} (hK : Curl.curlRight X ≫ K = 𝟙 X)
    (hK' : η_ X X ≫ K ▷ X = η_ X X ≫ X ◁ K) :
    (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom =
      (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).inv ≫ X ◁ K) := by
  have h : η_ X X ≫ (β_ X X).hom = η_ X X ≫ K ▷ X := by
    conv_rhs => rw [← Curl.coevaluation_braiding_curl hX]
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight, hK]
    simp
  rw [BraidedCategory.braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ X ◁ (η_ X X ≫ (β_ X X).hom) ⊗≫ (β_ X X).hom ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X) := by
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ X X ⊗≫ (X ◁ K ≫ (β_ X X).hom) ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X) := by
        rw [h]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X X ⊗≫ (β_ X X).hom ▷ X ⊗≫ 𝟙 (X ⊗ X ⊗ X)) ⊗≫ K ▷ (X ⊗ X) := by
        rw [BraidedCategory.braiding_naturality_right]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ (X ◁ (β_ X X).inv ≫ K ▷ (X ⊗ X)) := by
        rw [coevaluation_comp_braiding]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ≫ K ▷ X) ▷ X ⊗≫ X ◁ (β_ X X).inv := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ X ◁ (K ▷ X ≫ (β_ X X).inv) := by
        rw [hK']
        monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_inv_naturality_left]
        monoidal

/-- The band between the last two of three strands, seen from the place where the last strand
comes first. -/
theorem bandDual_conj {K : X ⟶ X} (hK : Curl.curlRight X ≫ K = 𝟙 X)
    (hK' : η_ X X ≫ K ▷ X = η_ X X ≫ X ◁ K) :
    (β_ (X ⊗ X) X).inv ≫ bandDual X ≫ (β_ (X ⊗ X) X).hom =
      X ◁ (X ◁ Curl.curlRight X ≫ (β_ X X).hom) ≫ band X ≫ X ◁ ((β_ X X).inv ≫ X ◁ K) := by
  calc _ = ((β_ (X ⊗ X) X).inv ≫ (α_ X X X).hom ≫ X ◁ ε_ X X ≫ (ρ_ X).hom) ≫
        (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom := by
        simp [bandDual]
    _ = _ := by
        rw [braiding_inv_comp_evaluation hX, coevaluation_comp_braiding_tensor hX hK hK']
        simp [band]

end

end FurtherNotions.KirbyComponent
