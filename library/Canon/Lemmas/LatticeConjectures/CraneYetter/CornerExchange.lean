import Canon.Lemmas.LatticeConjectures.CraneYetter.VertexShapes

/-!
# Corners between the legs of an open vertex

The exchange at a corner between the legs, beside the cups of the four words that a corner and
the root leave below, is the vertex of the local model: a strand that meets the corner from the
first leg goes round the first object, one that meets it from the second leg turns there.

## Main results

* `LatticeConjectures.Modular.corner_shapeFirst`, `corner_shapeSecond`, `corner_shapeArcSecond`,
  `corner_shapeArcFirst`: the exchange after the cups of the four shapes.
* `LatticeConjectures.Modular.cornerExchange_naturality`: the legs may be changed before or after.
-/

open CategoryTheory MonoidalCategory LatticeConjectures.LocalModel

universe v u

namespace LatticeConjectures.Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {P Q Q' X Z₀ Z₁ A A' k k' W W' S a b : C}

/-- The exchange at a corner, one crossing after another. -/
theorem cornerExchange_eq (κ : k ⊗ k' ⟶ 𝟙_ C) (A W a b : C) :
    cornerExchange κ A W a b =
      𝟙 _ ⊗≫ (A ⊗ k ⊗ W) ◁ (β_ k' a).hom ▷ b ⊗≫
        (A ⊗ k) ◁ (β_ a W).inv ▷ (k' ⊗ b) ⊗≫ A ◁ (β_ a k).inv ▷ (W ⊗ k' ⊗ b) ⊗≫
          (A ⊗ a ⊗ k) ◁ (β_ k' W).inv ▷ b ⊗≫ (A ⊗ a) ◁ κ ▷ (W ⊗ b) ⊗≫ 𝟙 _ := by
  simp only [cornerExchange, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- The legs of a corner may be changed before or after the exchange. -/
theorem cornerExchange_naturality (κ : k ⊗ k' ⟶ 𝟙_ C) (f : A ⟶ A') (g : W ⟶ W') (a b : C) :
    ((f ⊗ₘ (k ◁ g)) ⊗ₘ 𝟙 k') ▷ (a ⊗ b) ≫ cornerExchange κ A' W' a b =
      cornerExchange κ A W a b ≫ ((f ▷ a) ⊗ₘ (g ▷ b)) := by
  rw [cornerExchange_eq, cornerExchange_eq, tensorHom_id, tensorHom_def f (k ◁ g)]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (k ⊗ W ⊗ k' ⊗ a ⊗ b) ⊗≫
        A' ◁ k ◁ g ▷ (k' ⊗ a ⊗ b) ⊗≫
        A' ◁ k ◁ (W' ◁ (β_ k' a).hom ⊗≫ (β_ a W').inv ▷ k') ▷ b ⊗≫
        A' ◁ ((β_ a k).inv ▷ (W' ⊗ k') ≫ (a ⊗ k) ◁ (β_ k' W').inv) ▷ b ⊗≫
          (A' ⊗ a) ◁ κ ▷ (W' ⊗ b) ⊗≫ 𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (k ⊗ W ⊗ k' ⊗ a ⊗ b) ⊗≫
        A' ◁ k ◁ (g ▷ (k' ⊗ a) ≫ W' ◁ (β_ k' a).hom) ▷ b ⊗≫
        A' ◁ k ◁ (β_ (a ⊗ k') W').inv ▷ b ⊗≫
        A' ◁ ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ (W' ⊗ b) ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (k ⊗ W ⊗ k' ⊗ a ⊗ b) ⊗≫ A' ◁ k ◁ W ◁ (β_ k' a).hom ▷ b ⊗≫
        A' ◁ k ◁ (g ▷ (a ⊗ k') ≫ (β_ (a ⊗ k') W').inv) ▷ b ⊗≫
        A' ◁ ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ (W' ⊗ b) ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (k ⊗ W ⊗ k' ⊗ a ⊗ b) ⊗≫ A' ◁ k ◁ W ◁ (β_ k' a).hom ▷ b ⊗≫
        A' ◁ k ◁ (β_ (a ⊗ k') W).inv ▷ b ⊗≫
        A' ◁ (((k ⊗ a) ⊗ k') ◁ g ≫ ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ W') ▷ b ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (k ⊗ W ⊗ k' ⊗ a ⊗ b) ⊗≫ A' ◁ k ◁ W ◁ (β_ k' a).hom ▷ b ⊗≫
        A' ◁ k ◁ (β_ (a ⊗ k') W).inv ▷ b ⊗≫
        A' ◁ ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ (W ⊗ b) ⊗≫
        (A' ⊗ a) ◁ g ▷ b ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ ((k ⊗ W) ⊗ k' ⊗ a ⊗ b) ⊗≫
        A' ◁ (k ◁ W ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ (a ⊗ k') W).inv ⊗≫
          ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ W ⊗≫ 𝟙 (a ⊗ W)) ▷ b ⊗≫
        (A' ⊗ a) ◁ g ▷ b ⊗≫ 𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ ((k ⊗ W ⊗ k' ⊗ a) ⊗ b) ≫
        A' ◁ (k ◁ W ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ (a ⊗ k') W).inv ⊗≫
          ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ W ⊗≫ 𝟙 (a ⊗ W)) ▷ b) ⊗≫
        (A' ⊗ a) ◁ g ▷ b ⊗≫ 𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (k ◁ W ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ (a ⊗ k') W).inv ⊗≫
          ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ W ⊗≫ 𝟙 (a ⊗ W)) ▷ b ⊗≫
        f ▷ (a ⊗ W ⊗ b) ⊗≫ (A' ⊗ a) ◁ g ▷ b ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ k ⊗ W) ◁ (β_ k' a).hom ▷ b ⊗≫ (A ⊗ k) ◁ (β_ a W).inv ▷ (k' ⊗ b) ⊗≫
        A ◁ ((k ⊗ a) ◁ (β_ k' W).inv ≫ (β_ a k).inv ▷ (k' ⊗ W)) ▷ b ⊗≫
        (A ⊗ a) ◁ κ ▷ (W ⊗ b) ⊗≫ f ▷ (a ⊗ W ⊗ b) ⊗≫ (A' ⊗ a) ◁ g ▷ b ⊗≫
          𝟙 ((A' ⊗ a) ⊗ (W' ⊗ b)) := by
      rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = _ := by rw [whisker_exchange, tensorHom_def (f ▷ a) (g ▷ b)]; monoidal

/-- A cup passes an object. -/
theorem cup_comp_braiding_inv (η : 𝟙_ C ⟶ k ⊗ P) :
    η ▷ a ⊗≫ k ◁ (β_ a P).inv ⊗≫ (β_ a k).inv ▷ P =
      𝟙 (𝟙_ C ⊗ a) ⊗≫ a ◁ η ⊗≫ 𝟙 _ := by
  calc
    _ = (η ▷ a ≫ (β_ a (k ⊗ P)).inv) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal

/-- The strands of a corner are crossed before the corner turns. -/
theorem corner_double (κ : k ⊗ k' ⟶ 𝟙_ C) :
    (k ⊗ W) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a W).inv ▷ k' ⊗≫ (β_ a k).inv ▷ (W ⊗ k') ⊗≫
        (a ⊗ k) ◁ (β_ k' W).inv ⊗≫ a ◁ κ ▷ W =
      𝟙 ((k ⊗ W) ⊗ k' ⊗ a) ⊗≫
        k ◁ ((β_ (k' ⊗ a) W).inv ≫ ((β_ k' a).hom ≫ (β_ a k').hom) ▷ W) ⊗≫
          κ ▷ (a ⊗ W) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ k ◁ (W ◁ (β_ k' a).hom ≫ (α_ W a k').inv ≫ (β_ a W).inv ▷ k') ⊗≫
        ((β_ a k).inv ▷ (W ⊗ k') ≫ (a ⊗ k) ◁ (β_ k' W).inv) ⊗≫ a ◁ κ ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ k ◁ ((W ◁ (β_ k' a).hom) ≫ (β_ (a ⊗ k') W).inv) ⊗≫
        ((β_ a k).inv ▷ k' ⊗≫ a ◁ κ) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ k ◁ ((β_ (k' ⊗ a) W).inv ≫ (β_ k' a).hom ▷ W) ⊗≫
        ((α_ k a k').inv ≫ (β_ a k).inv ▷ k' ≫ (α_ a k k').hom ≫ a ◁ κ ≫ (ρ_ a).hom) ▷ W ⊗≫
          𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = _ := by rw [← Pivotal.whiskerLeft_braiding_comp_cap]; monoidal

/-- A strand that turns round the corner. -/
theorem corner_turn (η : 𝟙_ C ⟶ k ⊗ P) (κ : k ⊗ k' ⟶ 𝟙_ C) :
    ((λ_ S).inv ≫ η ▷ S) ▷ (k' ⊗ a) ⊗≫ (k ⊗ (P ⊗ S)) ◁ (β_ k' a).hom ⊗≫
        k ◁ (β_ a (P ⊗ S)).inv ▷ k' ⊗≫ (β_ a k).inv ▷ ((P ⊗ S) ⊗ k') ⊗≫
          (a ⊗ k) ◁ (β_ k' (P ⊗ S)).inv ⊗≫ a ◁ κ ▷ (P ⊗ S) =
      𝟙 (S ⊗ k' ⊗ a) ⊗≫ S ◁ (β_ k' a).hom ⊗≫ (β_ (a ⊗ k') S).inv ⊗≫
        a ◁ ((ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ P ≫ (λ_ P).hom) ▷ S ⊗≫ 𝟙 _ := by
  have hg : η ▷ k' ⊗≫ k ◁ (β_ k' P).inv ⊗≫ κ ▷ P =
      𝟙 (𝟙_ C ⊗ k') ⊗≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ P ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.braiding_naturality_right k' η
    rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at h
    have h' : η ▷ k' ⊗≫ k ◁ (β_ k' P).inv =
        𝟙 (𝟙_ C ⊗ k') ⊗≫ k' ◁ η ⊗≫ (β_ k' k).hom ▷ P ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ (((ρ_ k').hom ≫ (λ_ k').inv) ≫ η ▷ k') ⊗≫ k ◁ (β_ k' P).inv := by monoidal
        _ = 𝟙 _ ⊗≫ k' ◁ η ⊗≫ (β_ k' k).hom ▷ P ⊗≫
            k ◁ ((β_ k' P).hom ≫ (β_ k' P).inv) ⊗≫ 𝟙 _ := by
          rw [← h]; monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal
    calc
      _ = (η ▷ k' ⊗≫ k ◁ (β_ k' P).inv) ⊗≫ κ ▷ P := by monoidal
      _ = _ := by rw [h']; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ (S ⊗ k' ⊗ a) ≫ (k ⊗ P) ◁ S ◁ (β_ k' a).hom) ⊗≫
        (k ⊗ P) ◁ (β_ a S).inv ▷ k' ⊗≫ k ◁ (β_ a P).inv ▷ (S ⊗ k') ⊗≫
          (β_ a k).inv ▷ (P ⊗ S ⊗ k') ⊗≫ (a ⊗ k ⊗ P) ◁ (β_ k' S).inv ⊗≫
            (a ⊗ k) ◁ (β_ k' P).inv ▷ S ⊗≫ a ◁ κ ▷ (P ⊗ S) := by
      simp only [BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ k' a).hom ⊗≫
        (η ▷ (S ⊗ a) ≫ (k ⊗ P) ◁ (β_ a S).inv) ▷ k' ⊗≫ k ◁ (β_ a P).inv ▷ (S ⊗ k') ⊗≫
          (β_ a k).inv ▷ (P ⊗ S ⊗ k') ⊗≫ (a ⊗ k ⊗ P) ◁ (β_ k' S).inv ⊗≫
            (a ⊗ k) ◁ (β_ k' P).inv ▷ S ⊗≫ a ◁ κ ▷ (P ⊗ S) := by
      rw [← whisker_exchange η (S ◁ (β_ k' a).hom)]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ k' a).hom ⊗≫ (β_ a S).inv ▷ k' ⊗≫
        (η ▷ a ⊗≫ k ◁ (β_ a P).inv ⊗≫ (β_ a k).inv ▷ P) ▷ (S ⊗ k') ⊗≫
          (a ⊗ k ⊗ P) ◁ (β_ k' S).inv ⊗≫
            (a ⊗ k) ◁ (β_ k' P).inv ▷ S ⊗≫ a ◁ κ ▷ (P ⊗ S) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ k' a).hom ⊗≫ (β_ a S).inv ▷ k' ⊗≫
        a ◁ (η ▷ (S ⊗ k') ≫ (k ⊗ P) ◁ (β_ k' S).inv) ⊗≫
          (a ⊗ k) ◁ (β_ k' P).inv ▷ S ⊗≫ a ◁ κ ▷ (P ⊗ S) := by
      rw [cup_comp_braiding_inv]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ (β_ k' a).hom ⊗≫ (β_ a S).inv ▷ k' ⊗≫ a ◁ (β_ k' S).inv ⊗≫
        a ◁ (η ▷ k' ⊗≫ k ◁ (β_ k' P).inv ⊗≫ κ ▷ P) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hg, BraidedCategory.braiding_tensor_left_inv]; monoidal

/-- The vertex of a strand to the first leg and a strand there round the corner. -/
theorem corner_shapeFirst (s : Z₀ ⟶ P) (η : 𝟙_ C ⟶ Q ⊗ k) (t : Z₁ ⟶ k')
    (κ : k ⊗ k' ⟶ 𝟙_ C) (g : Z₁ ⟶ Q)
    (hg : (λ_ Z₁).inv ≫ η ▷ Z₁ ⊗≫ Q ◁ (k ◁ t ≫ κ) ≫ (ρ_ Q).hom = g) (a b : C) :
    ((s ⊗≫ P ◁ η ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (k ⊗ 𝟙_ C))) ⊗ₘ t) ▷ (a ⊗ b) ≫
        cornerExchange κ _ _ a b =
      (s ⊗ₘ g) ▷ (a ⊗ b) ≫
        (𝟙 _ ⊗≫ P ◁ ((β_ Q a).hom ≫ (β_ a Q).hom) ▷ b ⊗≫ 𝟙 _) := by
  rw [cornerExchange_eq]
  have hd : (k ⊗ 𝟙_ C) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (𝟙_ C)).inv ▷ k' ⊗≫
      (β_ a k).inv ▷ (𝟙_ C ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (𝟙_ C)).inv ⊗≫ a ◁ κ ▷ 𝟙_ C =
      𝟙 _ ⊗≫ k ◁ ((β_ (k' ⊗ a) (𝟙_ C)).inv ≫ ((β_ k' a).hom ≫ (β_ a k').hom) ▷ 𝟙_ C) ⊗≫
        κ ▷ (a ⊗ 𝟙_ C) ⊗≫ 𝟙 _ := by
    refine (Eq.trans ?_ (corner_double (W := 𝟙_ C) (a := a) κ)).trans ?_ <;> monoidal
  calc
    _ = ((s ⊗≫ P ◁ η ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (k ⊗ 𝟙_ C))) ⊗ₘ t) ▷ (a ⊗ b) ⊗≫
        (P ⊗ Q) ◁ ((k ⊗ 𝟙_ C) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (𝟙_ C)).inv ▷ k' ⊗≫
          (β_ a k).inv ▷ (𝟙_ C ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (𝟙_ C)).inv ⊗≫
            a ◁ κ ▷ 𝟙_ C) ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = (s ⊗≫ P ◁ η ⊗≫ 𝟙 ((P ⊗ Q) ⊗ k)) ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (P ⊗ Q ⊗ k) ◁ (t ▷ a ≫ ((β_ k' a).hom ≫ (β_ a k').hom)) ▷ b ⊗≫
          (P ⊗ Q) ◁ κ ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [hd]
      rw [tensorHom_def]
      simp only [braiding_inv_tensorUnit_right]
      monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        P ◁ (η ▷ (Z₁ ⊗ a) ≫ (Q ⊗ k) ◁ ((β_ Z₁ a).hom ≫ (β_ a Z₁).hom)) ▷ b ⊗≫
          (P ⊗ Q ⊗ k) ◁ t ▷ (a ⊗ b) ⊗≫ (P ⊗ Q) ◁ κ ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right]
      monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫ P ◁ ((β_ Z₁ a).hom ≫ (β_ a Z₁).hom) ▷ b ⊗≫
        P ◁ ((λ_ Z₁).inv ≫ η ▷ Z₁ ⊗≫ Q ◁ (k ◁ t ≫ κ) ≫ (ρ_ Q).hom) ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        P ◁ (((β_ Z₁ a).hom ≫ (β_ a Z₁).hom) ≫ g ▷ a) ▷ b ⊗≫ 𝟙 _ := by rw [hg]; monoidal
    _ = _ := by
      rw [Category.assoc, ← BraidedCategory.braiding_naturality_right,
        ← BraidedCategory.braiding_naturality_left_assoc, tensorHom_def]
      monoidal

/-- The vertex of two strands to the second leg, one round the corner. -/
theorem corner_shapeSecond (s : Z₀ ⟶ S) (η : 𝟙_ C ⟶ k ⊗ P) (t : Z₁ ⟶ k')
    (κ : k ⊗ k' ⟶ 𝟙_ C) (g : Z₁ ⟶ P)
    (hg : t ≫ (ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ P ≫ (λ_ P).hom = g) (a b : C) :
    ((s ⊗≫ η ▷ S ⊗≫ 𝟙 (𝟙_ C ⊗ (k ⊗ P ⊗ S))) ⊗ₘ t) ▷ (a ⊗ b) ≫
        cornerExchange κ _ _ a b =
      (s ⊗ₘ g) ▷ (a ⊗ b) ≫ cornerTwo P S a b := by
  rw [cornerExchange_eq]
  calc
    _ = (s ⊗ₘ t) ▷ (a ⊗ b) ⊗≫
        (((λ_ S).inv ≫ η ▷ S) ▷ (k' ⊗ a) ⊗≫ (k ⊗ (P ⊗ S)) ◁ (β_ k' a).hom ⊗≫
          k ◁ (β_ a (P ⊗ S)).inv ▷ k' ⊗≫ (β_ a k).inv ▷ ((P ⊗ S) ⊗ k') ⊗≫
            (a ⊗ k) ◁ (β_ k' (P ⊗ S)).inv ⊗≫ a ◁ κ ▷ (P ⊗ S)) ▷ b ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ ((s ⊗≫ η ▷ S ⊗≫ 𝟙 (k ⊗ P ⊗ S)) ⊗ₘ t) ▷ (a ⊗ b) ⊗≫
            ((k ⊗ (P ⊗ S)) ◁ (β_ k' a).hom ⊗≫
              k ◁ (β_ a (P ⊗ S)).inv ▷ k' ⊗≫ (β_ a k).inv ▷ ((P ⊗ S) ⊗ k') ⊗≫
                (a ⊗ k) ◁ (β_ k' (P ⊗ S)).inv ⊗≫ a ◁ κ ▷ (P ⊗ S)) ▷ b ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (s ▷ Z₁ ▷ (a ⊗ b)) ⊗≫
            ((((λ_ S).inv ≫ η ▷ S) ▷ Z₁ ≫ _ ◁ t) ▷ a) ▷ b ⊗≫
            ((k ⊗ (P ⊗ S)) ◁ (β_ k' a).hom ⊗≫
              k ◁ (β_ a (P ⊗ S)).inv ▷ k' ⊗≫ (β_ a k).inv ▷ ((P ⊗ S) ⊗ k') ⊗≫
                (a ⊗ k) ◁ (β_ k' (P ⊗ S)).inv ⊗≫ a ◁ κ ▷ (P ⊗ S)) ▷ b ⊗≫ 𝟙 _ := by
          rw [tensorHom_def]; monoidal
        _ = _ := by rw [← whisker_exchange, tensorHom_def]; monoidal
    _ = (s ⊗ₘ t) ▷ (a ⊗ b) ⊗≫ S ◁ (β_ k' a).hom ▷ b ⊗≫
        ((β_ (a ⊗ k') S).inv ≫
          (a ◁ ((ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ P ≫ (λ_ P).hom)) ▷ S) ▷ b ⊗≫
            𝟙 _ := by
      rw [corner_turn]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        S ◁ ((t ≫ (ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ P ≫ (λ_ P).hom) ▷ a ≫
          (β_ P a).hom) ▷ b ⊗≫ (β_ (a ⊗ P) S).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight t, Category.assoc,
        BraidedCategory.braiding_naturality_left, tensorHom_def]
      monoidal
    _ = _ := by rw [hg, cornerTwo, tensorHom_def]; monoidal

/-- The vertex of a strand to each leg and an arc round the corner, the upper strand to the
second leg. -/
theorem corner_shapeArcSecond {R : C} [ExactPairing Q Q'] (s : Z₀ ⟶ X) (η : 𝟙_ C ⟶ k ⊗ R)
    (t : Z₁ ⟶ k') (κ : k ⊗ k' ⟶ 𝟙_ C) (g : Z₁ ⟶ R)
    (hg : t ≫ (ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ R ≫ (λ_ R).hom = g) (a b : C) :
    ((s ⊗≫ X ◁ η_ Q Q' ⊗≫ (X ⊗ Q) ◁ ((λ_ Q').inv ≫ η ▷ Q') ⊗≫
        𝟙 ((X ⊗ Q) ⊗ (k ⊗ (R ⊗ Q')))) ⊗ₘ t) ▷ (a ⊗ b) ≫
        cornerExchange κ _ _ a b =
      (s ⊗ₘ g) ▷ (a ⊗ b) ≫ cornerPair (Y := Q) (Y' := Q') X R a b := by
  rw [cornerExchange_eq]
  calc
    _ = (s ⊗ₘ t) ▷ (a ⊗ b) ⊗≫ X ◁ η_ Q Q' ▷ (k' ⊗ a ⊗ b) ⊗≫
        (X ⊗ Q) ◁ (((λ_ Q').inv ≫ η ▷ Q') ▷ (k' ⊗ a) ⊗≫
          (k ⊗ (R ⊗ Q')) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (R ⊗ Q')).inv ▷ k' ⊗≫
            (β_ a k).inv ▷ ((R ⊗ Q') ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (R ⊗ Q')).inv ⊗≫
              a ◁ κ ▷ (R ⊗ Q')) ▷ b ⊗≫ 𝟙 _ := by
      calc
        _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
            X ◁ ((η_ Q Q' ⊗≫ Q ◁ ((λ_ Q').inv ≫ η ▷ Q')) ▷ Z₁ ≫ _ ◁ t) ▷ (a ⊗ b) ⊗≫
            (X ⊗ Q) ◁ ((k ⊗ (R ⊗ Q')) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (R ⊗ Q')).inv ▷ k' ⊗≫
              (β_ a k).inv ▷ ((R ⊗ Q') ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (R ⊗ Q')).inv ⊗≫
                a ◁ κ ▷ (R ⊗ Q')) ▷ b ⊗≫ 𝟙 _ := by
          rw [tensorHom_def]; monoidal
        _ = _ := by rw [← whisker_exchange, tensorHom_def]; monoidal
    _ = (s ⊗ₘ t) ▷ (a ⊗ b) ⊗≫
        X ◁ (η_ Q Q' ▷ (k' ⊗ a) ≫ (Q ⊗ Q') ◁ (β_ k' a).hom) ▷ b ⊗≫
        (X ⊗ Q) ◁ ((β_ (a ⊗ k') Q').inv ≫
          (a ◁ ((ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ R ≫ (λ_ R).hom)) ▷ Q') ▷ b ⊗≫
            𝟙 _ := by
      rw [corner_turn]; monoidal
    _ = (s ⊗ₘ t) ▷ (a ⊗ b) ⊗≫ X ◁ (β_ k' a).hom ▷ b ⊗≫
        X ◁ (η_ Q Q' ▷ (a ⊗ k') ≫ (Q ⊗ Q') ◁
          (a ◁ ((ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ R ≫ (λ_ R).hom))) ▷ b ⊗≫
        (X ⊗ Q) ◁ (β_ (a ⊗ R) Q').inv ▷ b ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        X ◁ ((t ≫ (ρ_ k').inv ≫ k' ◁ η ⊗≫ ((β_ k' k).hom ≫ κ) ▷ R ≫ (λ_ R).hom) ▷ a ≫
          (β_ R a).hom) ▷ b ⊗≫ X ◁ η_ Q Q' ▷ (a ⊗ R ⊗ b) ⊗≫
          (X ⊗ Q) ◁ (β_ (a ⊗ R) Q').inv ▷ b ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, comp_whiskerRight t, Category.assoc,
        BraidedCategory.braiding_naturality_left, tensorHom_def]
      monoidal
    _ = _ := by
      rw [hg, cornerPair, BraidedCategory.braiding_tensor_left_inv, tensorHom_def]; monoidal

/-- The vertex of a strand to each leg and an arc round the corner, the upper strand to the
first leg. -/
theorem corner_shapeArcFirst {P' : C} (s : Z₀ ⟶ S) (η₂ : 𝟙_ C ⟶ P ⊗ P') (η : 𝟙_ C ⟶ Q ⊗ k)
    (t : Z₁ ⟶ k') (κ : k ⊗ k' ⟶ 𝟙_ C) (g : Z₁ ⟶ Q)
    (hg : (λ_ Z₁).inv ≫ η ▷ Z₁ ⊗≫ Q ◁ (k ◁ t ≫ κ) ≫ (ρ_ Q).hom = g) (a b : C) :
    ((s ⊗≫ η₂ ▷ S ⊗≫ P ◁ η ▷ (P' ⊗ S) ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (k ⊗ (P' ⊗ S)))) ⊗ₘ t) ▷ (a ⊗ b) ≫
        cornerExchange κ _ _ a b =
      (s ⊗ₘ g) ▷ (a ⊗ b) ≫
        (𝟙 _ ⊗≫ (β_ (Q ⊗ a) S).inv ▷ b ⊗≫ ((β_ Q a).hom ≫ (β_ a Q).hom) ▷ (S ⊗ b) ⊗≫
          η₂ ▷ (Q ⊗ a ⊗ S ⊗ b) ⊗≫ P ◁ (β_ (Q ⊗ a) P').inv ▷ (S ⊗ b) ⊗≫ 𝟙 _) := by
  rw [cornerExchange_eq]
  have hd : (k ⊗ P' ⊗ S) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (P' ⊗ S)).inv ▷ k' ⊗≫
      (β_ a k).inv ▷ ((P' ⊗ S) ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (P' ⊗ S)).inv ⊗≫
        a ◁ κ ▷ (P' ⊗ S) =
      𝟙 _ ⊗≫ k ◁ ((β_ (k' ⊗ a) (P' ⊗ S)).inv ≫
        ((β_ k' a).hom ≫ (β_ a k').hom) ▷ (P' ⊗ S)) ⊗≫ κ ▷ (a ⊗ (P' ⊗ S)) ⊗≫ 𝟙 _ := by
    refine (Eq.trans ?_ (corner_double (W := P' ⊗ S) (a := a) κ)).trans ?_ <;> monoidal
  calc
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (η₂ ▷ S ⊗≫ P ◁ η ▷ (P' ⊗ S) ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (k ⊗ (P' ⊗ S)))) ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (P ⊗ Q ⊗ k ⊗ P' ⊗ S) ◁ t ▷ (a ⊗ b) ⊗≫
        (P ⊗ Q) ◁ ((k ⊗ P' ⊗ S) ◁ (β_ k' a).hom ⊗≫ k ◁ (β_ a (P' ⊗ S)).inv ▷ k' ⊗≫
          (β_ a k).inv ▷ ((P' ⊗ S) ⊗ k') ⊗≫ (a ⊗ k) ◁ (β_ k' (P' ⊗ S)).inv ⊗≫
            a ◁ κ ▷ (P' ⊗ S)) ▷ b ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (η₂ ▷ S ⊗≫ P ◁ η ▷ (P' ⊗ S) ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (k ⊗ (P' ⊗ S)))) ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (P ⊗ Q ⊗ k) ◁ (((P' ⊗ S) ◁ t ▷ a ≫ (β_ (k' ⊗ a) (P' ⊗ S)).inv) ≫
          ((β_ k' a).hom ≫ (β_ a k').hom) ▷ (P' ⊗ S)) ▷ b ⊗≫
          (P ⊗ Q) ◁ κ ▷ (a ⊗ (P' ⊗ S) ⊗ b) ⊗≫ 𝟙 _ := by
      rw [hd]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫ η₂ ▷ (S ⊗ Z₁ ⊗ a ⊗ b) ⊗≫
        P ◁ (η ▷ (P' ⊗ S ⊗ Z₁ ⊗ a) ≫ (Q ⊗ k) ◁ ((α_ P' S _).inv ≫ (β_ (Z₁ ⊗ a) (P' ⊗ S)).inv ≫
          ((β_ Z₁ a).hom ≫ (β_ a Z₁).hom) ▷ (P' ⊗ S))) ▷ b ⊗≫
        (P ⊗ Q ⊗ k) ◁ t ▷ (a ⊗ (P' ⊗ S) ⊗ b) ⊗≫
          (P ⊗ Q) ◁ κ ▷ (a ⊗ (P' ⊗ S) ⊗ b) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right, Category.assoc, ← comp_whiskerRight,
        BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right]
      monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫ η₂ ▷ (S ⊗ Z₁ ⊗ a ⊗ b) ⊗≫
        P ◁ ((β_ (Z₁ ⊗ a) (P' ⊗ S)).inv ≫
          ((β_ Z₁ a).hom ≫ (β_ a Z₁).hom) ▷ (P' ⊗ S)) ▷ b ⊗≫
        P ◁ ((λ_ Z₁).inv ≫ η ▷ Z₁ ⊗≫ Q ◁ (k ◁ t ≫ κ) ≫ (ρ_ Q).hom) ▷ (a ⊗ (P' ⊗ S) ⊗ b) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫ η₂ ▷ (S ⊗ Z₁ ⊗ a ⊗ b) ⊗≫
        P ◁ ((β_ (Z₁ ⊗ a) (P' ⊗ S)).inv ≫
          (((β_ Z₁ a).hom ≫ (β_ a Z₁).hom) ≫ g ▷ a) ▷ (P' ⊗ S)) ▷ b ⊗≫ 𝟙 _ := by
      rw [hg]; monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫
        (η₂ ▷ (S ⊗ Z₁ ⊗ a) ≫ (P ⊗ P') ◁ S ◁ g ▷ a) ▷ b ⊗≫
        P ◁ P' ◁ (β_ (Q ⊗ a) S).inv ▷ b ⊗≫
        P ◁ ((β_ (Q ⊗ a) P').inv ≫ ((β_ Q a).hom ≫ (β_ a Q).hom) ▷ P') ▷ (S ⊗ b) ⊗≫ 𝟙 _ := by
      rw [Category.assoc, ← BraidedCategory.braiding_naturality_right,
        ← BraidedCategory.braiding_naturality_left_assoc, comp_whiskerRight (g ▷ a),
        ← BraidedCategory.braiding_inv_naturality_right_assoc,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    _ = s ▷ Z₁ ▷ (a ⊗ b) ⊗≫ S ◁ g ▷ a ▷ b ⊗≫
        (η₂ ▷ (S ⊗ Q ⊗ a) ≫ (P ⊗ P') ◁ ((β_ (Q ⊗ a) S).inv ≫
          ((β_ Q a).hom ≫ (β_ a Q).hom) ▷ S)) ▷ b ⊗≫
        P ◁ (β_ (Q ⊗ a) P').inv ▷ (S ⊗ b) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = _ := by rw [← whisker_exchange, tensorHom_def]; monoidal

/-- A capped vertex with a corner, its legs read through changes of the words, the root after a
change of its two sheets. -/
theorem corner_transfer {K K' R R' Z Z' F S' : C} (κ : K ⊗ K' ⟶ 𝟙_ C) (e : R ⟶ Z)
    (e' : R' ⟶ Z') (m : R ⟶ F ⊗ (K ⊗ S')) (u : R' ⟶ K') (i : F ⟶ P) (j : S' ⟶ Q)
    (m₀ : Z ⟶ P ⊗ (K ⊗ Q)) (u₀ : Z' ⟶ K') (hm : m ≫ (i ⊗ₘ K ◁ j) = e ≫ m₀)
    (hu : u = e' ≫ u₀) (a b : C) :
    ((m ⊗ₘ u) ▷ (a ⊗ b) ≫ cornerExchange κ F S' a b ≫
        (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S').inv ▷ b))) ≫
      ((((ρ_ F).hom ≫ i) ▷ a) ⊗ₘ (((ρ_ S').hom ≫ j) ▷ b)) =
      (e ⊗ₘ e') ▷ (a ⊗ b) ≫ (m₀ ⊗ₘ u₀) ▷ (a ⊗ b) ≫ cornerExchange κ P Q a b := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight,
    Iso.inv_hom_id_assoc]
  rw [← cornerExchange_naturality, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom, hm, hu]

end LatticeConjectures.Modular
