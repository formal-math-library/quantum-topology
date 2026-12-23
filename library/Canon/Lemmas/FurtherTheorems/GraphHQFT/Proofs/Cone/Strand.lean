/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Recoupling

/-!
# A strand behind a face that is split

A strand passes behind a face between vectors at its two sides.  When a new vertex comes into the
edge of the face, the face is the product of two faces, and there are tetrahedra at both sides of
the strand.  The sum over their labels and states is the strand behind both faces, one after the
other.

## Main definitions

* `FurtherTheory.GraphHQFT.passBetween`: a strand behind a face, between vectors at both sides.
* `FurtherTheory.GraphHQFT.turnRound`: a vector between the sides of a strand, seen from the other
  end.

## Main results

* `FurtherTheory.GraphHQFT.sum_passBetween`: the sum over the tetrahedra at both sides of a strand.
* `FurtherTheory.GraphHQFT.turnRound_passBetween`: a strand behind a face, seen from the other end.
* `FurtherTheory.GraphHQFT.sum_middle`: the sum over the vectors of both ends of an arc.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Pass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A L R V U D E : C}

/-- A strand passes behind the face `A` between the vectors `l` and `r` at its two sides. -/
def passBetween (l : D ⟶ A ⊗ L) (y : L ⟶ V ⊗ R) (κ : A ⊗ V ⟶ U ⊗ A) (r : A ⊗ R ⟶ E) : D ⟶ U ⊗ E :=
  l ≫ A ◁ y ≫ (α_ A V R).inv ≫ κ ▷ R ≫ (α_ U A R).hom ≫ U ◁ r

/-- A vector between the sides of a strand that is seen from the other end. -/
def turnRound {V' : C} (c : 𝟙_ C ⟶ V' ⊗ V) (g : V ⊗ R ⟶ L) : R ⟶ V' ⊗ L :=
  (λ_ R).inv ≫ c ▷ R ≫ (α_ V' V R).hom ≫ V' ◁ g

/-- A strand behind a face, seen from the other end. -/
theorem turnRound_passBetween {J L' R' W W' V' : C} (c : 𝟙_ C ⟶ V' ⊗ V) (c' : 𝟙_ C ⟶ W' ⊗ W)
    (θ : J ⊗ W ≅ V ⊗ J) (θ' : J ⊗ W' ⟶ V' ⊗ J)
    (h : J ◁ c' ≫ (α_ J W' W).inv ≫ θ' ▷ W ≫ (α_ V' J W).hom ≫ V' ◁ θ.hom =
      (ρ_ J).hom ≫ (λ_ J).inv ≫ c ▷ J ≫ (α_ V' V J).hom)
    (r : R ⟶ J ⊗ R') (g : W ⊗ R' ⟶ L') (l : J ⊗ L' ⟶ L) :
    passBetween r (turnRound c' g) θ' l = turnRound c (V ◁ r ≫ (α_ V J R').inv ≫ θ.inv ▷ R' ≫
      (α_ J W R').hom ≫ J ◁ g ≫ l) := by
  have h' : J ◁ c' ≫ (α_ J W' W).inv ≫ θ' ▷ W ≫ (α_ V' J W).hom =
      (ρ_ J).hom ≫ (λ_ J).inv ≫ c ▷ J ≫ (α_ V' V J).hom ≫ V' ◁ θ.inv := by
    rw [← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h₁ : c ▷ R ≫ (V' ⊗ V) ◁ r = 𝟙_ C ◁ r ≫ c ▷ (J ⊗ R') := (whisker_exchange _ _).symm
  have h₂ : θ' ▷ (W ⊗ R') ≫ (V' ⊗ J) ◁ g = (J ⊗ W') ◁ g ≫ θ' ▷ L' := (whisker_exchange _ _).symm
  calc
    _ = r ≫ J ◁ ((λ_ R').inv ≫ c' ▷ R' ≫ (α_ W' W R').hom) ≫ (α_ J W' (W ⊗ R')).inv ≫
        ((J ⊗ W') ◁ g ≫ θ' ▷ L') ≫ (α_ V' J L').hom ≫ V' ◁ l := by
      simp only [passBetween, turnRound]
      monoidal
    _ = r ≫ J ◁ (λ_ R').inv ≫ (α_ J (𝟙_ C) R').inv ≫ (J ◁ c' ≫ (α_ J W' W).inv ≫ θ' ▷ W ≫
        (α_ V' J W).hom) ▷ R' ≫ (α_ V' (J ⊗ W) R').hom ≫ V' ◁ ((α_ J W R').hom ≫ J ◁ g ≫ l) := by
      rw [← h₂]
      monoidal
    _ = (λ_ R).inv ≫ (𝟙_ C ◁ r ≫ c ▷ (J ⊗ R')) ≫ (α_ V' V (J ⊗ R')).hom ≫ V' ◁
        ((α_ V J R').inv ≫ θ.inv ▷ R' ≫ (α_ J W R').hom ≫ J ◁ g ≫ l) := by
      rw [h']
      monoidal
    _ = _ := by
      rw [← h₁, turnRound]
      monoidal

end Pass

section Sum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)
  {A J L R L' R' V V' W U D E : C}

/-- **The tetrahedra at both sides of a strand** replace the face `A'` in front of it by `A ⊗ J`. -/
theorem sum_passBetween {ι : Type*} (Λ : Finset ι) {S : ι → C} {μ ν ξ : ι → Type*}
    [∀ j, Fintype (μ j)] [∀ j, Fintype (ν j)] [∀ j, Fintype (ξ j)]
    (b : ∀ j, μ j → (S j ⟶ A ⊗ J)) (c : ∀ j, μ j → (A ⊗ J ⟶ S j))
    (hcompl : ∑ j ∈ Λ, tr (S j) (𝟙 (S j)) • ∑ i, c j i ≫ b j i = 𝟙 (A ⊗ J))
    (bl : ∀ j, ν j → (D ⟶ S j ⊗ L')) (cl : ∀ j, ν j → (S j ⊗ L' ⟶ D))
    (hl : ∀ j ∈ Λ, IsDualPair (tracePairing tr D (S j ⊗ L')) (bl j) (cl j))
    (br : ∀ j, ξ j → (E ⟶ S j ⊗ R')) (cr : ∀ j, ξ j → (S j ⊗ R' ⟶ E))
    (hr : ∀ j ∈ Λ, IsDualPair (tracePairing tr E (S j ⊗ R')) (br j) (cr j))
    (κ' : ∀ j, S j ⊗ V' ⟶ U ⊗ S j) (θ : J ⊗ V' ⟶ V ⊗ J) (κ : A ⊗ V ⟶ U ⊗ A)
    (hκ : ∀ j ∈ Λ, ∀ i, κ' j ≫ U ◁ b j i = b j i ▷ V' ≫ (α_ A J V').hom ≫ A ◁ θ ≫
      (α_ A V J).inv ≫ κ ▷ J ≫ (α_ U A J).hom)
    (x : D ⟶ A ⊗ L) (l : L ⟶ J ⊗ L') (y : L' ⟶ V' ⊗ R') (r : J ⊗ R' ⟶ R) (z : A ⊗ R ⟶ E) :
    ∑ j ∈ Λ, tr (S j) (𝟙 (S j)) • ∑ i, ∑ m, ∑ n,
        (posWeight tr L' L J A (S j) D x l (c j i) (cl j m) *
          negWeight tr R' R J A (S j) E (b j i) (br j n) z r) •
            passBetween (bl j m) y (κ' j) (cr j n) =
      passBetween x (l ≫ J ◁ y ≫ (α_ J V' R').inv ≫ θ ▷ R' ≫ (α_ V J R').hom ≫ V ◁ r) κ z := by
  have key : ∀ j ∈ Λ, ∀ i, ∑ m, ∑ n, (posWeight tr L' L J A (S j) D x l (c j i) (cl j m) *
          negWeight tr R' R J A (S j) E (b j i) (br j n) z r) •
            passBetween (bl j m) y (κ' j) (cr j n) =
      passBetween (x ≫ A ◁ l ≫ (α_ A J L').inv ≫ c j i ▷ L') y (κ' j)
        (b j i ▷ R' ≫ (α_ A J R').hom ≫ A ◁ r ≫ z) := fun j hj i => by
    have h₁ := (hl j hj).1 (x ≫ A ◁ l ≫ (α_ A J L').inv ≫ c j i ▷ L')
    have h₂ := (hr j hj).2 (b j i ▷ R' ≫ (α_ A J R').hom ≫ A ◁ r ≫ z)
    conv_rhs => rw [← h₁, ← h₂]
    simp only [passBetween, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, tracePairing_apply,
      posWeight, negWeight, Category.assoc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i _ => key j hj i)]
  have hj : ∀ j ∈ Λ, ∀ i, passBetween (x ≫ A ◁ l ≫ (α_ A J L').inv ≫ c j i ▷ L') y (κ' j)
        (b j i ▷ R' ≫ (α_ A J R').hom ≫ A ◁ r ≫ z) =
      (x ≫ A ◁ l ≫ (α_ A J L').inv) ≫ (c j i ≫ b j i) ▷ L' ≫ (A ⊗ J) ◁ y ≫
        (α_ (A ⊗ J) V' R').inv ≫ ((α_ A J V').hom ≫ A ◁ θ ≫ (α_ A V J).inv ≫ κ ▷ J ≫
          (α_ U A J).hom) ▷ R' ≫ (α_ U (A ⊗ J) R').hom ≫ U ◁ ((α_ A J R').hom ≫ A ◁ r ≫ z) := by
    intro j hj i
    have h₁ : (α_ U (S j) R').hom ≫ U ◁ b j i ▷ R' = (U ◁ b j i) ▷ R' ≫ (α_ U (A ⊗ J) R').hom :=
      (associator_naturality_middle U (b j i) R').symm
    have h₂ : κ' j ▷ R' ≫ (U ◁ b j i) ▷ R' = (b j i ▷ V') ▷ R' ≫ ((α_ A J V').hom ≫ A ◁ θ ≫
        (α_ A V J).inv ≫ κ ▷ J ≫ (α_ U A J).hom) ▷ R' := by
      rw [← comp_whiskerRight, hκ j hj i, comp_whiskerRight]
    have h₃ : (α_ (S j) V' R').inv ≫ (b j i ▷ V') ▷ R' =
        b j i ▷ (V' ⊗ R') ≫ (α_ (A ⊗ J) V' R').inv :=
      (associator_inv_naturality_left (b j i) V' R').symm
    have h₄ : S j ◁ y ≫ b j i ▷ (V' ⊗ R') = b j i ▷ L' ≫ (A ⊗ J) ◁ y := whisker_exchange _ _
    rw [passBetween, MonoidalCategory.whiskerLeft_comp, reassoc_of% h₁, reassoc_of% h₂,
      reassoc_of% h₃, comp_whiskerRight (c j i)]
    simp only [Category.assoc, reassoc_of% h₄]
  rw [Finset.sum_congr rfl fun j hj' => congrArg _ (Finset.sum_congr rfl fun i _ => hj j hj' i)]
  trans (x ≫ A ◁ l ≫ (α_ A J L').inv) ≫ (𝟙 (A ⊗ J)) ▷ L' ≫ (A ⊗ J) ◁ y ≫
        (α_ (A ⊗ J) V' R').inv ≫ ((α_ A J V').hom ≫ A ◁ θ ≫ (α_ A V J).inv ≫ κ ▷ J ≫
          (α_ U A J).hom) ▷ R' ≫ (α_ U (A ⊗ J) R').hom ≫ U ◁ ((α_ A J R').hom ≫ A ◁ r ≫ z)
  · rw [← hcompl]
    simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
      Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  · have h₅ : A ◁ V ◁ r ≫ (α_ A V R).inv ≫ κ ▷ R =
        (α_ A V (J ⊗ R')).inv ≫ κ ▷ (J ⊗ R') ≫ (U ⊗ A) ◁ r := by
      rw [← whisker_exchange, associator_inv_naturality_right_assoc]
    simp only [passBetween, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₅]
    monoidal

/-- The vectors that are composed of vectors of `L ⟶ J ⊗ S i` and `S i ⟶ W` are a basis. -/
theorem sum_tree {ι : Type*} {Λ : Finset ι} {S : ι → C} {μ ξ : ι → Type*} [∀ i, Fintype (μ i)]
    [∀ i, Fintype (ξ i)] {l : ∀ i, μ i → (L ⟶ J ⊗ S i)} {l' : ∀ i, μ i → (J ⊗ S i ⟶ L)}
    (hl : ∀ i ∈ Λ, IsDualPair (tracePairing tr L (J ⊗ S i)) (l i) (l' i))
    {y : ∀ i, ξ i → (S i ⟶ W)} {y' : ∀ i, ξ i → (W ⟶ S i)}
    (hy : ∑ i ∈ Λ, tr (S i) (𝟙 (S i)) • ∑ m, y' i m ≫ y i m = 𝟙 W) (z : J ⊗ W ⟶ L) :
    ∑ i ∈ Λ, tr (S i) (𝟙 (S i)) • ∑ a, ∑ m, tr L (l i a ≫ J ◁ y i m ≫ z) •
      (J ◁ y' i m ≫ l' i a) = z := by
  have h : ∀ i ∈ Λ, ∀ m, ∑ a, tr L (l i a ≫ J ◁ y i m ≫ z) • (J ◁ y' i m ≫ l' i a) =
      J ◁ (y' i m ≫ y i m) ≫ z := fun i hi m => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    conv_rhs => rw [← (hl i hi).2 (J ◁ y i m ≫ z)]
    simp only [Preadditive.comp_sum, Linear.comp_smul, tracePairing_apply]
  conv_rhs => rw [← Category.id_comp z, ← MonoidalCategory.whiskerLeft_id, ← hy]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Linear.smul_comp]
  exact Finset.sum_congr rfl fun i hi => congrArg _ <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun m _ => h i hi m

/-- **The two ends of an arc behind a face**: the sum over all vectors of the arc behind the face is
that over its vectors in front of it. -/
theorem sum_middle {ι : Type*} (Λ Λ' : Finset ι) {S : ι → C} {μ ν : ι → Type*} {ξ : ι → ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [∀ i j, Fintype (ξ i j)] (θ : J ⊗ W ≅ V ⊗ J)
    (l : ∀ i, μ i → (L ⟶ J ⊗ S i)) (l' : ∀ i, μ i → (J ⊗ S i ⟶ L))
    (hl : ∀ i ∈ Λ, IsDualPair (tracePairing tr L (J ⊗ S i)) (l i) (l' i))
    (r : ∀ j, ν j → (R ⟶ J ⊗ S j)) (r' : ∀ j, ν j → (J ⊗ S j ⟶ R)) (c : k)
    (hr : ∑ j ∈ Λ', tr (S j) (𝟙 (S j)) • ∑ n, r j n ≫ r' j n = c • 𝟙 R)
    (y : ∀ i j, ξ i j → (S i ⟶ W ⊗ S j)) (y' : ∀ i j, ξ i j → (W ⊗ S j ⟶ S i))
    (hy : ∀ j ∈ Λ', ∑ i ∈ Λ, tr (S i) (𝟙 (S i)) • ∑ m, y' i j m ≫ y i j m = 𝟙 (W ⊗ S j))
    (x : V ⊗ R ⟶ L) :
    ∑ j ∈ Λ', tr (S j) (𝟙 (S j)) • ∑ n, ∑ i ∈ Λ, tr (S i) (𝟙 (S i)) • ∑ a, ∑ m,
      tr L (passBetween (l i a) (y i j m) θ.hom (r' j n) ≫ x) •
        (V ◁ r j n ≫ (α_ V J (S j)).inv ≫ θ.inv ▷ S j ≫ (α_ J W (S j)).hom ≫
          J ◁ y' i j m ≫ l' i a) = c • x := by
  have key : ∀ j ∈ Λ', ∀ n, ∑ i ∈ Λ, tr (S i) (𝟙 (S i)) • ∑ a, ∑ m,
      tr L (passBetween (l i a) (y i j m) θ.hom (r' j n) ≫ x) •
        (V ◁ r j n ≫ (α_ V J (S j)).inv ≫ θ.inv ▷ S j ≫ (α_ J W (S j)).hom ≫
          J ◁ y' i j m ≫ l' i a) = V ◁ (r j n ≫ r' j n) ≫ x := fun j hj n => by
    have h := congrArg (fun z => V ◁ r j n ≫ (α_ V J (S j)).inv ≫ θ.inv ▷ S j ≫
      (α_ J W (S j)).hom ≫ z) (sum_tree tr hl (hy j hj) ((α_ J W (S j)).inv ≫ θ.hom ▷ S j ≫
        (α_ V J (S j)).hom ≫ V ◁ r' j n ≫ x))
    simp only [Preadditive.comp_sum, Linear.comp_smul] at h
    simp only [passBetween, Category.assoc]
    rw [h]
    simp
  rw [Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun n _ => key j hj n)]
  have h' := congrArg (fun f => V ◁ f ≫ x) hr
  simpa only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Linear.smul_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp] using h'

end Sum

end FurtherTheory.GraphHQFT

end
