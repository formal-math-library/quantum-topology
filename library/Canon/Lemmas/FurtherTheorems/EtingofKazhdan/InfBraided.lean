/-
Infinitesimal braidings of symmetric monoidal categories.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Structures
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Infinitesimal braidings

An infinitesimal braiding of a preadditive symmetric monoidal category is a symmetric natural
family of endomorphisms `t` of the products `X ⊗ Y` that is additive in the second factor.  The
endomorphisms `tᵢⱼ` of a product of three or four objects satisfy the infinitesimal braid relations.

Products are bracketed to the right.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.InfBraided`: an infinitesimal braiding.
* `FurtherTheorems.EtingofKazhdan.InfBraidRel`: the infinitesimal braid relations on three strands.
* `FurtherTheorems.EtingofKazhdan.InfBraided.strands`: the endomorphisms `tᵢⱼ` of a product of four
  objects.

## Main results

* `FurtherTheorems.EtingofKazhdan.InfBraided.infBraidRel`,
  `FurtherTheorems.EtingofKazhdan.InfBraided.strands_comm_add`,
  `FurtherTheorems.EtingofKazhdan.InfBraided.strands_comm`: the infinitesimal braid relations.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan

section SwapLeft

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The exchange of the first two of three factors is natural in the third one. -/
@[reassoc]
theorem whiskerLeft_whiskerLeft_swapLeft [BraidedCategory C] {Z Z' : C} (X Y : C) (f : Z ⟶ Z') :
    X ◁ Y ◁ f ≫ swapLeft X Y Z' = swapLeft X Y Z ≫ Y ◁ X ◁ f := by
  rw [swapLeft, swapLeft, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

/-- Moving an object past two others, one after the other. -/
@[reassoc]
theorem swapLeft_whiskerLeft_braiding [BraidedCategory C] (X Y Z : C) :
    swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom = (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
  simp [swapLeft]

instance [BraidedCategory C] (X Y Z : C) : IsIso (swapLeft X Y Z) := by
  unfold swapLeft
  infer_instance

end SwapLeft

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### The infinitesimal braid relations -/

section Relations

variable {V W : C}

omit [Preadditive C] in
/-- Endomorphisms of an object that correspond to commuting endomorphisms of another one commute. -/
theorem comp_comm_of_comp {x y : V ⟶ V} {x' y' : W ⟶ W} (f : V ⟶ W) [Epi f] (hx : x ≫ f = f ≫ x')
    (hy : y ≫ f = f ≫ y') (h : x ≫ y = y ≫ x) : x' ≫ y' = y' ≫ x' := by
  rw [← cancel_epi f, ← reassoc_of% hx, ← hy, reassoc_of% h, hx, reassoc_of% hy]

/-- An endomorphism that commutes with a sum and with the first summand commutes with the second. -/
theorem comp_comm_of_add {x y z : V ⟶ V} (h : z ≫ (x + y) = (x + y) ≫ z) (hx : z ≫ x = x ≫ z) :
    z ≫ y = y ≫ z := by
  rw [Preadditive.comp_add, Preadditive.add_comp, hx] at h
  exact add_left_cancel h

/-- Three endomorphisms that satisfy the infinitesimal braid relations on three strands: each of
them commutes with the sum of the two others. -/
structure InfBraidRel (a b c : V ⟶ V) : Prop where
  left : a ≫ (b + c) = (b + c) ≫ a
  middle : b ≫ (a + c) = (a + c) ≫ b
  right : c ≫ (a + b) = (a + b) ≫ c

namespace InfBraidRel

variable {a b c : V ⟶ V}

/-- The relations are symmetric in the last two endomorphisms. -/
theorem swap (h : InfBraidRel a b c) : InfBraidRel a c b :=
  ⟨by rw [add_comm]; exact h.left, h.right, h.middle⟩

/-- The relations are cyclically symmetric. -/
theorem rotate (h : InfBraidRel a b c) : InfBraidRel c a b :=
  ⟨h.right, by rw [add_comm]; exact h.left, by rw [add_comm]; exact h.middle⟩

/-- The relations pass to the corresponding endomorphisms of another object. -/
theorem of_comp (h : InfBraidRel a b c) {a' b' c' : W ⟶ W} (f : V ⟶ W) [Epi f]
    (ha : a ≫ f = f ≫ a') (hb : b ≫ f = f ≫ b') (hc : c ≫ f = f ≫ c') :
    InfBraidRel a' b' c' := by
  have h' {x y x' y' : _} (hx : x ≫ f = f ≫ x') (hy : y ≫ f = f ≫ y') :
      (x + y) ≫ f = f ≫ (x' + y') := by
    rw [Preadditive.add_comp, hx, hy, Preadditive.comp_add]
  exact ⟨comp_comm_of_comp f ha (h' hb hc) h.left, comp_comm_of_comp f hb (h' ha hc) h.middle,
    comp_comm_of_comp f hc (h' ha hb) h.right⟩

/-- Additive functors preserve the relations. -/
theorem map (h : InfBraidRel a b c) {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] : InfBraidRel (F.map a) (F.map b) (F.map c) where
  left := by rw [← F.map_add, ← F.map_comp, h.left, F.map_comp]
  middle := by rw [← F.map_add, ← F.map_comp, h.middle, F.map_comp]
  right := by rw [← F.map_add, ← F.map_comp, h.right, F.map_comp]

end InfBraidRel

end Relations

/-! ### Infinitesimal braidings -/

variable [MonoidalCategory C] [SymmetricCategory C]

variable (C) in
/-- An infinitesimal braiding of a preadditive symmetric monoidal category: a natural family of
endomorphisms of the products of two objects that is symmetric and additive in the second one. -/
class InfBraided where
  /-- The endomorphism of the product of two objects. -/
  t (X Y : C) : X ⊗ Y ⟶ X ⊗ Y
  whiskerRight_t {X X' : C} (f : X ⟶ X') (Y : C) : f ▷ Y ≫ t X' Y = t X Y ≫ f ▷ Y
  t_braiding (X Y : C) : t X Y ≫ (β_ X Y).hom = (β_ X Y).hom ≫ t Y X
  t_tensor (X Y Z : C) : t X (Y ⊗ Z) =
    (α_ X Y Z).inv ≫ t X Y ▷ Z ≫ (α_ X Y Z).hom + swapLeft X Y Z ≫ Y ◁ t X Z ≫ swapLeft Y X Z

namespace InfBraided

attribute [reassoc] whiskerRight_t t_braiding

variable [InfBraided C]

/-- The infinitesimal braiding is natural in the second factor. -/
@[reassoc]
theorem whiskerLeft_t (X : C) {Y Y' : C} (f : Y ⟶ Y') : X ◁ f ≫ t X Y' = t X Y ≫ X ◁ f := by
  have h := whiskerRight_t f X
  have h' : X ◁ f = (β_ X Y).hom ≫ f ▷ X ≫ (β_ Y' X).hom := by simp
  rw [h', t_braiding_assoc, ← reassoc_of% h, Category.assoc, Category.assoc, ← t_braiding]

/-! ### Three factors -/

/-- The endomorphism of the first two of three factors. -/
def t₁₂ (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z :=
  (α_ X Y Z).inv ≫ t X Y ▷ Z ≫ (α_ X Y Z).hom

/-- The endomorphism of the first and the last of three factors. -/
def t₁₃ (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z :=
  swapLeft X Y Z ≫ Y ◁ t X Z ≫ swapLeft Y X Z

/-- The endomorphism of the first two of three factors is natural in the first one. -/
theorem whiskerRight_t₁₂ {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ t₁₂ X' Y Z = t₁₂ X Y Z ≫ f ▷ (Y ⊗ Z) := by
  rw [t₁₂, t₁₂, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, whiskerRight_t,
    comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The endomorphism of the first two of three factors is natural in the second one. -/
theorem whiskerLeft_whiskerRight_t₁₂ (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    X ◁ f ▷ Z ≫ t₁₂ X Y' Z = t₁₂ X Y Z ≫ X ◁ f ▷ Z := by
  rw [t₁₂, t₁₂, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_t,
    comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The endomorphism of the first two of three factors is natural in the third one. -/
theorem whiskerLeft_whiskerLeft_t₁₂ (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    X ◁ Y ◁ f ≫ t₁₂ X Y Z' = t₁₂ X Y Z ≫ X ◁ Y ◁ f := by
  rw [t₁₂, t₁₂, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

/-- Exchanging the first two of three factors preserves the endomorphism of these factors. -/
@[reassoc]
theorem t₁₂_swapLeft (X Y Z : C) : t₁₂ X Y Z ≫ swapLeft X Y Z = swapLeft X Y Z ≫ t₁₂ Y X Z := by
  simp only [t₁₂, swapLeft, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, t_braiding, comp_whiskerRight_assoc]

/-- Exchanging the first two of three factors turns `t₁₃` into `t₂₃`. -/
@[reassoc]
theorem t₁₃_swapLeft (X Y Z : C) : t₁₃ X Y Z ≫ swapLeft X Y Z = swapLeft X Y Z ≫ Y ◁ t X Z := by
  simp [t₁₃]

/-- Exchanging the last two of three factors turns `t₁₃` into `t₁₂`. -/
@[reassoc]
theorem whiskerLeft_braiding_t₁₂ (X Y Z : C) :
    X ◁ (β_ Y Z).hom ≫ t₁₂ X Z Y = t₁₃ X Y Z ≫ X ◁ (β_ Y Z).hom := by
  have h : X ◁ (β_ Y Z).hom = swapLeft X Y Z ≫ (β_ Y (X ⊗ Z)).hom ≫ (α_ X Z Y).hom := by
    rw [← swapLeft_whiskerLeft_braiding, swapLeft_swapLeft_assoc]
  rw [t₁₃, Category.assoc, Category.assoc, swapLeft_whiskerLeft_braiding,
    BraidedCategory.braiding_naturality_right_assoc, h, t₁₂]
  simp

/-- Exchanging the last two of three factors turns `t₁₂` into `t₁₃`. -/
@[reassoc]
theorem whiskerLeft_braiding_t₁₃ (X Y Z : C) :
    X ◁ (β_ Y Z).hom ≫ t₁₃ X Z Y = t₁₂ X Y Z ≫ X ◁ (β_ Y Z).hom := by
  have h := whiskerLeft_braiding_t₁₂ X Z Y
  rw [← cancel_epi (X ◁ (β_ Z Y).hom), reassoc_of% h, ← whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, ← whiskerLeft_comp, SymmetricCategory.symmetry]
  simp

/-- Moving the first of three factors to the end turns `t₂₃` into `t₁₂`. -/
theorem t₂₃_rotate (X Y Z : C) : (X ◁ t Y Z) ≫ swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom =
    (swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom) ≫ t₁₂ Y Z X := by
  rw [swapLeft_whiskerLeft_braiding, BraidedCategory.braiding_naturality_right_assoc, t₁₂]
  simp

/-- Moving the first of three factors to the end turns `t₁₃` into `t₂₃`. -/
theorem t₁₃_rotate (X Y Z : C) : t₁₃ X Y Z ≫ swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom =
    (swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom) ≫ Y ◁ t Z X := by
  rw [t₁₃_swapLeft_assoc, Category.assoc, ← whiskerLeft_comp, t_braiding, whiskerLeft_comp]

/-- Moving the last of three factors to the front turns `t₁₂` into `t₂₃`. -/
theorem t₁₂_braiding (X Y Z : C) : t₁₂ X Y Z ≫ (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom =
    ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom) ≫ Z ◁ t X Y := by
  rw [t₁₂, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc]

/-- Moving the last of three factors to the front turns `t₁₃` into `t₁₂`. -/
theorem t₁₃_braiding (X Y Z : C) : t₁₃ X Y Z ≫ (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom =
    ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom) ≫ t₁₂ Z X Y := by
  have h : (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom = X ◁ (β_ Y Z).hom ≫ swapLeft X Z Y := by
    simp [swapLeft]
  rw [h, ← whiskerLeft_braiding_t₁₂_assoc, t₁₂_swapLeft, Category.assoc]

/-- Exchanging the last two of three factors, bracketed to the left afterwards, turns `t₁₃` into the
infinitesimal braiding of the first two factors. -/
theorem t₁₃_braiding_associator (X Y Z : C) :
    t₁₃ X Y Z ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫ t X Z ▷ Y := by
  rw [← whiskerLeft_braiding_t₁₂_assoc, t₁₂]
  simp

/-- The infinitesimal braiding is additive in the second factor. -/
theorem t_tensor_right (X Y Z : C) : t X (Y ⊗ Z) = t₁₂ X Y Z + t₁₃ X Y Z :=
  t_tensor X Y Z

/-- The infinitesimal braiding is additive in the first factor. -/
theorem t_tensor_left (X Y Z : C) :
    (α_ X Y Z).inv ≫ t (X ⊗ Y) Z ≫ (α_ X Y Z).hom = t₁₃ X Y Z + X ◁ t Y Z := by
  have h₁ : (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom = X ◁ (β_ Y Z).hom ≫ swapLeft X Z Y := by
    simp [swapLeft]
  have h₂ : t (X ⊗ Y) Z = (β_ (X ⊗ Y) Z).hom ≫ t Z (X ⊗ Y) ≫ (β_ Z (X ⊗ Y)).hom := by
    rw [t_braiding, SymmetricCategory.symmetry_assoc]
  have h₃ : (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom = swapLeft Z X Y ≫ X ◁ (β_ Z Y).hom :=
    (swapLeft_whiskerLeft_braiding Z X Y).symm
  rw [h₂]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₃, t_tensor_right, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, t₁₂_swapLeft_assoc, swapLeft_swapLeft_assoc,
    whiskerLeft_braiding_t₁₂_assoc, t₁₃_swapLeft_assoc, swapLeft_swapLeft_assoc]
  simp only [← whiskerLeft_comp, SymmetricCategory.symmetry, t_braiding]
  simp

/-- The infinitesimal braiding with the unit vanishes. -/
theorem t_unit_right (X : C) : t X (𝟙_ C) = 0 := by
  have h₁ : t₁₂ X (𝟙_ C) (𝟙_ C) ≫ X ◁ (λ_ (𝟙_ C)).hom = X ◁ (λ_ (𝟙_ C)).hom ≫ t X (𝟙_ C) := by
    have h : X ◁ (λ_ (𝟙_ C)).hom = (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ (X ⊗ 𝟙_ C)).hom := by
      simp [unitors_equal]
    rw [t₁₂, h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, rightUnitor_naturality,
      Category.assoc]
  have h₂ := whiskerLeft_braiding_t₁₂ X (𝟙_ C) (𝟙_ C)
  have h₃ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  rw [h₃, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at h₂
  have h₄ := whiskerLeft_t X (λ_ (𝟙_ C)).hom
  rw [t_tensor_right, ← h₂, Preadditive.add_comp, h₁, left_eq_add] at h₄
  rwa [← cancel_epi (X ◁ (λ_ (𝟙_ C)).hom), Limits.comp_zero]

/-- The infinitesimal braiding of the unit vanishes. -/
theorem t_unit_left (X : C) : t (𝟙_ C) X = 0 := by
  rw [← cancel_mono (β_ (𝟙_ C) X).hom, t_braiding, t_unit_right, Limits.comp_zero,
    Limits.zero_comp]

/-- The endomorphisms of the pairs of three factors satisfy the infinitesimal braid relations. -/
theorem infBraidRel (X Y Z : C) : InfBraidRel (t₁₂ X Y Z) (t₁₃ X Y Z) (X ◁ t Y Z) := by
  have h {X Y Z : C} :
      t₁₂ X Y Z ≫ (t₁₃ X Y Z + X ◁ t Y Z) = (t₁₃ X Y Z + X ◁ t Y Z) ≫ t₁₂ X Y Z :=
    comp_comm_of_comp (α_ X Y Z).hom (x := t X Y ▷ Z) (y := t (X ⊗ Y) Z) (by simp [t₁₂])
      (by rw [← t_tensor_left, Iso.hom_inv_id_assoc]) (whiskerRight_t _ _)
  refine ⟨h, comp_comm_of_comp (X ◁ (β_ Z Y).hom) (whiskerLeft_braiding_t₁₃ X Z Y).symm ?_ h,
    by rw [← t_tensor_right, whiskerLeft_t]⟩
  rw [Preadditive.comp_add, Preadditive.add_comp, whiskerLeft_braiding_t₁₂, ← whiskerLeft_comp,
    ← whiskerLeft_comp, t_braiding]

/-! ### Four factors -/

section Four

variable (W X Y Z : C)

/-- The endomorphism of the first and the third of four factors. -/
def s₁₃ : W ⊗ X ⊗ Y ⊗ Z ⟶ W ⊗ X ⊗ Y ⊗ Z :=
  swapLeft W X (Y ⊗ Z) ≫ X ◁ t₁₂ W Y Z ≫ swapLeft X W (Y ⊗ Z)

/-- The endomorphism of the first and the last of four factors. -/
def s₁₄ : W ⊗ X ⊗ Y ⊗ Z ⟶ W ⊗ X ⊗ Y ⊗ Z :=
  swapLeft W X (Y ⊗ Z) ≫ X ◁ t₁₃ W Y Z ≫ swapLeft X W (Y ⊗ Z)

/-- Three factors as the first three of four. -/
def assoc₃ : (W ⊗ X ⊗ Y) ⊗ Z ⟶ W ⊗ X ⊗ Y ⊗ Z :=
  (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom

omit [Preadditive C] [SymmetricCategory C] [InfBraided C] in
instance : Epi (assoc₃ W X Y Z) := by
  unfold assoc₃
  infer_instance

/-- The endomorphism `t₁₂` of the first three of four factors. -/
theorem t₁₂_whiskerRight : t₁₂ W X Y ▷ Z ≫ assoc₃ W X Y Z = assoc₃ W X Y Z ≫ t₁₂ W X (Y ⊗ Z) := by
  unfold t₁₂ assoc₃
  monoidal

/-- The endomorphism `t₂₃` of the first three of four factors. -/
theorem t₂₃_whiskerRight : (W ◁ t X Y) ▷ Z ≫ assoc₃ W X Y Z = assoc₃ W X Y Z ≫ W ◁ t₁₂ X Y Z := by
  unfold t₁₂ assoc₃
  monoidal

/-- The endomorphism `t₁₃` of the first three of four factors. -/
theorem t₁₃_whiskerRight : t₁₃ W X Y ▷ Z ≫ assoc₃ W X Y Z = assoc₃ W X Y Z ≫ s₁₃ W X Y Z := by
  have h {W X : C} :
      swapLeft W X Y ▷ Z ≫ assoc₃ X W Y Z = assoc₃ W X Y Z ≫ swapLeft W X (Y ⊗ Z) := by
    unfold swapLeft assoc₃
    monoidal
  rw [t₁₃, s₁₃, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h,
    ← reassoc_of% h, ← reassoc_of% t₂₃_whiskerRight]

/-- Exchanging the last two of four factors turns `t₁₃` into `t₁₄`. -/
theorem braiding_s₁₄ :
    W ◁ X ◁ (β_ Y Z).hom ≫ s₁₄ W X Z Y = s₁₃ W X Y Z ≫ W ◁ X ◁ (β_ Y Z).hom := by
  rw [s₁₃, s₁₄, whiskerLeft_whiskerLeft_swapLeft_assoc, Category.assoc, Category.assoc,
    ← whiskerLeft_whiskerLeft_swapLeft, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    whiskerLeft_braiding_t₁₃]

/-- The endomorphisms of the pairs of four factors. -/
def strands : Fin 4 → Fin 4 → End (W ⊗ X ⊗ Y ⊗ Z) :=
  ![![0, t₁₂ W X (Y ⊗ Z), s₁₃ W X Y Z, s₁₄ W X Y Z],
    ![t₁₂ W X (Y ⊗ Z), 0, W ◁ t₁₂ X Y Z, W ◁ t₁₃ X Y Z],
    ![s₁₃ W X Y Z, W ◁ t₁₂ X Y Z, 0, W ◁ X ◁ t Y Z],
    ![s₁₄ W X Y Z, W ◁ t₁₃ X Y Z, W ◁ X ◁ t Y Z, 0]]

/-- The family of endomorphisms of the pairs of four factors is symmetric. -/
theorem strands_symm (i j : Fin 4) : strands W X Y Z i j = strands W X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [MonoidalPreadditive C]

/-- The infinitesimal braiding is additive in a product of three factors. -/
theorem t_tensor_tensor :
    t W (X ⊗ Y ⊗ Z) = t₁₂ W X (Y ⊗ Z) + (s₁₃ W X Y Z + s₁₄ W X Y Z) := by
  rw [t_tensor_right, t₁₃, t_tensor_right, s₁₃, s₁₄, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]

/-- The endomorphism `t₁₂` for a product in the middle. -/
theorem t₁₂_tensor_middle : t₁₂ W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom =
    W ◁ (α_ X Y Z).hom ≫ (t₁₂ W X (Y ⊗ Z) + s₁₃ W X Y Z) := by
  have h : W ◁ (α_ X Y Z).hom = (α_ W (X ⊗ Y) Z).inv ≫ assoc₃ W X Y Z := by simp [assoc₃]
  have h' : (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom = assoc₃ W X Y Z := rfl
  rw [t₁₂, Category.assoc, Category.assoc, h', t_tensor_right, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, t₁₂_whiskerRight, t₁₃_whiskerRight, ← Preadditive.comp_add, h,
    Category.assoc]

/-- The endomorphism `t₁₂` for a product on the left. -/
theorem t₁₂_tensor_left : t₁₂ (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom =
    (α_ W X (Y ⊗ Z)).hom ≫ (s₁₃ W X Y Z + W ◁ t₁₂ X Y Z) := by
  have h : (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom = (α_ W X Y).hom ▷ Z ≫ assoc₃ W X Y Z :=
    (MonoidalCategory.pentagon W X Y Z).symm
  have h' : t (W ⊗ X) Y ≫ (α_ W X Y).hom = (α_ W X Y).hom ≫ (t₁₃ W X Y + W ◁ t X Y) := by
    rw [← t_tensor_left, Iso.hom_inv_id_assoc]
  rw [t₁₂, Category.assoc, Category.assoc, h, ← comp_whiskerRight_assoc, h',
    comp_whiskerRight_assoc, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    t₁₃_whiskerRight, t₂₃_whiskerRight, ← Preadditive.comp_add, ← reassoc_of% h,
    Iso.inv_hom_id_assoc]

/-- The endomorphism `t₂₃` for a product in the middle. -/
theorem whiskerLeft_t_tensor_left : (W ◁ t (X ⊗ Y) Z) ≫ W ◁ (α_ X Y Z).hom =
    W ◁ (α_ X Y Z).hom ≫ (W ◁ t₁₃ X Y Z + W ◁ X ◁ t Y Z) := by
  rw [← MonoidalPreadditive.whiskerLeft_add, ← t_tensor_left, ← whiskerLeft_comp,
    ← whiskerLeft_comp, Iso.hom_inv_id_assoc]

/-- The relations for the first, second and third of four factors. -/
theorem infBraidRel₁₂₃ :
    InfBraidRel (t₁₂ W X (Y ⊗ Z)) (s₁₃ W X Y Z) (W ◁ t₁₂ X Y Z) :=
  ((infBraidRel W X Y).map (tensorRight Z)).of_comp (assoc₃ W X Y Z) (t₁₂_whiskerRight W X Y Z)
    (t₁₃_whiskerRight W X Y Z) (t₂₃_whiskerRight W X Y Z)

/-- The relations for the first, second and fourth of four factors. -/
theorem infBraidRel₁₂₄ :
    InfBraidRel (t₁₂ W X (Y ⊗ Z)) (s₁₄ W X Y Z) (W ◁ t₁₃ X Y Z) :=
  (infBraidRel₁₂₃ W X Z Y).of_comp (W ◁ X ◁ (β_ Z Y).hom)
    (whiskerLeft_whiskerLeft_t₁₂ W X (β_ Z Y).hom).symm (braiding_s₁₄ W X Z Y).symm
    (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, whiskerLeft_braiding_t₁₃])

/-- The relations for the second, third and fourth of four factors. -/
theorem infBraidRel₂₃₄ :
    InfBraidRel (W ◁ t₁₂ X Y Z) (W ◁ t₁₃ X Y Z) (W ◁ X ◁ t Y Z) :=
  (infBraidRel X Y Z).map (tensorLeft W)

/-- The relations for the first, third and fourth of four factors. -/
theorem infBraidRel₁₃₄ :
    InfBraidRel (s₁₃ W X Y Z) (s₁₄ W X Y Z) (W ◁ X ◁ t Y Z) :=
  (infBraidRel₂₃₄ X W Y Z).of_comp (swapLeft X W (Y ⊗ Z)) (by simp [s₁₃]) (by simp [s₁₄])
    (whiskerLeft_whiskerLeft_swapLeft _ _ _)

/-- The relation for a pair of the strands and a third one. -/
theorem strands_comm_add (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    strands W X Y Z i j * (strands W X Y Z i l + strands W X Y Z j l) =
      (strands W X Y Z i l + strands W X Y Z j l) * strands W X Y Z i j := by
  have key {a b c : End (W ⊗ X ⊗ Y ⊗ Z)} (h : InfBraidRel a b c) :
      a * (b + c) = (b + c) * a ∧ a * (c + b) = (c + b) * a ∧
      b * (a + c) = (a + c) * b ∧ b * (c + a) = (c + a) * b ∧
      c * (a + b) = (a + b) * c ∧ c * (b + a) = (b + a) * c := by
    rw [add_comm c b, add_comm c a, add_comm b a]
    exact ⟨h.left.symm, h.left.symm, h.middle.symm, h.middle.symm, h.right.symm, h.right.symm⟩
  obtain ⟨_, _, _, _, _, _⟩ := key (infBraidRel₁₂₃ W X Y Z)
  obtain ⟨_, _, _, _, _, _⟩ := key (infBraidRel₁₂₄ W X Y Z)
  obtain ⟨_, _, _, _, _, _⟩ := key (infBraidRel₁₃₄ W X Y Z)
  obtain ⟨_, _, _, _, _, _⟩ := key (infBraidRel₂₃₄ W X Y Z)
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | assumption

/-- Disjoint pairs of the strands commute. -/
theorem strands_comm (i j l m : Fin 4) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) :
    strands W X Y Z i j * strands W X Y Z l m = strands W X Y Z l m * strands W X Y Z i j := by
  have h₁ : W ◁ t₁₂ X Y Z ≫ s₁₄ W X Y Z = s₁₄ W X Y Z ≫ W ◁ t₁₂ X Y Z :=
    comp_comm_of_add (x := t₁₂ W X (Y ⊗ Z) + s₁₃ W X Y Z)
      (by rw [add_assoc, ← t_tensor_tensor, whiskerLeft_t]) (infBraidRel₁₂₃ W X Y Z).right
  have h₂ : W ◁ t₁₃ X Y Z ≫ s₁₃ W X Y Z = s₁₃ W X Y Z ≫ W ◁ t₁₃ X Y Z :=
    comp_comm_of_add (x := t₁₂ W X (Y ⊗ Z) + s₁₄ W X Y Z)
      (by rw [add_assoc, add_comm (s₁₄ W X Y Z), ← t_tensor_tensor, whiskerLeft_t])
      (infBraidRel₁₂₄ W X Y Z).right
  have h₃ : W ◁ X ◁ t Y Z ≫ t₁₂ W X (Y ⊗ Z) = t₁₂ W X (Y ⊗ Z) ≫ W ◁ X ◁ t Y Z :=
    whiskerLeft_whiskerLeft_t₁₂ W X (t Y Z)
  have h₁' := h₁.symm
  have h₂' := h₂.symm
  have h₃' := h₃.symm
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> first
    | exact absurd rfl hij
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | exact absurd rfl hlm
    | exact absurd rfl him
    | exact absurd rfl hjm
    | assumption

end Four

end InfBraided

end FurtherTheorems.EtingofKazhdan
