/-
Morphisms of a monoidal category times endomorphisms of the unit object.
-/
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Order.Units

/-!
# The scalars of a monoidal category

The endomorphisms of the unit object of a monoidal category act on all morphisms. In a braided
category they can be moved out of tensor products. On an invertible object every endomorphism is a
multiple of the identity by exactly one of them.

## Main definitions

* `AdditionalLemmas.Hennings.scale w f`: the morphism `f` times the scalar `w`.
* `AdditionalLemmas.Hennings.exchangeUnit L`: the scalar with which two factors `L` change places.
* `AdditionalLemmas.Hennings.signScalar L s`: the scalar of a sign `s`, which is `1` or the scalar of the
  exchange.
* `AdditionalLemmas.Hennings.powScalar φ`: the scalar by which an endomorphism of a tensor power acts.

## Main results

* `AdditionalLemmas.Hennings.existsUnique_scale`: endomorphisms of invertible objects are scalars.
-/

open CategoryTheory MonoidalCategory Kuperberg

universe v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z W : C}

/-- The morphism `f` times the scalar `w`, an endomorphism of the unit object. -/
def scale (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ w ▷ X ≫ (λ_ X).hom ≫ f

/-- A multiple of a morphism before another morphism. -/
@[reassoc (attr := simp)]
theorem scale_comp (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    scale w f ≫ g = scale w (f ≫ g) := by
  simp [scale]

/-- A multiple of a morphism after another morphism. -/
@[reassoc (attr := simp)]
theorem comp_scale (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ scale w g = scale w (f ≫ g) := by
  rw [scale, scale, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc]

/-- The unit of the scalars. -/
@[simp]
theorem scale_one (f : X ⟶ Y) : scale (𝟙 _) f = f := by
  simp [scale]

/-- Two scalars one after the other. -/
@[simp]
theorem scale_scale (w w' : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) : scale w (scale w' f) = scale (w ≫ w') f := by
  simp [scale]

/-- A scalar times a morphism from the unit object. -/
theorem scale_unit (w : 𝟙_ C ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ X) : scale w f = w ≫ f := by
  rw [scale, unitors_inv_equal, unitors_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- A scalar times a morphism to the unit object. -/
theorem scale_toUnit (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ 𝟙_ C) : scale w f = f ≫ w := by
  rw [← Category.comp_id f, ← comp_scale, scale_unit, Category.comp_id, Category.comp_id]

/-- The endomorphisms of the unit object commute. -/
theorem unit_comm (w w' : 𝟙_ C ⟶ 𝟙_ C) : w ≫ w' = w' ≫ w :=
  (scale_unit w w').symm.trans (scale_toUnit w w')

/-- The endomorphisms of the unit object commute: the first of three factors. -/
theorem endUnit_left_comm (a b c : End (𝟙_ C)) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, ← mul_assoc, End.mul_def b a, End.mul_def a b, unit_comm]

/-- The endomorphism `w` of the unit object in the opposite category. -/
def opEnd (w : End (𝟙_ C)) : End (𝟙_ Cᵒᵖ) := Quiver.Hom.op (w : 𝟙_ C ⟶ 𝟙_ C)

/-- Scalars are equal if they are equal in the opposite category. -/
theorem opEnd_inj {w w' : End (𝟙_ C)} : opEnd w = opEnd w' ↔ w = w' :=
  Quiver.Hom.op_inj.eq_iff

/-- Products of scalars in the opposite category. -/
theorem opEnd_mul (w w' : End (𝟙_ C)) : opEnd (w * w') = opEnd w * opEnd w' := by
  rw [End.mul_def, End.mul_def, unit_comm w' w]
  rfl

/-- A scalar can be moved out of a tensor product with an object on the right. -/
@[simp]
theorem scale_whiskerRight (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (Z : C) :
    scale w f ▷ Z = scale w (f ▷ Z) := by
  simp only [scale]
  monoidal

/-- Two equal multiples of the identity of an invertible object. -/
theorem scale_injective (hX : ∃ X' : C, Nonempty (X ⊗ X' ≅ 𝟙_ C)) {w w' : 𝟙_ C ⟶ 𝟙_ C}
    (h : scale w (𝟙 X) = scale w' (𝟙 X)) : w = w' := by
  obtain ⟨X', ⟨i⟩⟩ := hX
  refine Supplements.TypedSystem.eq_of_whiskerRight_eq i ?_
  rw [← cancel_mono (λ_ X).hom, ← cancel_epi (λ_ X).inv]
  simpa [scale] using h

section Braided

variable [SymmetricCategory C]

/-- A scalar can be moved out of a tensor product with an object on the left. -/
@[simp]
theorem whiskerLeft_scale (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (Z : C) :
    Z ◁ scale w f = scale w (Z ◁ f) := by
  rw [← cancel_mono (β_ Z Y).hom, BraidedCategory.braiding_naturality_right, scale_whiskerRight,
    comp_scale, scale_comp, BraidedCategory.braiding_naturality_right]

/-- A scalar beside an object. -/
theorem whiskerLeft_unit (w : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ◁ w = scale w (𝟙 (X ⊗ 𝟙_ C)) := by
  have h := whiskerLeft_scale w (𝟙 (𝟙_ C)) X
  rwa [scale_unit, Category.comp_id, whiskerLeft_id] at h

omit [SymmetricCategory C] in
/-- A scalar can be moved out of a tensor product of morphisms, from the left factor. -/
@[simp]
theorem scale_tensorHom (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (g : Z ⟶ W) :
    (scale w f ⊗ₘ g) = scale w (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, scale_whiskerRight, scale_comp]

/-- A scalar can be moved out of a tensor product of morphisms, from the right factor. -/
@[simp]
theorem tensorHom_scale (w : 𝟙_ C ⟶ 𝟙_ C) (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ scale w g) = scale w (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, whiskerLeft_scale, comp_scale]

/-- Tensoring with an invertible object is full: every morphism between two products with the object
comes from a morphism between the other factors. -/
theorem exists_whiskerRight_eq {L L' : C} (i : L ⊗ L' ≅ 𝟙_ C) (f : X ⊗ L ⟶ Y ⊗ L) :
    ∃ g : X ⟶ Y, g ▷ L = f := by
  refine ⟨(ρ_ X).inv ≫ X ◁ i.inv ≫ (α_ X L L').inv ≫ f ▷ L' ≫ (α_ Y L L').hom ≫ Y ◁ i.hom ≫
    (ρ_ Y).hom, ?_⟩
  generalize hg : (ρ_ X).inv ≫ X ◁ i.inv ≫ (α_ X L L').inv ≫ f ▷ L' ≫ (α_ Y L L').hom ≫
    Y ◁ i.hom ≫ (ρ_ Y).hom = g
  have h : g ▷ (L ⊗ L') = (α_ X L L').inv ≫ f ▷ L' ≫ (α_ Y L L').hom := by
    rw [← cancel_mono (Y ◁ i.hom), ← whisker_exchange, ← cancel_mono (ρ_ Y).hom, Category.assoc,
      rightUnitor_naturality, ← hg]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  refine Supplements.TypedSystem.eq_of_whiskerRight_eq (β_ L' L ≪≫ i) ?_
  rw [whiskerRight_tensor] at h
  simpa using h

/-- **Endomorphisms of an invertible object are scalars.** -/
theorem existsUnique_scale (hX : ∃ X' : C, Nonempty (X ⊗ X' ≅ 𝟙_ C)) (f : X ⟶ X) :
    ∃! w : 𝟙_ C ⟶ 𝟙_ C, f = scale w (𝟙 X) := by
  obtain ⟨X', ⟨i⟩⟩ := id hX
  obtain ⟨w, hw⟩ := exists_whiskerRight_eq i ((λ_ X).hom ≫ f ≫ (λ_ X).inv)
  have h : f = scale w (𝟙 X) := by
    rw [scale, reassoc_of% hw]
    simp
  exact ⟨w, h, fun w' hw' => scale_injective hX (hw'.symm.trans h)⟩

end Braided

/-- The product of two invertible objects is invertible. -/
theorem exists_inverse_tensorObj (hX : ∃ X' : C, Nonempty (X ⊗ X' ≅ 𝟙_ C))
    (hY : ∃ Y' : C, Nonempty (Y ⊗ Y' ≅ 𝟙_ C)) :
    ∃ Z : C, Nonempty ((X ⊗ Y) ⊗ Z ≅ 𝟙_ C) := by
  obtain ⟨X', ⟨i⟩⟩ := hX
  obtain ⟨Y', ⟨j⟩⟩ := hY
  exact ⟨Y' ⊗ X', ⟨α_ X Y (Y' ⊗ X') ≪≫ whiskerLeftIso X ((α_ Y Y' X').symm ≪≫
    whiskerRightIso j X' ≪≫ λ_ X') ≪≫ i⟩⟩

section Exchange

variable [SymmetricCategory C]

open scoped Classical in
/-- The scalar with which two factors `L` change places. -/
noncomputable def exchangeUnit (L : C) : (End (𝟙_ C))ˣ :=
  if h : ∃ u : (End (𝟙_ C))ˣ, (β_ L L).hom = scale (u : End (𝟙_ C)) (𝟙 (L ⊗ L)) then h.choose
  else 1

/-- The scalar of a sign: `1`, or the scalar with which two factors `L` change places. -/
noncomputable def signScalar (L : C) (s : ℤˣ) : End (𝟙_ C) :=
  if s = 1 then 1 else ((exchangeUnit L : (End (𝟙_ C))ˣ) : End (𝟙_ C))

/-- The scalar of the sign `1`. -/
@[simp]
theorem signScalar_one {L : C} : signScalar L 1 = 1 := if_pos rfl

/-- The scalar of the sign `-1`. -/
theorem signScalar_neg_one {L : C} :
    signScalar L (-1) = ((exchangeUnit L : (End (𝟙_ C))ˣ) : End (𝟙_ C)) := if_neg (by decide)

variable {L : C} (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))

include hL

/-- The symmetry of two factors `L` is a scalar. -/
theorem braiding_eq : (β_ L L).hom = scale (signScalar L (-1)) (𝟙 (L ⊗ L)) := by
  have hL' := exists_inverse_tensorObj hL hL
  obtain ⟨w, hw, -⟩ := existsUnique_scale hL' (β_ L L).hom
  have h2 : w ≫ w = 𝟙 _ := by
    refine scale_injective hL' ?_
    rw [← scale_scale, ← hw, ← Category.comp_id (β_ L L).hom, ← comp_scale, ← hw,
      SymmetricCategory.symmetry, scale_one]
  have h : ∃ u : (End (𝟙_ C))ˣ, (β_ L L).hom = scale (u : End (𝟙_ C)) (𝟙 (L ⊗ L)) :=
    ⟨⟨w, w, h2, h2⟩, hw⟩
  rw [signScalar_neg_one, exchangeUnit, dif_pos h]
  exact h.choose_spec

/-- The scalars of two signs. -/
@[reassoc]
theorem signScalar_comp (s s' : ℤˣ) :
    signScalar L s ≫ signScalar L s' = signScalar L (s * s') := by
  have h2 : signScalar L (-1) ≫ signScalar L (-1) = 𝟙 _ := by
    refine scale_injective (exists_inverse_tensorObj hL hL) ?_
    rw [← scale_scale, ← braiding_eq hL, ← Category.comp_id (β_ L L).hom, ← comp_scale,
      ← braiding_eq hL, SymmetricCategory.symmetry, scale_one]
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [signScalar_one, one_mul]
    exact Category.id_comp _
  obtain rfl | rfl := Int.units_eq_one_or s'
  · rw [signScalar_one, mul_one]
    exact Category.comp_id _
  · rw [h2, neg_mul_neg, one_mul, signScalar_one]
    rfl

end Exchange

section Powers

variable {L : C}

/-- The tensor powers of an invertible object are invertible. -/
theorem exists_inverse_tensorPow (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) (n : ℕ) :
    ∃ Z : C, Nonempty (tensorPow L n ⊗ Z ≅ 𝟙_ C) := by
  induction n with
  | zero => exact ⟨𝟙_ C, ⟨λ_ (𝟙_ C)⟩⟩
  | succ n ih => exact exists_inverse_tensorObj hL ih

open scoped Classical in
/-- The scalar by which a morphism between two tensor powers of `L` with the same number of factors
acts; `0` for a morphism which is not a multiple of the identity. -/
noncomputable def powScalar [Preadditive C] {n m : ℕ} (φ : tensorPow L n ⟶ tensorPow L m) :
    𝟙_ C ⟶ 𝟙_ C :=
  if h : ∃ (w : 𝟙_ C ⟶ 𝟙_ C) (e : n = m), φ = scale w (eqToHom (congrArg (tensorPow L) e)) then
    h.choose else 0

variable [Preadditive C] (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) {n m : ℕ}

/-- The scalar of a morphism between tensor powers with different numbers of factors is `0`. -/
theorem powScalar_of_ne (h : n ≠ m) (φ : tensorPow L n ⟶ tensorPow L m) : powScalar φ = 0 :=
  dif_neg fun ⟨_, e, _⟩ => h e

include hL

/-- The scalar of a multiple of the identity. -/
theorem powScalar_eq {φ : tensorPow L n ⟶ tensorPow L m} {w : 𝟙_ C ⟶ 𝟙_ C} (e : n = m)
    (h : φ = scale w (eqToHom (congrArg (tensorPow L) e))) : powScalar φ = w := by
  subst e
  have h' : ∃ (w : 𝟙_ C ⟶ 𝟙_ C) (e : n = n), φ = scale w (eqToHom (congrArg (tensorPow L) e)) :=
    ⟨w, rfl, h⟩
  rw [powScalar, dif_pos h']
  obtain ⟨_, h''⟩ := h'.choose_spec
  exact scale_injective (exists_inverse_tensorPow hL n) (h''.symm.trans h)

variable [SymmetricCategory C]

/-- An endomorphism of a tensor power is given by its scalar. -/
theorem eq_scale_powScalar (φ : tensorPow L n ⟶ tensorPow L m) (e : n = m) :
    φ = scale (powScalar φ) (eqToHom (congrArg (tensorPow L) e)) := by
  subst e
  obtain ⟨w, hw, -⟩ := existsUnique_scale (exists_inverse_tensorPow hL n) φ
  rwa [powScalar_eq hL rfl hw]

/-- A scalar times a morphism has the product of the two scalars. -/
theorem powScalar_scale (w : 𝟙_ C ⟶ 𝟙_ C) (φ : tensorPow L n ⟶ tensorPow L m) :
    powScalar (scale w φ) = w ≫ powScalar φ := by
  by_cases e : n = m
  · refine powScalar_eq hL e ?_
    rw [← scale_scale, ← eq_scale_powScalar hL φ e]
  · rw [powScalar_of_ne e, powScalar_of_ne e, Limits.comp_zero]

end Powers

end AdditionalLemmas.Hennings
