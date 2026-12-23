import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Delooping
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Lines of a fermion

A fermion in a braided category has two lines, the unit and the fermion, indexed by bits. An object
has a charge when its double braiding with the fermion is a sign. Given a central involution of a
group, the objects of charge `e` are steps from `k` to its translate by the power `e` of the
involution.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionLines`: the lines with their products.
* `FurtherProofs.EmergentFermions.FermionLines.HasCharge`: the charge of an object.
* `FurtherProofs.EmergentFermions.CentralInvolution`: central elements of order at most two.
* `FurtherProofs.EmergentFermions.FermionLines.steps`: the steps.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

theorem bit_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  revert e
  decide

/-- The sign of a bit. -/
def sign (e : ZMod 2) : ℂ := if e = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := if_pos rfl

@[simp] theorem sign_one : sign 1 = -1 := if_neg one_ne_zero

theorem sign_add (e e' : ZMod 2) : sign (e + e') = sign e * sign e' := by
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;>
    simp [CharTwo.add_self_eq_zero]

theorem sign_ne_zero (e : ZMod 2) : sign e ≠ 0 := by
  obtain rfl | rfl := bit_cases e <;> simp

theorem sign_mul_self (e : ZMod 2) : sign e * sign e = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero, sign_zero]

section Lines

variable (M : Type u) [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- The lines of a fermion: the unit and the fermion, with their products. -/
structure FermionLines where
  /-- The line of a bit. -/
  line : ZMod 2 → M
  /-- The line of zero is the unit. -/
  unit : 𝟙_ M ≅ line 0
  /-- The product of two lines. -/
  mul {a b c : ZMod 2} (h : a + b = c) : line a ⊗ line b ≅ line c
  mul_assoc {a b c ab bc abc : ZMod 2} (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
    (h₄ : a + bc = abc) :
    (mul h₁).hom ▷ line c ≫ (mul h₂).hom =
      (α_ (line a) (line b) (line c)).hom ≫ line a ◁ (mul h₃).hom ≫ (mul h₄).hom
  unit_mul (a : ZMod 2) : unit.hom ▷ line a ≫ (mul (zero_add a)).hom = (λ_ (line a)).hom
  mul_unit (a : ZMod 2) : line a ◁ unit.hom ≫ (mul (add_zero a)).hom = (ρ_ (line a)).hom
  braiding {a b c : ZMod 2} (h : a + b = c) (h' : b + a = c) :
    (β_ (line a) (line b)).hom ≫ (mul h').hom = sign (a * b) • (mul h).hom

variable {M} (F : FermionLines M)

namespace FermionLines

/-- The charge of an object is the sign of its double braiding with the fermion. -/
def HasCharge (e : ZMod 2) (X : M) : Prop :=
  (β_ X (F.line 1)).hom ≫ (β_ (F.line 1) X).hom = sign e • 𝟙 (X ⊗ F.line 1)

theorem hasCharge_unit : F.HasCharge 0 (𝟙_ M) := by
  simp [HasCharge]

theorem braiding_comp_braiding (a b : ZMod 2) :
    (β_ (F.line a) (F.line b)).hom ≫ (β_ (F.line b) (F.line a)).hom = 𝟙 _ := by
  rw [← cancel_mono (F.mul (c := a + b) rfl).hom, Category.assoc, F.braiding (add_comm b a) rfl,
    Linear.comp_smul, F.braiding rfl (add_comm b a), smul_smul, mul_comm b a, sign_mul_self,
    one_smul, Category.id_comp]

theorem hasCharge_line (a : ZMod 2) : F.HasCharge 0 (F.line a) := by
  rw [HasCharge, F.braiding_comp_braiding, sign_zero, one_smul]

variable {F}

theorem HasCharge.tensor [MonoidalPreadditive M] [MonoidalLinear ℂ M] {X Y : M} {e e' : ZMod 2}
    (hX : F.HasCharge e X) (hY : F.HasCharge e' Y) : F.HasCharge (e + e') (X ⊗ Y) := by
  unfold HasCharge at *
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hX, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hY, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id, smul_smul,
    sign_add]

end FermionLines

end Lines

/-- A central element of order at most two. -/
structure CentralInvolution (K : Type w) [Group K] where
  /-- The element. -/
  elt : K
  mul_self : elt * elt = 1
  comm (k : K) : k * elt = elt * k

namespace CentralInvolution

variable {K : Type w} [Group K] (c : CentralInvolution K)

/-- The multiplication by a power of the involution. -/
def shift (e : ZMod 2) (k : K) : K := if e = 0 then k else c.elt * k

@[simp] theorem shift_zero (k : K) : c.shift 0 k = k := if_pos rfl

@[simp] theorem shift_one (k : K) : c.shift 1 k = c.elt * k := if_neg one_ne_zero

theorem shift_shift (e e' : ZMod 2) (k : K) : c.shift e' (c.shift e k) = c.shift (e + e') k := by
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;>
    simp [← mul_assoc, c.mul_self, CharTwo.add_self_eq_zero]

theorem shift_mul_shift (e e' : ZMod 2) (k l : K) :
    c.shift e k * c.shift e' l = c.shift (e + e') (k * l) := by
  rw [← c.shift_shift]
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;>
    simp [← mul_assoc, c.comm]

end CentralInvolution

section Zero

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M] [MonoidalPreadditive M]

theorem isZero_tensor_left {X : M} (h : IsZero X) (Y : M) : IsZero (X ⊗ Y) :=
  (tensorRight Y).map_isZero h

theorem isZero_tensor_right {Y : M} (X : M) (h : IsZero Y) : IsZero (X ⊗ Y) :=
  (tensorLeft X).map_isZero h

end Zero

section Steps

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- The objects of charge `e` are the steps from `k` to its translate by the power `e` of the
involution; zero objects are steps between any two elements. -/
def FermionLines.steps (F : FermionLines M) {K : Type w} [Group K] (c : CentralInvolution K) :
    StepRelation M K where
  IsStep k l X := IsZero X ∨ ∃ e, F.HasCharge e X ∧ l = c.shift e k
  unit k := .inr ⟨0, F.hasCharge_unit, (c.shift_zero k).symm⟩
  comp := by
    rintro k l m X Y (hX | ⟨e, hX, rfl⟩) hY
    · exact .inl (isZero_tensor_left hX Y)
    · obtain hY | ⟨e', hY, rfl⟩ := hY
      · exact .inl (isZero_tensor_right X hY)
      · exact .inr ⟨e + e', hX.tensor hY, c.shift_shift e e' k⟩
  tensor := by
    rintro k k' l l' X Y (hX | ⟨e, hX, rfl⟩) hY
    · exact .inl (isZero_tensor_left hX Y)
    · obtain hY | ⟨e', hY, rfl⟩ := hY
      · exact .inl (isZero_tensor_right X hY)
      · exact .inr ⟨e + e', hX.tensor hY, c.shift_mul_shift e e' k l⟩

end Steps

end FurtherProofs.EmergentFermions
