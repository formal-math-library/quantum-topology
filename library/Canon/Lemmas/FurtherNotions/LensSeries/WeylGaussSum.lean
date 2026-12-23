/-
The Gauss sum of the squares of Weyl's product over the residues of the root lattice.
-/
import Canon.Lemmas.FurtherNotions.LensSeries.GaussForm
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylProductZeros

/-!
# The Gauss sum of the squares of Weyl's product

Let `ζ` be a primitive `p`-th root of unity, `p` an odd prime, and `C` a simply laced Cartan datum
of finite type.  Summed over the residues modulo `p` of the root lattice moved by `ρ`, the squares
of Weyl's product times the powers `ζ ^ (f ((y, y) - (ρ, ρ)) / 2)` give the order of the Weyl group
times a product over the positive roots times an exponential sum of the form.

## Main definitions

* `FurtherNotions.LensSeries.charUnit`: the character `a ↦ ζ ^ a` with values in the units.
* `FurtherNotions.LensSeries.residueForm`: the form of the root lattice modulo `p`.

## Main results

* `FurtherNotions.LensSeries.sum_character_mul_qWeylProduct_sq`
-/

noncomputable section

open Finset OhtsukiGauss QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.LensSeries

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- The value of the character `a ↦ ζ ^ a` as a unit. -/
def charUnit (c : ZMod p) : ℂˣ :=
  Units.mk0 (character hζ c) (AddChar.val_isUnit _ _).ne_zero

/-- The powers of a value of the character. -/
theorem val_charUnit_zpow (c : ZMod p) (n : ℤ) :
    ((charUnit hζ c ^ n : ℂˣ) : ℂ) = character hζ (n * c) := by
  rw [Units.val_zpow_eq_zpow_val, charUnit, Units.val_mk0, ← AddChar.map_zsmul_eq_zpow,
    zsmul_eq_mul]

/-- The square of the value at `1 / 2` is `ζ`. -/
theorem val_charUnit_two_inv_sq (hp2 : p ≠ 2) : ((charUnit hζ 2⁻¹ ^ 2 : ℂˣ) : ℂ) = ζ := by
  rw [← zpow_natCast, val_charUnit_zpow, Nat.cast_ofNat, Int.cast_ofNat,
    mul_inv_cancel₀ (Ring.two_ne_zero (ringChar_ne_two hp2)), character_apply, ZMod.val_one,
    pow_one]

/-- The square of the value at `1 / 2` has the order `p`. -/
theorem orderOf_charUnit_two_inv_sq (hp2 : p ≠ 2) : orderOf (charUnit hζ 2⁻¹ ^ 2) = p := by
  rw [← orderOf_units, val_charUnit_two_inv_sq hζ hp2, ← hζ.eq_orderOf]

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- Weyl's product at a value of the character as a sum over the Weyl group. -/
theorem qWeylProduct_charUnit_eq_sum (hC : C.IsFiniteType) [Fintype C.weylGroup] (c : ZMod p)
    (y : I → ℤ) :
    C.qWeylProduct (charUnit hζ c) y =
      ∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
        character hζ ((C.form C.twoRho ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) : ℤ) * c) := by
  rw [← finsum_weylGroup_zpow_weight_twoRho C _ hC, finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun w _ => ?_
  rw [val_charUnit_zpow, CartanDatum.weight_apply,
    Finsupp.sum_fintype _ _ fun i => by rw [zero_mul]]
  rfl

/-- The form with the sum of the positive roots. -/
theorem form_twoRho_eq_sum (hC : C.IsFiniteType) (y : I → ℤ) :
    C.form C.twoRho y = ∑ β ∈ hC.finite_positiveRoots.toFinset, C.form β y := by
  simp only [form, C.twoRho_apply_of_finite hC.finite_positiveRoots, sum_mul]
  rw [sum_comm]

/-- Weyl's product at `ρ` and a value of the character. -/
theorem qWeylProduct_charUnit_rho (hC : C.IsFiniteType) (c : ZMod p) :
    C.qWeylProduct (charUnit hζ c) C.rho =
      character hζ (-((C.form C.twoRho C.rho : ℤ) * c)) *
        ∏ β ∈ hC.finite_positiveRoots.toFinset,
          (character hζ (2 * (C.form β C.rho : ℤ) * c) - 1) := by
  rw [C.qWeylProduct_eq_prod _ hC, form_twoRho_eq_sum hC, Int.cast_sum, sum_mul, ← sum_neg_distrib,
    ← CyclotomicAdic.map_prod_eq_prod_of_addChar, ← prod_mul_distrib]
  refine prod_congr rfl fun β _ => ?_
  rw [val_charUnit_zpow, val_charUnit_zpow, mul_sub, mul_one, ← AddChar.map_add_eq_mul]
  congr 2
  · ring
  · push_cast
    ring

variable [DecidableEq I] (C)

/-- The form of the root lattice modulo `p`, for a simply laced Cartan datum. -/
def residueForm (p : ℕ) : LinearMap.BilinMap (ZMod p) (I → ZMod p) (ZMod p) :=
  Matrix.toLinearMap₂' (ZMod p) (C.cartan.map (Int.cast : ℤ → ZMod p))

variable {C} (hd : ∀ i, C.d i = 1)
include hd

/-- The form of two elements of the root lattice and its residue. -/
theorem intCast_form_toWeight (β γ : I → ℤ) :
    ((C.form β (C.toWeight γ) : ℤ) : ZMod p) =
      residueForm C p (fun i => (β i : ZMod p)) fun i => (γ i : ZMod p) := by
  rw [residueForm, Matrix.toLinearMap₂'_apply', form, toWeight_eq_mulVec, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [hd i, Matrix.mulVec, dotProduct]

/-- The form modulo `p` is symmetric. -/
theorem residueForm_comm (b c : I → ZMod p) : residueForm C p b c = residueForm C p c b := by
  have h : ∀ x : I → ZMod p, ∃ β : I → ℤ, x = fun i => (β i : ZMod p) := fun x =>
    ⟨fun i => ((x i).val : ℤ), funext fun i => by simp⟩
  obtain ⟨β, rfl⟩ := h b
  obtain ⟨γ, rfl⟩ := h c
  rw [← intCast_form_toWeight hd, ← intCast_form_toWeight hd, form_toWeight_comm]

/-- Completing the square in an exponential sum of the form. -/
theorem sum_character_residueForm_add (hp2 : p ≠ 2) {f : ZMod p} (hf : f ≠ 0) (v : I → ZMod p) :
    ∑ y, character hζ (f / 2 * residueForm C p y y + residueForm C p v y) =
      character hζ (-(residueForm C p v v / (2 * f))) *
        ∑ y, character hζ (f / 2 * residueForm C p y y) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight (f⁻¹ • v)) fun y =>
    character hζ (-(residueForm C p v v / (2 * f))) * character hζ (f / 2 * residueForm C p y y)]
  refine sum_congr rfl fun y _ => ?_
  rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 1
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    residueForm_comm hd y v]
  field_simp
  ring

/-- **The Gauss sum of the squares of Weyl's product.** -/
theorem sum_character_mul_qWeylProduct_sq (hC : C.IsFiniteType) (hp2 : p ≠ 2) {f : ZMod p}
    (hf : f ≠ 0) :
    ∑ b : I → ZMod p, character hζ (f / 2 *
        (C.form (fun i => ((b i).val : ℤ))
          (C.toWeight (fun i => ((b i).val : ℤ)) + C.toWeight C.twoRho) : ℤ)) *
        C.qWeylProduct (charUnit hζ 2⁻¹) (C.toWeight (fun i => ((b i).val : ℤ)) + C.rho) ^ 2 =
      (Nat.card C.weylGroup : ℂ) * (character hζ (-(f * (C.form C.twoRho C.rho : ℤ) / 4)) *
        (∏ β ∈ hC.finite_positiveRoots.toFinset,
          (character hζ (-((C.form β C.rho : ℤ) / f)) - 1)) *
        ∑ b : I → ZMod p, character hζ (f / 2 * residueForm C p b b)) := by
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
  set B := residueForm C p with hB
  set R : ZMod p := ((C.form C.twoRho C.rho : ℤ) : ZMod p) with hR
  have hρ : C.toWeight C.twoRho = (2 : ℤ) • C.rho := by rw [hC.toWeight_twoRho, ofNat_zsmul]
  choose g hg using fun w : C.weylGroup => C.exists_toWeight_eq_apply (w⁻¹).2 (⇑C.twoRho)
  let r : (I → ℤ) → I → ZMod p := fun β => (2 : ZMod p)⁻¹ • fun i => (β i : ZMod p)
  let ε : C.weylGroup → ℂ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ)
  have hform : ∀ (w : C.weylGroup) y,
      C.form C.twoRho ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) = C.form (g w) y := fun w y => by
    rw [← hC.form_apply_of_toWeight_eq (w⁻¹).2 (hg w)]
    congr 1
    exact (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply y
  have hr : ∀ β γ, B (r β) (r γ) = ((C.form β (C.toWeight γ) : ℤ) : ZMod p) / 4 := fun β γ => by
    simp only [r, map_smul, LinearMap.smul_apply, smul_eq_mul, intCast_form_toWeight hd, h4]
    field_simp
    rfl
  have hgg : ∀ w w' : C.weylGroup, B (r (g w)) (r (g w')) =
      ((C.form C.twoRho (((w * w'⁻¹ : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) : ℤ) :
        ZMod p) / 2 := fun w w' => by
    rw [hr, ← hform, hg w', hρ, map_smul, map_smul, form_smul_right, Int.cast_mul, Int.cast_ofNat,
      h4, mul_div_mul_left _ _ h2]
    rfl
  have hself : ∀ w : C.weylGroup, B (r (g w)) (r (g w)) = R / 2 := fun w => by
    rw [hgg, mul_inv_cancel]
    rfl
  have hadd : ∀ b c, B (b + c) (b + c) = B b b + 2 * B b c + B c c := fun b c => by
    simp only [map_add, LinearMap.add_apply, hB, residueForm_comm hd c b]
    ring
  -- Weyl's product at a point of the lattice moved by `ρ`
  have hweyl : ∀ b : I → ZMod p, C.qWeylProduct (charUnit hζ 2⁻¹)
      (C.toWeight (fun i => ((b i).val : ℤ)) + C.rho) =
        ∑ w, ε w * character hζ (B (r (g w)) (b + r C.twoRho)) := fun b => by
    rw [qWeylProduct_charUnit_eq_sum hζ hC]
    refine sum_congr rfl fun w _ => ?_
    rw [hform, form_add_right, map_add, hr, hρ, form_smul_right, h4]
    simp only [r, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hb : b = fun i => (((b i).val : ℤ) : ZMod p) := funext fun i => by simp
    conv_rhs => rw [hb, ← intCast_form_toWeight hd]
    congr 2
    push_cast
    field_simp
  have hexp : ∀ b : I → ZMod p, ((C.form (fun i => ((b i).val : ℤ))
      (C.toWeight (fun i => ((b i).val : ℤ)) + C.toWeight C.twoRho) : ℤ) : ZMod p) =
        B (b + r C.twoRho) (b + r C.twoRho) - R / 2 := fun b => by
    have hb : b = fun i => (((b i).val : ℤ) : ZMod p) := funext fun i => by simp
    have hbr : B b (r C.twoRho) = ((C.form (fun i => ((b i).val : ℤ)) C.rho : ℤ) : ZMod p) := by
      conv_lhs => rw [hb]
      simp only [r, map_smul, smul_eq_mul]
      rw [← intCast_form_toWeight hd, hρ, form_smul_right, Int.cast_mul, Int.cast_ofNat,
        inv_mul_cancel_left₀ h2]
    have hbb : B b b = ((C.form (fun i => ((b i).val : ℤ))
        (C.toWeight fun i => ((b i).val : ℤ)) : ℤ) : ZMod p) := by
      rw [intCast_form_toWeight hd, ← hb]
    rw [hadd, hbr, hbb, hr, hρ, form_add_right, form_smul_right, form_smul_right, h4]
    push_cast
    field_simp
    ring
  have hcols : ∀ w' : C.weylGroup, ∑ w, ε w * ε w' *
      character hζ (-(B (r (g w) + r (g w')) (r (g w) + r (g w')) / (2 * f))) =
        ∏ β ∈ hC.finite_positiveRoots.toFinset,
          (character hζ (-((C.form β C.rho : ℤ) / f)) - 1) := fun w' => by
    rw [← Equiv.sum_comp (Equiv.mulRight w')]
    have hprod := qWeylProduct_charUnit_rho hζ hC (-(2 * f)⁻¹)
    rw [qWeylProduct_charUnit_eq_sum hζ hC] at hprod
    have hψ : ∀ u : C.weylGroup, ε (Equiv.mulRight w' u) * ε w' *
        character hζ (-(B (r (g (Equiv.mulRight w' u)) + r (g w'))
          (r (g (Equiv.mulRight w' u)) + r (g w')) / (2 * f))) =
        character hζ (-(R / (2 * f))) * (ε u * character hζ
          ((C.form C.twoRho ((u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) : ℤ) * (-(2 * f)⁻¹))) :=
      fun u => by
        have hε : ε (u * w') * ε w' = ε u := by
          simp only [ε, Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul]
          rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
            Int.cast_one, mul_one]
        rw [Equiv.coe_mulRight, hε, hadd, hself, hself, hgg, mul_inv_cancel_right, mul_left_comm,
          ← AddChar.map_add_eq_mul]
        congr 2
        field_simp
        ring
    rw [sum_congr rfl fun u _ => hψ u, ← mul_sum, hprod, ← mul_assoc, ← AddChar.map_add_eq_mul]
    have h0 : -(R / (2 * f)) + -(R * -(2 * f)⁻¹) = 0 := by ring
    rw [h0, AddChar.map_zero_eq_one, one_mul]
    refine prod_congr rfl fun β _ => ?_
    congr 2
    field_simp
  calc _ = ∑ y : I → ZMod p, character hζ (f / 2 * (B y y - R / 2)) *
        (∑ w, ε w * character hζ (B (r (g w)) y)) ^ 2 := by
        exact Fintype.sum_equiv (Equiv.addRight (r C.twoRho)) _ _ fun b => by
          rw [hexp, hweyl, Equiv.coe_addRight]
    _ = character hζ (-(f * R / 4)) * ∑ w', ∑ w, ε w * ε w' *
        ∑ y, character hζ (f / 2 * B y y + B (r (g w) + r (g w')) y) := by
        simp only [mul_sum, sq, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun w' _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
        have h : f / 2 * (B y y - R / 2) = -(f * R / 4) + f / 2 * B y y := by
          rw [h4]
          field_simp
          ring
        rw [h, map_add B, LinearMap.add_apply]
        simp only [AddChar.map_add_eq_mul]
        ring
    _ = _ := by
        rw [sum_congr rfl fun w' _ => sum_congr rfl fun w _ => by
          rw [sum_character_residueForm_add hζ hd hp2 hf, ← mul_assoc]]
        rw [sum_congr rfl fun w' _ => (sum_mul ..).symm.trans (congrArg (· * _) (hcols w')),
          sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        ring

end FurtherNotions.LensSeries

end
