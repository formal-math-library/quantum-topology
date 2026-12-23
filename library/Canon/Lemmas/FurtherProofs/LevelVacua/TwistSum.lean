/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusion
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.RowOrthogonality

/-!
# The Gauss sum of the twists

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a positive level.  The function
`q(y) = exp (π i (y, y) / ℓ)` of the weights is quadratic for the character `exp (2 π i (x, y) / ℓ)`
and invariant under the Weyl group and the translations.  So the square norm of its Gauss sum is the
number of the classes of the weights, and completing the square in the sum of `q |A_ρ|²` gives the
sum of the twists of the labels of level `k` with the projector traces as weights.

* `FurtherProofs.LevelVacua.twist`: the twist of a label.
* `FurtherProofs.LevelVacua.norm_sum_twist_mul_projectorTrace_sq`: the Gauss sum.
-/

noncomputable section

open QuantumGroup QuantumGroup.CartanDatum

namespace Verlinde.AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ℓ : ℕ}

variable (C ℓ) in
/-- The quadratic function `exp (π i (y, y) / ℓ)` of the weights. -/
def gaussian (y : I → ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (C.scaledWeightForm y y : ℂ) /
    (C.lacingNumber * ℓ * C.index))

/-- The conjugate of a value of the quadratic function is its inverse. -/
theorem conj_gaussian_mul (y : I → ℤ) :
    (starRingEnd ℂ) (gaussian C ℓ y) * gaussian C ℓ y = 1 := by
  rw [gaussian, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
  refine congrArg Complex.exp ?_
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast]
  ring

/-- The values of the quadratic function have norm one. -/
theorem norm_gaussian (y : I → ℤ) : ‖gaussian C ℓ y‖ = 1 := by
  have h := conj_gaussian_mul (C := C) (ℓ := ℓ) y
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)

/-- The quadratic function is invariant under the Weyl group. -/
theorem gaussian_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (y : I → ℤ) :
    gaussian C ℓ (w y) = gaussian C ℓ y := by
  rw [gaussian, gaussian, C.scaledWeightForm_apply_apply_of_mem_weylGroup hw]

variable (hC : C.IsSimple)

include hC

/-- The quadratic function has the character for its bilinear one. -/
theorem gaussian_add (x y : I → ℤ) :
    gaussian C ℓ (x + y) = gaussian C ℓ x * gaussian C ℓ y * character C ℓ x y := by
  rw [gaussian, gaussian, gaussian, character, ← Complex.exp_add, ← Complex.exp_add,
    hC.rootNorm_highestRoot, scaledWeightForm_add_left, scaledWeightForm_add_right,
    scaledWeightForm_add_right, C.scaledWeightForm_comm y x]
  refine congrArg Complex.exp ?_
  push_cast
  ring

/-- The quadratic function is trivial on the translations of the affine Weyl group. -/
theorem gaussian_eq_one (hℓ : 0 < ℓ) {t : I → ℤ}
    (ht : t ∈ C.linkageShifts (C.lacingNumber * ℓ)) : gaussian C ℓ t = 1 := by
  obtain ⟨c, hc, rfl⟩ := (mem_linkageShifts_iff (d_dvd_lacingNumber_mul hC)).1 ht
  choose n hn using hc
  choose e he using fun i => Int.natCast_dvd_natCast.2 (d_dvd_lacingNumber_mul (ℓ := ℓ) hC i)
  have hce (i) : c i = n i * e i := by
    refine mul_right_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') ?_
    rw [hn, he i]
    ring
  have hsymm (i j) : C.cartan i j * e j = C.cartan j i * e i := by
    refine mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.2 (C.d_pos i).ne')
      (Int.natCast_ne_zero.2 (C.d_pos j).ne')) ?_
    have := C.symm i j
    linear_combination (-(C.d i : ℤ) * C.cartan i j) * he j + (C.d j : ℤ) * C.cartan j i * he i +
      ((C.lacingNumber * ℓ : ℕ) : ℤ) * this
  obtain ⟨r, hr⟩ : (2 : ℤ) ∣ ∑ i, ∑ j, n i * (n j * (C.cartan i j * e j)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    rw [← Finset.sum_product', Int.cast_sum]
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h => hp ?_)
      (fun p _ => Finset.mem_univ _) fun p _ => p.swap_swap
    · rw [Prod.fst_swap, Prod.snd_swap, hsymm, mul_left_comm]
      exact CharTwo.add_self_eq_zero _
    · obtain ⟨i, j⟩ := p
      obtain rfl : j = i := congrArg Prod.fst h
      rw [C.cartan_diag]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      ring
  have hform : C.form c (C.toWeight c) = C.lacingNumber * ℓ * (2 * r) := by
    rw [← hr, form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hn, toWeight_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hce]
    push_cast
    ring
  have hm : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  rw [gaussian, scaledWeightForm_toWeight_left, hform, Complex.exp_eq_one_iff]
  refine ⟨r, ?_⟩
  push_cast
  field_simp

/-- A weight with trivial character is a translation of the affine Weyl group. -/
theorem mem_linkageShifts_of_character_eq_one (hℓ : C.dualCoxeterNumber ≤ ℓ) {t : I → ℤ}
    (ht : ∀ y, character C ℓ t y = 1) : t ∈ C.linkageShifts (C.lacingNumber * ℓ) := by
  have hℓ' : 0 < ℓ := lt_of_lt_of_le (Nat.succ_pos _) hℓ
  have h0 : (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * ℓ) :=
    hC.zero_mem_alcove (fun h => absurd (dvd_mul_right _ _) h) fun _ => by
      rwa [Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos]
  have hρ := (mem_alcove_iff_forall_wallValue_pos hC 0).1 h0
  rw [zero_add] at hρ
  have hreg : C.IsRegularAt (C.lacingNumber * ℓ) t := by
    refine isRegularAt_of_alternant_ne_zero hC hℓ' (x := C.rho) ?_
    rw [add_comm, alternant_add_of_character_eq_one ht]
    exact alternant_rho_ne_zero hC hρ
  obtain ⟨z, hz, w, hw, c, hc, hwc⟩ := IsSimple.exists_mem_alcove_isLinkedAt C hC h0 hreg
  have hc' : C.toWeight c ∈ C.linkageShifts (C.lacingNumber * ℓ) :=
    (mem_linkageShifts_iff (d_dvd_lacingNumber_mul hC)).2 ⟨c, hc, rfl⟩
  have hwt (y) : character C ℓ (w t) y = 1 := by
    have h := character_apply_apply ℓ hw t (w.symm y)
    rwa [w.apply_symm_apply, ht] at h
  obtain ⟨rfl, h⟩ := eq_of_character_eq hC (one_mem _) hw
    ((mem_alcove_iff_forall_wallValue_pos hC z).1 hz) hρ fun y => by
      rw [LinearEquiv.coe_one, id_eq, hwc, map_add, character_add, character_add, hwt, one_mul,
        character_eq_one_of_mem_linkageShifts hC hℓ' hc', mul_one]
  rw [h, LinearEquiv.coe_one, id_eq, add_right_comm, right_eq_add] at hwc
  exact (Submodule.neg_mem_iff _).1 (eq_neg_of_add_eq_zero_right hwc ▸ hc')

/-- Translations do not change the sum of the quadratic function over the classes. -/
theorem sum_gaussian_add (hℓ : 0 < ℓ) [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))]
    (v : I → ℤ) :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ (g.out + v) =
      ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out := by
  refine Fintype.sum_equiv (Equiv.addRight (Submodule.Quotient.mk v)) _ _ fun g => ?_
  have h : g.out + v - (g + Submodule.Quotient.mk v).out ∈
      C.linkageShifts (C.lacingNumber * ℓ) := by
    refine (Submodule.Quotient.eq _).1 (.trans ?_ (Quotient.out_eq _).symm)
    exact congrArg (· + Submodule.Quotient.mk (p := C.linkageShifts (C.lacingNumber * ℓ)) v)
      (Quotient.out_eq g)
  rw [Equiv.coe_addRight, ← sub_add_cancel (g.out + v) (g + Submodule.Quotient.mk v).out,
    gaussian_add hC, gaussian_eq_one hC hℓ h, character_eq_one_of_mem_linkageShifts hC hℓ h,
    one_mul, mul_one]

/-- **The Gauss sum** of the quadratic function over the classes of the weights. -/
theorem sum_gaussian_mul_conj (hℓ : C.dualCoxeterNumber ≤ ℓ)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))] :
    (∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out) *
        (starRingEnd ℂ) (∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ),
          gaussian C ℓ g.out) =
      Nat.card ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) := by
  classical
  have hℓ' : 0 < ℓ := lt_of_lt_of_le (Nat.succ_pos _) hℓ
  have h (x : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) :
      (∀ y, character C ℓ x.out y = 1) ↔ x = 0 := by
    have hx : x.out ∈ C.linkageShifts (C.lacingNumber * ℓ) ↔ x = 0 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact Eq.congr_left (Quotient.out_eq x)
    exact ⟨fun h => hx.1 (mem_linkageShifts_of_character_eq_one hC hℓ h),
      fun h => character_eq_one_of_mem_linkageShifts hC hℓ' (hx.2 h)⟩
  rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl fun y _ => by
    rw [← sum_gaussian_add hC hℓ' y.out, Finset.sum_mul], Finset.sum_comm]
  have hterm (x y : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) :
      gaussian C ℓ (x.out + y.out) * (starRingEnd ℂ) (gaussian C ℓ y.out) =
        gaussian C ℓ x.out * character C ℓ x.out y.out := by
    rw [gaussian_add hC]
    linear_combination (gaussian C ℓ x.out * character C ℓ x.out y.out) *
      conj_gaussian_mul (C := C) (ℓ := ℓ) y.out
  simp only [hterm, ← Finset.mul_sum, sum_character hC hℓ', h]
  rw [Finset.sum_eq_single 0 (fun x _ hx => by rw [if_neg hx, mul_zero]) (by simp), if_pos rfl,
    gaussian_eq_one hC hℓ' ((Submodule.Quotient.mk_eq_zero _).1 (Quotient.out_eq _)), one_mul]

/-- **Completing the square**: the sum of the quadratic function times the square norm of the
alternant of `ρ` over the alcove is a Gauss sum. -/
theorem sum_gaussian_mul_alternant (hℓ : C.dualCoxeterNumber ≤ ℓ)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))] {A : Finset (I → ℤ)}
    (hA : ∀ x, x ∈ A ↔ x ∈ C.alcove (C.lacingNumber * ℓ)) :
    ∑ x ∈ A, gaussian C ℓ (x + C.rho) * (alternant C ℓ C.rho (x + C.rho) *
        (starRingEnd ℂ) (alternant C ℓ C.rho (x + C.rho))) =
      (starRingEnd ℂ) (gaussian C ℓ C.rho) ^ 2 * alternant C ℓ C.rho C.rho *
        ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out := by
  classical
  have hℓ' : 0 < ℓ := lt_of_lt_of_le (Nat.succ_pos _) hℓ
  have := hC.1.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hW : (Nat.card C.weylGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let ε : C.weylGroup → ℂ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ)
  have hsq : ∀ w, ε w * ε w = 1 := fun w => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine mul_left_cancel₀ hW ((sum_classes_eq hC hℓ hA
    (F := fun y => gaussian C ℓ y * (alternant C ℓ C.rho y *
      (starRingEnd ℂ) (alternant C ℓ C.rho y))) (fun y t ht => ?_) (fun w hw y => ?_)
    (fun y hy => isRegularAt_of_alternant_ne_zero hC hℓ'
      (left_ne_zero_of_mul (right_ne_zero_of_mul hy)))).symm.trans ?_)
  · have h := character_eq_one_of_mem_linkageShifts hC hℓ' ht
    simp only [alternant_add_of_character_eq_one h]
    rw [add_comm y, gaussian_add hC, gaussian_eq_one hC hℓ' ht, h, one_mul, mul_one]
  · simp only [gaussian_apply hw, alternant_comm ℓ _ (w y), alternant_apply hC ℓ hw, map_mul,
      map_intCast]
    rw [mul_mul_mul_comm, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul,
      alternant_comm ℓ y]
  · have hexp (y : I → ℤ) : alternant C ℓ C.rho y * (starRingEnd ℂ) (alternant C ℓ C.rho y) =
        ∑ w : C.weylGroup, ∑ w' : C.weylGroup, ε w * ε w' *
          character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho -
            (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) y := by
      rw [alternant, finsum_eq_sum_of_fintype, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [map_mul, map_intCast, conj_character, mul_mul_mul_comm, ← character_add, sub_eq_add_neg]
    have hsum (v : I → ℤ) : ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ),
        gaussian C ℓ g.out * character C ℓ v g.out = (starRingEnd ℂ) (gaussian C ℓ v) *
          ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out := by
      rw [← sum_gaussian_add hC hℓ' v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [gaussian_add hC, character_comm]
      linear_combination (-(gaussian C ℓ g.out * character C ℓ g.out v)) *
        conj_gaussian_mul (C := C) (ℓ := ℓ) v
    have hconj (w w' : C.weylGroup) : (starRingEnd ℂ) (gaussian C ℓ
        ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho - (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)) =
        (starRingEnd ℂ) (gaussian C ℓ C.rho) ^ 2 * character C ℓ
          ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) ((w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) := by
      have hneg (y) : gaussian C ℓ (-y) = gaussian C ℓ y := by
        rw [gaussian, gaussian, scaledWeightForm_neg_left, scaledWeightForm_neg_right, neg_neg]
      rw [sub_eq_add_neg, gaussian_add hC, hneg, gaussian_apply w.2, gaussian_apply w'.2, map_mul,
        map_mul, character_comm, conj_character, neg_neg, character_comm, sq]
    have halt (w' : C.weylGroup) : ∑ w : C.weylGroup, ε w * character C ℓ
        ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) ((w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) =
        ε w' * alternant C ℓ C.rho C.rho := by
      rw [← alternant_apply hC ℓ w'.2, alternant_comm, alternant, finsum_eq_sum_of_fintype]
    calc _ = ∑ w' : C.weylGroup, ∑ w : C.weylGroup, ε w * ε w' *
        ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out *
          character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho -
            (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) g.out := by
          simp_rw [hexp, Finset.mul_sum]
          refine Finset.sum_comm.trans (.trans (Finset.sum_congr rfl fun w _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun w' _ =>
              Finset.sum_congr rfl fun g _ => ?_)) Finset.sum_comm)
          ring
      _ = ∑ w' : C.weylGroup, ε w' * ε w' * ((starRingEnd ℂ) (gaussian C ℓ C.rho) ^ 2 *
          alternant C ℓ C.rho C.rho *
            ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out) := by
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [mul_right_comm _ (alternant C ℓ C.rho C.rho), mul_mul_mul_comm, ← halt w',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hsum, hconj]
          ring
      _ = _ := by
          simp only [hsq, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Nat.card_eq_fintype_card]

end Verlinde.AlcoveComplex

namespace FurtherProofs.LevelVacua

open Verlinde Verlinde.AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

variable (C k) in
/-- The twist `exp (π i (x, x + 2 ρ) / (k + h^∨))` of a weight `x`. -/
def twist (x : I → ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (C.scaledWeightForm x (x + 2 • C.rho) : ℂ) /
    (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index))

/-- The twist is a quotient of values of the quadratic function. -/
theorem twist_eq (x : I → ℤ) :
    twist C k x = gaussian C (k + C.dualCoxeterNumber) (x + C.rho) *
      (starRingEnd ℂ) (gaussian C (k + C.dualCoxeterNumber) C.rho) := by
  have h : twist C k x * gaussian C (k + C.dualCoxeterNumber) C.rho =
      gaussian C (k + C.dualCoxeterNumber) (x + C.rho) := by
    rw [twist, gaussian, gaussian, ← Complex.exp_add, scaledWeightForm_add_left,
      scaledWeightForm_add_right, scaledWeightForm_add_right, scaledWeightForm_add_right,
      C.scaledWeightForm_comm C.rho x, ← natCast_zsmul, scaledWeightForm_smul_right]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  linear_combination (starRingEnd ℂ) (gaussian C (k + C.dualCoxeterNumber) C.rho) * h -
    twist C k x * conj_gaussian_mul (C := C) (ℓ := k + C.dualCoxeterNumber) C.rho

/-- The twists have norm one. -/
theorem norm_twist (x : I → ℤ) : ‖twist C k x‖ = 1 := by
  rw [twist_eq, norm_mul, RCLike.norm_conj, norm_gaussian, norm_gaussian, mul_one]

/-- **The Gauss sum of the twists.** -/
theorem norm_sum_twist_mul_projectorTrace_sq (hC : C.IsSimple) (k : ℕ) :
    ‖∑ x : Label C k, twist C k x.1 * (projectorTrace C k x.1 : ℂ)‖ ^ 2 =
      projectorTrace C k (0 : I → ℤ) := by
  classical
  have hℓ : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ k
  have hcard : (Nat.card ((I → ℤ) ⧸ C.linkageShifts
      (C.lacingNumber * (k + C.dualCoxeterNumber))) : ℂ) = classNumber C k := by
    have h := hC.1.natCard_quotient_linkageShifts
      (d_dvd_lacingNumber_mul (ℓ := k + C.dualCoxeterNumber) hC)
      (Nat.mul_pos hC.2.1.lacingNumber_pos (lt_of_lt_of_le (Nat.succ_pos _) hℓ))
    rw [← Int.cast_natCast (R := ℂ), h, classNumber]
    push_cast
    rfl
  have hN := classNumber_ne_zero hC k
  have : Finite ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * (k + C.dualCoxeterNumber))) :=
    Nat.finite_of_card_ne_zero fun h => hN (by rw [← hcard, h, Nat.cast_zero])
  let _ := Fintype.ofFinite
    ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * (k + C.dualCoxeterNumber)))
  have h1 := sum_gaussian_mul_alternant hC hℓ (mem_levelWeights_iff_mem_alcove hC)
  have h2 := sum_gaussian_mul_conj hC hℓ
  have h3 := conj_gaussian_mul (C := C) (ℓ := k + C.dualCoxeterNumber) C.rho
  set G := ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * (k + C.dualCoxeterNumber)),
    gaussian C (k + C.dualCoxeterNumber) g.out
  set u := gaussian C (k + C.dualCoxeterNumber) C.rho
  have hsum : ∑ x : Label C k, twist C k x.1 * (projectorTrace C k x.1 : ℂ) =
      (starRingEnd ℂ) u ^ 3 * alternant C (k + C.dualCoxeterNumber) C.rho C.rho * G /
        classNumber C k := by
    rw [Finset.sum_coe_sort (levelWeights C k) fun x =>
      twist C k x * (projectorTrace C k x : ℂ), pow_succ', mul_assoc, mul_assoc,
      ← mul_assoc (_ ^ 2), ← h1, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [twist_eq, ofReal_projectorTrace_eq hC]
    ring
  have hcast : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (classNumber C k) = classNumber C k := by
    rw [← hcard, Complex.conj_natCast]
  rw [hcard] at h2
  rw [← Complex.ofReal_inj, hcast, hsum, ofReal_projectorTrace_eq hC, zero_add]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_conj, hconj]
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN hN) hN]
  set a := alternant C (k + C.dualCoxeterNumber) C.rho C.rho
  linear_combination
    (a * (starRingEnd ℂ) a * classNumber C k * ((starRingEnd ℂ) u * u) ^ 3) * h2 +
      (a * (starRingEnd ℂ) a * classNumber C k ^ 2 *
        (((starRingEnd ℂ) u * u) ^ 2 + (starRingEnd ℂ) u * u + 1)) * h3

end FurtherProofs.LevelVacua
