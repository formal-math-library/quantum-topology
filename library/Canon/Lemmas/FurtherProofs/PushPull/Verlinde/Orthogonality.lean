/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.WeylProductSquares
import Canon.Lemmas.Verlinde.AlcoveComplex.Characters

/-!
# Orthogonality of the alternants over the alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a level at least the dual Coxeter
number.  The alternants `A_a` at the level `ℓ` are functions on the finite group of the weights
modulo the translations of the affine Weyl group.  For `a` and `b` in the open alcove the
characters of the conjugates of `a` and `b` are different, so `A_a` and `A_b` are orthogonal for
`a ≠ b`, and a product of two alternants is invariant and vanishes on the walls, so that its sum
over the group is the order of the Weyl group times its sum over the open alcove.

* `Verlinde.AlcoveComplex.sum_classes_eq`: the sum of an invariant function over the classes.
* `Verlinde.AlcoveComplex.sum_alternant_mul_conj`: the orthogonality relations.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ℓ : ℕ}

/-- The conjugate of a character is the character of the opposite weight. -/
theorem conj_character (x y : I → ℤ) :
    (starRingEnd ℂ) (character C ℓ x y) = character C ℓ (-x) y := by
  rw [character, character, ← Complex.exp_conj]
  refine congrArg Complex.exp ?_
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast,
    map_natCast, scaledWeightForm_neg_left, Int.cast_neg]
  ring

variable (hC : C.IsSimple)

include hC

omit [DecidableEq I] in
/-- The symmetrizers divide the lacing number times the level. -/
theorem d_dvd_lacingNumber_mul (i : I) : C.d i ∣ C.lacingNumber * ℓ :=
  (hC.d_dvd_lacingNumber i).mul_right _

omit [DecidableEq I] in
/-- The weights of the Weyl alcove are those which, after adding `ρ`, lie in the open alcove. -/
theorem mem_alcove_iff_forall_wallValue_pos (x : I → ℤ) :
    x ∈ C.alcove (C.lacingNumber * ℓ) ↔ ∀ i, 0 < wallValue C (ℓ : ℤ) i (x + C.rho) := by
  rw [alcove, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos]
  constructor
  · rintro ⟨-, -, hdom, hlt⟩ (_ | i)
    · exact sub_pos.mpr hlt
    · have := hdom i
      simp only [wallValue, Pi.add_apply, rho]
      omega
  · intro h
    refine ⟨hC.1, hC.2.1, fun i => ?_, sub_pos.mp (h none)⟩
    have := h (some i)
    simp only [wallValue, Pi.add_apply, rho] at this
    omega

/-- The character of a translation of the affine Weyl group is trivial. -/
theorem character_eq_one_of_mem_linkageShifts (hℓ : 0 < ℓ) {t : I → ℤ}
    (ht : t ∈ C.linkageShifts (C.lacingNumber * ℓ)) (y : I → ℤ) : character C ℓ t y = 1 := by
  obtain ⟨c, hc, rfl⟩ := (mem_linkageShifts_iff (d_dvd_lacingNumber_mul hC)).1 ht
  obtain ⟨n, hn⟩ : ((C.lacingNumber * ℓ : ℕ) : ℤ) ∣ C.form c y :=
    Finset.dvd_sum fun i _ => by
      rw [← mul_assoc]
      exact (hc i).mul_right _
  have hm : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  rw [character_toWeight hC, hC.rootNorm_highestRoot, hn, Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  push_cast
  field_simp

omit hC in
/-- A weight with trivial character does not change the alternant. -/
theorem alternant_add_of_character_eq_one {t : I → ℤ} (ht : ∀ z, character C ℓ t z = 1)
    (x y : I → ℤ) : alternant C ℓ x (y + t) = alternant C ℓ x y := by
  refine finsum_congr fun w => congrArg _ ?_
  rw [character_comm, character_add, ht, mul_one, character_comm]

/-- The sum of a character over the classes of the weights. -/
theorem sum_character (hℓ : 0 < ℓ) [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))]
    (x : I → ℤ) [Decidable (∀ y, character C ℓ x y = 1)] :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), character C ℓ x g.out =
      if ∀ y, character C ℓ x y = 1 then
        (Nat.card ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) : ℂ) else 0 := by
  have hout : ∀ y : I → ℤ, character C ℓ x (Submodule.Quotient.mk
      (p := C.linkageShifts (C.lacingNumber * ℓ)) y).out = character C ℓ x y := by
    intro y
    have h : (Submodule.Quotient.mk (p := C.linkageShifts (C.lacingNumber * ℓ)) y).out - y ∈
        C.linkageShifts (C.lacingNumber * ℓ) :=
      (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
    rw [character_comm, character_comm ℓ x, ← mul_one (character C ℓ y x),
      ← character_eq_one_of_mem_linkageShifts hC hℓ h x, ← character_add, add_sub_cancel]
  let χ : AddChar ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) ℂ :=
    { toFun := fun g => character C ℓ x g.out
      map_zero_eq_one' := by
        rw [← Submodule.Quotient.mk_zero, hout, character_comm, character_zero]
      map_add_eq_mul' := by
        intro g g'
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ g'
        rw [← Submodule.Quotient.mk_add, hout, hout, hout, character_comm, character_add,
          character_comm, character_comm ℓ z] }
  split_ifs with h
  · rw [Finset.sum_congr rfl fun g _ => h g.out, Finset.sum_const, Finset.card_univ, nsmul_one,
      Nat.card_eq_fintype_card]
  · refine AddChar.sum_eq_zero_iff_ne_zero.2 (fun hχ : χ = 0 => h fun y => ?_)
    rw [← hout]
    exact DFunLike.congr_fun hχ (Submodule.Quotient.mk y)

/-- **The sum of an invariant function over the classes.**  A function on the weights which is
invariant under the Weyl group and the translations and vanishes at the points of the walls has
as its sum over the classes the order of the Weyl group times its sum over the alcove. -/
theorem sum_classes_eq (hℓ : C.dualCoxeterNumber ≤ ℓ)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))]
    {A : Finset (I → ℤ)} (hA : ∀ x, x ∈ A ↔ x ∈ C.alcove (C.lacingNumber * ℓ))
    {F : (I → ℤ) → ℂ}
    (hshift : ∀ y, ∀ t ∈ C.linkageShifts (C.lacingNumber * ℓ), F (y + t) = F y)
    (hweyl : ∀ w ∈ C.weylGroup, ∀ y, F (w y) = F y)
    (hzero : ∀ y, F (y + C.rho) ≠ 0 → C.IsRegularAt (C.lacingNumber * ℓ) y) :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), F g.out =
      (Nat.card C.weylGroup : ℂ) * ∑ x ∈ A, F (x + C.rho) := by
  classical
  have := hC.1.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hd := d_dvd_lacingNumber_mul (ℓ := ℓ) hC
  have h0 : (0 : I → ℤ) ∈ C.alcove (C.lacingNumber * ℓ) :=
    hC.zero_mem_alcove (fun h => absurd (dvd_mul_right _ _) h) fun _ => by
      rwa [Nat.mul_div_cancel_left _ hC.2.1.lacingNumber_pos]
  have hout : ∀ y : I → ℤ, F (Submodule.Quotient.mk
      (p := C.linkageShifts (C.lacingNumber * ℓ)) y).out = F y := by
    intro y
    have h : (Submodule.Quotient.mk (p := C.linkageShifts (C.lacingNumber * ℓ)) y).out - y ∈
        C.linkageShifts (C.lacingNumber * ℓ) :=
      (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
    rw [← hshift y _ h, add_sub_cancel]
  have hclasses : ∑ p ∈ (Finset.univ : Finset C.weylGroup) ×ˢ A, F (p.2 + C.rho) =
      ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), F g.out := by
    refine Finset.sum_bij_ne_zero (fun p _ _ => Submodule.Quotient.mk
      (p := C.linkageShifts (C.lacingNumber * ℓ))
        ((p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (p.2 + C.rho)))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p hp _ q hq _ h
      rw [Submodule.Quotient.eq] at h
      obtain ⟨h1, h2⟩ := hC.eq_of_apply_sub_apply_mem_linkageShifts hd
        ((hA _).1 (Finset.mem_product.1 hq).2) ((hA _).1 (Finset.mem_product.1 hp).2)
        q.1.2 p.1.2 h
      exact Prod.ext (Subtype.ext h1).symm h2.symm
    · intro g _ hg
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      rw [hout] at hg
      have hreg : C.IsRegularAt (C.lacingNumber * ℓ) (y - C.rho) :=
        hzero _ (by rwa [sub_add_cancel])
      obtain ⟨z, hz, w, hw, c, hc, hwc⟩ := IsSimple.exists_mem_alcove_isLinkedAt C hC h0 hreg
      rw [sub_add_cancel] at hwc
      obtain ⟨c', hc', hcc'⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
      have hmem : C.toWeight c' ∈ C.linkageShifts (C.lacingNumber * ℓ) :=
        (mem_linkageShifts_iff hd).2 ⟨c', hc', rfl⟩
      have he : w⁻¹ (z + C.rho) = y + C.toWeight c' := by
        rw [hwc, map_add, hcc']
        exact congrArg (· + _) (w.symm_apply_apply y)
      refine ⟨(⟨w⁻¹, inv_mem hw⟩, z), Finset.mem_product.2 ⟨Finset.mem_univ _, (hA z).2 hz⟩,
        ?_, ?_⟩
      · rw [← hweyl _ (inv_mem hw), he, hshift _ _ hmem]
        exact hg
      · rw [Submodule.Quotient.eq]
        change w⁻¹ (z + C.rho) - y ∈ _
        rw [he, add_sub_cancel_left]
        exact hmem
    · intro p _ _
      rw [hout, hweyl _ p.1.2]
  rw [← hclasses, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The alternant vanishes at the points of the walls. -/
theorem isRegularAt_of_alternant_ne_zero (hℓ : 0 < ℓ) {x y : I → ℤ}
    (h : alternant C ℓ x (y + C.rho) ≠ 0) : C.IsRegularAt (C.lacingNumber * ℓ) y := by
  intro β n hwall hn
  refine h ?_
  obtain ⟨v, hv, hdet, hvx⟩ := exists_reflection_det (C := C) hwall.1.1
  have ht : ∀ z, character C ℓ (n • C.toWeight β) z = 1 := by
    intro z
    obtain ⟨j, hj⟩ := hwall.2
    have hz := C.corootPairing_mul_rootNorm hwall.1.1 z
    have hm : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
    have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
    have h2 : (n * (2 * C.form β z) : ℂ) = 2 * (C.lacingNumber * ℓ) * j * C.corootPairing β z := by
      rw [← Nat.cast_mul]
      exact_mod_cast (by rw [← hz, mul_left_comm, hj]; ring :
        n * (2 * C.form β z) = 2 * ((C.lacingNumber * ℓ : ℕ) : ℤ) * j * C.corootPairing β z)
    rw [← toWeight_smul, character_toWeight hC, hC.rootNorm_highestRoot, form_smul_left,
      Complex.exp_eq_one_iff]
    refine ⟨j * C.corootPairing β z, ?_⟩
    push_cast
    field_simp
    linear_combination h2 / 2
  have h1 : alternant C ℓ x (v (y + C.rho) + n • C.toWeight β) =
      -alternant C ℓ x (y + C.rho) := by
    rw [alternant_add_of_character_eq_one ht, alternant_comm, alternant_apply hC ℓ hv, hdet,
      alternant_comm]
    simp
  rw [hvx, hn, sub_add_cancel] at h1
  exact self_eq_neg.mp h1

/-- The sum over the classes of a product of an alternant and a conjugate. -/
theorem sum_classes_alternant_mul_conj (hℓ : 0 < ℓ)
    [Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))] {a b : I → ℤ}
    (ha : ∀ i, 0 < wallValue C (ℓ : ℤ) i a) (hb : ∀ i, 0 < wallValue C (ℓ : ℤ) i b)
    [Decidable (a = b)] :
    ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ),
        alternant C ℓ a g.out * (starRingEnd ℂ) (alternant C ℓ b g.out) =
      if a = b then (Nat.card C.weylGroup : ℂ) *
        Nat.card ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) else 0 := by
  classical
  have := hC.1.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  let ε : C.weylGroup → ℂ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ)
  have hexp : ∀ y : I → ℤ, alternant C ℓ a y * (starRingEnd ℂ) (alternant C ℓ b y) =
      ∑ w : C.weylGroup, ∑ w' : C.weylGroup, ε w * ε w' *
        character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a - (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b) y := by
    intro y
    rw [alternant, alternant, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [map_mul, map_intCast, conj_character, mul_mul_mul_comm, ← character_add, sub_eq_add_neg]
  have hkey : ∀ w w' : C.weylGroup,
      (∀ y, character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a -
        (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b) y = 1) ↔ w = w' ∧ a = b := by
    intro w w'
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := eq_of_character_eq hC w.2 w'.2 ha hb fun y => by
        rw [← sub_add_cancel ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a) ((w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b),
          character_add, h, one_mul]
      exact ⟨Subtype.ext h1.1, h1.2⟩
    · rintro ⟨rfl, rfl⟩ y
      rw [sub_self, character_zero]
  have hsq : ∀ w, ε w * ε w = 1 := fun w => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [Finset.sum_congr rfl fun g _ => hexp g.out, Finset.sum_comm]
  have hinner : ∀ w : C.weylGroup, ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ),
      ∑ w' : C.weylGroup, ε w * ε w' * character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a -
        (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b) g.out =
      if a = b then (Nat.card ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) : ℂ) else 0 := by
    intro w
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_character hC hℓ, hkey]
    by_cases hab : a = b
    · simp [hab, hsq]
    · simp [hab]
  rw [Finset.sum_congr rfl fun w _ => hinner w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card (α := C.weylGroup), mul_ite, mul_zero]

/-- **Orthogonality of the alternants.**  The alternants of two weights of the open alcove are
orthogonal over the weights of the alcove, and the square norm of an alternant is the number of
the classes of the weights. -/
theorem sum_alternant_mul_conj (hℓ : C.dualCoxeterNumber ≤ ℓ) {A : Finset (I → ℤ)}
    (hA : ∀ x, x ∈ A ↔ x ∈ C.alcove (C.lacingNumber * ℓ)) {a b : I → ℤ} (ha : a ∈ A)
    (hb : b ∈ A) :
    ∑ x ∈ A, alternant C ℓ (a + C.rho) (x + C.rho) *
        (starRingEnd ℂ) (alternant C ℓ (b + C.rho) (x + C.rho)) =
      if a = b then (C.cartan.det : ℂ) * ∏ i, ((C.lacingNumber * ℓ / C.d i : ℕ) : ℂ) else 0 := by
  classical
  have h0 : 0 < ℓ := lt_of_lt_of_le (Nat.succ_pos _) hℓ
  have hN : 0 < C.lacingNumber * ℓ := Nat.mul_pos hC.2.1.lacingNumber_pos h0
  have hd := d_dvd_lacingNumber_mul (ℓ := ℓ) hC
  have hcard := hC.1.natCard_quotient_linkageShifts hd hN
  have : Finite ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) := by
    refine Nat.finite_of_card_ne_zero fun h => ?_
    rw [h, Nat.cast_zero] at hcard
    refine (mul_pos hC.1.det_cartan_pos (Finset.prod_pos fun i _ => ?_)).ne hcard
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hN (hd i)) (C.d_pos i)
  let _ : Fintype ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) := Fintype.ofFinite _
  have := hC.1.finite_weylGroup
  have hW : (Nat.card C.weylGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcast : (Nat.card ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) : ℂ) =
      (C.cartan.det : ℂ) * ∏ i, ((C.lacingNumber * ℓ / C.d i : ℕ) : ℂ) := by
    rw [← Int.cast_natCast (R := ℂ), hcard, Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_natCast]
  have h1 := sum_classes_eq hC hℓ hA (F := fun y => alternant C ℓ (a + C.rho) y *
      (starRingEnd ℂ) (alternant C ℓ (b + C.rho) y))
    (fun y t ht => by
      have h := character_eq_one_of_mem_linkageShifts hC h0 ht
      simp only [alternant_add_of_character_eq_one h])
    (fun w hw y => by
      simp only [alternant_comm ℓ _ (w y), alternant_apply hC ℓ hw, map_mul, map_intCast]
      rw [mul_mul_mul_comm, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul,
        alternant_comm ℓ y, alternant_comm ℓ y])
    (fun y hy => isRegularAt_of_alternant_ne_zero hC h0 (left_ne_zero_of_mul hy))
  rw [sum_classes_alternant_mul_conj hC h0
    ((mem_alcove_iff_forall_wallValue_pos hC a).1 ((hA a).1 ha))
    ((mem_alcove_iff_forall_wallValue_pos hC b).1 ((hA b).1 hb))] at h1
  refine mul_left_cancel₀ hW (h1.symm.trans ?_)
  simp only [add_left_inj, mul_ite, mul_zero, hcast]

end Verlinde.AlcoveComplex
