/-
The modular matrix of Kac and Peterson.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.ModularRows
import Canon.Lemmas.FurtherProofs.LevelVacua.TwistSum
import Canon.Lemmas.FurtherProofs.LevelVacua.VerlindeNumber
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Basis

/-!
# The modular matrix of Kac and Peterson

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `ℓ = k + h^∨`.  Completing the
square in the sum over the alcove of the quadratic function times two alternants gives an alternant
(`exists_sum_gaussian_mul_alternant_mul`).  So the conjugates of the characters of the simple
modules at the points of the Verlinde ring, times the quantum dimensions, are a modular matrix for
the twists of the weights of level `k`.

## Main results

* `FurtherNotions.FusionRing.isModular_simpleClass`.
-/

noncomputable section

open QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.FusionRing

open Verlinde Verlinde.AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **Completing the square** in the sum of the quadratic function times two alternants. -/
theorem exists_sum_gaussian_mul_alternant_mul (hC : C.IsSimple) {ℓ : ℕ}
    (hℓ : C.dualCoxeterNumber ≤ ℓ) {A : Finset (I → ℤ)}
    (hA : ∀ x, x ∈ A ↔ x ∈ C.alcove (C.lacingNumber * ℓ)) :
    ∃ G : ℂ, ∀ a b, ∑ x ∈ A, gaussian C ℓ (x + C.rho) *
        (alternant C ℓ a (x + C.rho) * alternant C ℓ b (x + C.rho)) =
      (starRingEnd ℂ) (gaussian C ℓ a * gaussian C ℓ b * alternant C ℓ a b) * G := by
  classical
  have hℓ' : 0 < ℓ := lt_of_lt_of_le (Nat.succ_pos _) hℓ
  have hN := Nat.mul_pos hC.2.1.lacingNumber_pos hℓ'
  have hd := d_dvd_lacingNumber_mul (ℓ := ℓ) hC
  have : Finite ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ)) := by
    refine Nat.finite_of_card_ne_zero (Int.natCast_ne_zero.1 ?_)
    rw [hC.1.natCard_quotient_linkageShifts hd hN]
    exact mul_ne_zero hC.1.det_cartan_pos.ne' (Finset.prod_ne_zero_iff.2 fun i _ =>
      Int.natCast_ne_zero.2 (Nat.div_pos (Nat.le_of_dvd hN (hd i)) (C.d_pos i)).ne')
  let _ := Fintype.ofFinite ((I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ))
  refine ⟨∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out,
    fun a b => ?_⟩
  have := hC.1.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hW : (Nat.card C.weylGroup : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let ε : C.weylGroup → ℂ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ)
  refine mul_left_cancel₀ hW ((sum_classes_eq hC hℓ hA
    (F := fun y => gaussian C ℓ y * (alternant C ℓ a y * alternant C ℓ b y)) (fun y t ht => ?_)
    (fun w hw y => ?_) (fun y hy => isRegularAt_of_alternant_ne_zero hC hℓ'
      (left_ne_zero_of_mul (right_ne_zero_of_mul hy)))).symm.trans ?_)
  · have h := character_eq_one_of_mem_linkageShifts hC hℓ' ht
    simp only [alternant_add_of_character_eq_one h]
    rw [add_comm y, gaussian_add hC, gaussian_eq_one hC hℓ' ht, h, one_mul, mul_one]
  · simp only [gaussian_apply hw, alternant_comm ℓ _ (w y), alternant_apply hC ℓ hw]
    rw [mul_mul_mul_comm, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul,
      alternant_comm ℓ y, alternant_comm ℓ y]
  · have halt (a y : I → ℤ) : alternant C ℓ a y =
        ∑ w : C.weylGroup, ε w * character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a) y := by
      rw [alternant, finsum_eq_sum_of_fintype]
    have hsum (v : I → ℤ) : ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ),
        gaussian C ℓ g.out * character C ℓ v g.out = (starRingEnd ℂ) (gaussian C ℓ v) *
          ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out := by
      rw [← sum_gaussian_add hC hℓ' v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [gaussian_add hC, character_comm]
      linear_combination (-(gaussian C ℓ g.out * character C ℓ g.out v)) *
        conj_gaussian_mul (C := C) (ℓ := ℓ) v
    have hconj (w w' : C.weylGroup) : (starRingEnd ℂ) (gaussian C ℓ
        ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a + (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b)) =
        (starRingEnd ℂ) (gaussian C ℓ a * gaussian C ℓ b * character C ℓ
          ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a) ((w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b)) := by
      rw [gaussian_add hC, gaussian_apply w.2, gaussian_apply w'.2]
    have hε (w : C.weylGroup) : (starRingEnd ℂ) (ε w) = ε w := map_intCast _ _
    have hsq (w : C.weylGroup) : ε w * ε w = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    generalize ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out = G
      at hsum ⊢
    calc _ = ∑ w' : C.weylGroup, ∑ w : C.weylGroup, ε w * ε w' *
        ∑ g : (I → ℤ) ⧸ C.linkageShifts (C.lacingNumber * ℓ), gaussian C ℓ g.out *
          character C ℓ ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) a + (w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b)
            g.out := by
          simp_rw [halt a, halt b, Finset.sum_mul_sum, Finset.mul_sum, character_add]
          refine Finset.sum_comm.trans (.trans (Finset.sum_congr rfl fun w _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun w' _ =>
              Finset.sum_congr rfl fun g _ => ?_)) Finset.sum_comm)
          ring
      _ = ∑ w' : C.weylGroup, ε w' * ((starRingEnd ℂ) (gaussian C ℓ a * gaussian C ℓ b *
          alternant C ℓ a ((w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) b)) * G) := by
          refine Finset.sum_congr rfl fun w' _ => ?_
          simp only [halt a, hsum, hconj, map_mul, map_sum, hε, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w' : C.weylGroup, ε w' * ε w' *
          ((starRingEnd ℂ) (gaussian C ℓ a * gaussian C ℓ b * alternant C ℓ a b) * G) := by
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [alternant_comm, alternant_apply hC ℓ w'.2, alternant_comm ℓ b]
          simp only [map_mul, map_intCast]
          ring
      _ = _ := by
          simp only [hsq, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Nat.card_eq_fintype_card]

open FurtherProofs.LevelVacua (Label twist twist_eq ofReal_projectorTrace_eq_mul_sq)

variable {k : ℕ}

/-- Positive numbers whose squares are proportional to the projector traces are quotients of the
alternants of `ρ`. -/
theorem mul_alternant_rho_eq (hC : C.IsSimple) {o : Label C k} (ho : o.1 = 0) {d : Label C k → ℝ}
    (hd : ∀ x, 0 < d x) (hdo : d o = 1) {D : ℝ} (h : ∀ x, d x ^ 2 / D = projectorTrace C k x.1)
    (x : Label C k) : (d x : ℂ) * alternant C (k + C.dualCoxeterNumber) C.rho C.rho =
      alternant C (k + C.dualCoxeterNumber) C.rho (x + C.rho) := by
  have hk : 0 < k + C.dualCoxeterNumber := Nat.add_pos_right k (Nat.succ_pos _)
  set s : (I → ℤ) → ℝ := C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber))
  have hs : ∀ x : Label C k, 0 < s (x + C.rho) := fun x =>
    hC.sinWeylProduct_add_rho_pos (d_dvd_lacingNumber_mul hC)
      ((mem_levelWeights_iff_mem_alcove hC x.1).1 x.2)
  have hso := hs o
  rw [ho, zero_add] at hso
  have h1 : d x * s C.rho = s (x + C.rho) := by
    refine (pow_left_inj₀ (mul_pos (hd x) hso).le (hs x).le two_ne_zero).1 ?_
    have h2 := ofReal_projectorTrace_eq_mul_sq hC k x.1
    have h3 := ofReal_projectorTrace_eq_mul_sq hC k o.1
    rw [← h] at h2 h3
    rw [hdo, ho, zero_add] at h3
    push_cast at h2 h3
    rw [← Complex.ofReal_inj]
    push_cast
    have h4 : (4 : ℂ) ^ hC.1.finite_positiveRoots.toFinset.card / classNumber C k ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (by norm_num)) (classNumber_ne_zero hC k)
    refine mul_left_cancel₀ h4 ?_
    linear_combination h2 - (d x : ℂ) ^ 2 * h3
  rw [alternant_rho_eq_sinWeylProduct hC hk, alternant_rho_eq_sinWeylProduct hC hk, mul_left_comm,
    ← Complex.ofReal_mul]
  exact congrArg (fun r : ℝ => _ * (r : ℂ)) h1

/-- **The modular matrix of Kac and Peterson**: the conjugates of the characters at the points of
the Verlinde ring times the quantum dimensions. -/
theorem isModular_simpleClass (hC : C.IsSimple) {o : Label C k} (ho : o.1 = 0)
    {d : Label C k → ℝ} (hd : ∀ x, (d x : ℂ) * alternant C (k + C.dualCoxeterNumber) C.rho C.rho =
      alternant C (k + C.dualCoxeterNumber) C.rho (x + C.rho)) :
    IsModular o (fun x => twist C k x.1) (fun x => (d x : ℂ))
      fun x y => (starRingEnd ℂ) (simpleClass C k x.1 y) * d y := by
  set ℓ := k + C.dualCoxeterNumber
  obtain ⟨G, hG⟩ := exists_sum_gaussian_mul_alternant_mul hC (Nat.le_add_left _ k)
    (mem_levelWeights_iff_mem_alcove hC)
  have h0 : (starRingEnd ℂ) (alternant C ℓ C.rho C.rho) ≠ 0 := by
    refine (map_ne_zero (starRingEnd ℂ)).2 (alternant_rho_ne_zero hC ?_)
    have h := (mem_alcove_iff_forall_wallValue_pos hC o.1).1
      ((mem_levelWeights_iff_mem_alcove hC o.1).1 o.2)
    rwa [ho, zero_add] at h
  set S : Matrix (Label C k) (Label C k) ℂ :=
    fun x y => (starRingEnd ℂ) (simpleClass C k x.1 y) * d y
  have hS : ∀ x y, S x y * (starRingEnd ℂ) (alternant C ℓ C.rho C.rho) =
      (starRingEnd ℂ) (alternant C ℓ (x.1 + C.rho) (y.1 + C.rho)) := fun x y => by
    rw [← simpleClass_mul_alternant hC, ← hd, map_mul, map_mul, Complex.conj_ofReal, ← mul_assoc]
  have hcomm : ∀ x y, S x y = S y x := fun x y => mul_right_cancel₀ h0 (by
    rw [hS, hS, alternant_comm])
  refine .of_twist hcomm (fun x => mul_right_cancel₀ h0 ?_) ?_ (mul_right_cancel₀ h0 ?_)
    (c := (starRingEnd ℂ) (gaussian C ℓ C.rho ^ 3 / alternant C ℓ C.rho C.rho) * G) fun x y => ?_
  · rw [hS, ho, zero_add, ← hd, map_mul, Complex.conj_ofReal]
  · rw [twist_eq, ho, zero_add, mul_comm, conj_gaussian_mul]
  · rw [one_mul, ← Complex.conj_ofReal, ← map_mul, hd, ho, zero_add]
  · have hneg (y : I → ℤ) : gaussian C ℓ (-y) = gaussian C ℓ y := by
      rw [gaussian, gaussian, scaledWeightForm_neg_left, scaledWeightForm_neg_right, neg_neg]
    have halt (a b : I → ℤ) : alternant C ℓ (-a) (-b) = alternant C ℓ a b := by
      rw [← conj_alternant hC, alternant_comm, ← conj_alternant hC, Complex.conj_conj,
        alternant_comm]
    have h := hG (-(x.1 + C.rho)) (-(y.1 + C.rho))
    rw [hneg, hneg, halt, ← Finset.sum_coe_sort] at h
    have h1 : (∑ z, S x z * twist C k z.1 * S z y) *
        (starRingEnd ℂ) (alternant C ℓ C.rho C.rho) ^ 2 = (starRingEnd ℂ) (gaussian C ℓ C.rho *
          (gaussian C ℓ (x + C.rho) * gaussian C ℓ (y + C.rho) *
            alternant C ℓ (x + C.rho) (y + C.rho))) * G := by
      rw [map_mul, mul_assoc, ← h, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← conj_alternant hC, ← conj_alternant hC, ← hS, ← hS, hcomm z y, twist_eq]
      ring
    have h2 := hS x y
    have hx := conj_gaussian_mul (C := C) (ℓ := ℓ) (x + C.rho)
    have hy := conj_gaussian_mul (C := C) (ℓ := ℓ) (y + C.rho)
    refine mul_right_cancel₀ (pow_ne_zero 2 h0) ?_
    rw [twist_eq, twist_eq, map_div₀, map_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, eq_div_iff h0]
    simp only [map_mul] at h1
    set r := (starRingEnd ℂ) (gaussian C ℓ C.rho)
    set t := (starRingEnd ℂ) (alternant C ℓ C.rho C.rho)
    linear_combination gaussian C ℓ (x + C.rho) * gaussian C ℓ (y + C.rho) * r ^ 2 * t * h1 -
      r ^ 3 * t * G * h2 + r ^ 3 * t * G * (starRingEnd ℂ)
        (alternant C ℓ (x.1 + C.rho) (y.1 + C.rho)) * (hx * ((starRingEnd ℂ)
          (gaussian C ℓ (y + C.rho)) * gaussian C ℓ (y + C.rho)) + hy)

end FurtherNotions.FusionRing
