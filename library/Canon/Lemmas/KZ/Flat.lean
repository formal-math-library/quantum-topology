import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.LegCalculus
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Knizhnik–Zamolodchikov connection is flat

For a symmetric invariant tensor `t` the operators `t_ab` on a tensor power satisfy the relations
`[t_ab, t_cd] = 0` for disjoint pairs and `[t_ab, t_ac + t_bc] = 0`. With Arnold's identity among
the forms `d log (z_a - z_b)` they give the vanishing of the curvature.

## Main results

* `KZ.leg_swap`: `t_ab = t_ba` for a symmetric tensor.
* `KZ.commute_leg_leg`, `KZ.commute_leg_add_leg`: the two relations.
* `KZ.pathOperator_eq_connectionForm`: the operator along a path is the value of the connection
  form on the velocity.
* `KZ.connectionForm_commute`: two values of the connection form at one configuration commute.
-/

namespace KZ

open scoped TensorProduct
open Finset

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

omit [LieRingModule 𝔤 V] in
/-- Endomorphisms acting on different factors commute. -/
theorem commute_legOne {a b : Fin n} (h : a ≠ b) (A B : Module.End ℂ V) :
    Commute (legOne V a A) (legOne V b B) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, legOne_apply_tprod,
    Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

omit [LieRingModule 𝔤 V] in
/-- The action on one factor respects composition. -/
theorem legOne_mul (a : Fin n) (A B : Module.End ℂ V) :
    legOne V a (A * B) = legOne V a A * legOne V a B := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, legOne_apply_tprod,
    Function.update_self, Function.update_idem]

section Bracket

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The action of a bracket on one factor is the commutator of the actions. -/
theorem legOne_toEnd_lie (a : Fin n) (x y : 𝔤) :
    legOne V a (LieModule.toEnd ℂ 𝔤 V ⁅x, y⁆) =
      legOne V a (LieModule.toEnd ℂ 𝔤 V x) * legOne V a (LieModule.toEnd ℂ 𝔤 V y) -
        legOne V a (LieModule.toEnd ℂ 𝔤 V y) * legOne V a (LieModule.toEnd ℂ 𝔤 V x) := by
  rw [LieHom.map_lie, Ring.lie_def, map_sub, legOne_mul, legOne_mul]

end Bracket

/-- The operator of a pure tensor is the product of the actions on the two factors. -/
theorem leg_tmul_eq (x y : 𝔤) (a b : Fin n) :
    leg V (x ⊗ₜ[ℂ] y) a b =
      legOne V a (LieModule.toEnd ℂ 𝔤 V x) * legOne V b (LieModule.toEnd ℂ 𝔤 V y) := by
  simp [leg]

/-- The operators are additive in the tensor. -/
theorem leg_tensor_add (t u : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) :
    leg V (t + u) a b = leg V t a b + leg V u a b := by
  simp [leg]

/-- Exchanging the two factors of the tensor exchanges the two legs. -/
theorem leg_comm_tensor (t : 𝔤 ⊗[ℂ] 𝔤) {a b : Fin n} (h : a ≠ b) :
    leg V (TensorProduct.comm ℂ 𝔤 𝔤 t) a b = leg V t b a := by
  induction t with
  | zero => simp [leg]
  | tmul x y =>
    rw [TensorProduct.comm_tmul, leg_tmul_eq, leg_tmul_eq]
    exact (commute_legOne h _ _).eq
  | add t u ht hu => rw [map_add, leg_tensor_add, leg_tensor_add, ht, hu]

/-- For a symmetric tensor `t_ab = t_ba`. -/
theorem leg_swap {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) {a b : Fin n}
    (h : a ≠ b) : leg V t a b = leg V t b a := by
  rw [← leg_comm_tensor t h, ht.1]

/-- An endomorphism of a third factor commutes with `t_ab`. -/
theorem commute_leg_legOne (t : 𝔤 ⊗[ℂ] 𝔤) {a b c : Fin n} (hca : c ≠ a) (hcb : c ≠ b)
    (A : Module.End ℂ V) : Commute (leg V t a b) (legOne V c A) := by
  induction t with
  | zero => simp [leg]
  | tmul x y =>
    rw [leg_tmul_eq]
    exact (commute_legOne hca.symm _ _).mul_left (commute_legOne hcb.symm _ _)
  | add t u ht hu => rw [leg_tensor_add]; exact ht.add_left hu

/-- The operators of two disjoint pairs commute. -/
theorem commute_leg_leg (t u : 𝔤 ⊗[ℂ] 𝔤) {a b c d : Fin n} (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : Commute (leg V t a b) (leg V u c d) := by
  induction u with
  | zero => simp [leg]
  | tmul x y =>
    rw [leg_tmul_eq x y]
    exact (commute_leg_legOne t hca hcb _).mul_right (commute_leg_legOne t hda hdb _)
  | add v w hv hw => rw [leg_tensor_add v w]; exact hv.add_right hw

/-- The commutator of the diagonal action of `x` on the factors `a` and `b` with the operator of
`t` is the operator of `⁅x, t⁆`. -/
theorem diag_mul_leg_sub (x : 𝔤) (t : 𝔤 ⊗[ℂ] 𝔤) {a b : Fin n} (h : a ≠ b) :
    (legOne V a (LieModule.toEnd ℂ 𝔤 V x) + legOne V b (LieModule.toEnd ℂ 𝔤 V x)) * leg V t a b -
        leg V t a b *
          (legOne V a (LieModule.toEnd ℂ 𝔤 V x) + legOne V b (LieModule.toEnd ℂ 𝔤 V x)) =
      leg V ⁅x, t⁆ a b := by
  induction t with
  | zero => simp [leg]
  | tmul p q =>
    rw [TensorProduct.LieModule.lie_tmul_right, leg_tensor_add, leg_tmul_eq, leg_tmul_eq,
      leg_tmul_eq, legOne_toEnd_lie, legOne_toEnd_lie]
    have e₁ := (commute_legOne (V := V) h.symm (LieModule.toEnd ℂ 𝔤 V x)
      (LieModule.toEnd ℂ 𝔤 V p)).eq
    have e₂ := (commute_legOne (V := V) h (LieModule.toEnd ℂ 𝔤 V x)
      (LieModule.toEnd ℂ 𝔤 V q)).eq
    rw [add_mul, mul_add, ← mul_assoc (legOne V b _) (legOne V a _), e₁, mul_assoc (legOne V a _),
      mul_assoc (legOne V a _) (legOne V b _) (legOne V a _), ← e₂]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  | add t u ht hu =>
    rw [lie_add, leg_tensor_add, leg_tensor_add, ← ht, ← hu]
    noncomm_ring

/-- `t_ab` commutes with `u_ac + u_bc` when `t` is invariant. -/
theorem commute_leg_add_leg {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    (u : 𝔤 ⊗[ℂ] 𝔤) {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Commute (leg V t a b) (leg V u a c + leg V u b c) := by
  induction u with
  | zero => simp [leg]
  | tmul x y =>
    rw [leg_tmul_eq, leg_tmul_eq, ← add_mul]
    refine Commute.mul_right ?_ (commute_leg_legOne t hca hcb _)
    have e := diag_mul_leg_sub (V := V) x t hab
    rw [ht.2 x, show leg V (0 : 𝔤 ⊗[ℂ] 𝔤) a b = 0 by simp [leg], sub_eq_zero] at e
    exact e.symm
  | add v w hv hw =>
    have := hv.add_right hw
    rwa [show leg V v a c + leg V v b c + (leg V w a c + leg V w b c) =
      leg V (v + w) a c + leg V (v + w) b c by rw [leg_tensor_add, leg_tensor_add]; abel] at this

/-- The operator `t_ab`, set to zero for `a = b`. -/
noncomputable def offDiagLeg (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
    [LieModule ℂ 𝔤 V] (t : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) : Module.End ℂ (⨂[ℂ]^n V) :=
  if a = b then 0 else leg V t a b

/-- The commutator `[t_xy, t_yz]` of three distinct factors, zero when two of them coincide. -/
noncomputable def tripleLeg (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
    [LieModule ℂ 𝔤 V] (t : 𝔤 ⊗[ℂ] 𝔤) (x y z : Fin n) : Module.End ℂ (⨂[ℂ]^n V) :=
  if x ≠ y ∧ y ≠ z ∧ x ≠ z then leg V t x y * leg V t y z - leg V t y z * leg V t x y else 0

section Relations

variable {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
include ht

/-- Reversing the three factors changes the sign of the commutator. -/
theorem tripleLeg_reverse (x y z : Fin n) : tripleLeg V t z y x = -tripleLeg V t x y z := by
  by_cases h : x ≠ y ∧ y ≠ z ∧ x ≠ z
  · rw [tripleLeg, tripleLeg, if_pos ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩, if_pos h,
      leg_swap ht h.2.1.symm, leg_swap ht h.1.symm]
    abel
  · rw [tripleLeg, tripleLeg, if_neg (fun h' => h ⟨h'.2.1.symm, h'.1.symm, h'.2.2.symm⟩),
      if_neg h, neg_zero]

/-- Exchanging the first two factors changes the sign of the commutator. -/
theorem tripleLeg_swap (x y z : Fin n) : tripleLeg V t y x z = -tripleLeg V t x y z := by
  by_cases h : x ≠ y ∧ y ≠ z ∧ x ≠ z
  · rw [tripleLeg, tripleLeg, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩, if_pos h, leg_swap ht h.1.symm]
    have e := (commute_leg_add_leg (V := V) ht t h.1 h.2.2.symm h.2.1.symm).eq
    rw [mul_add, add_mul] at e
    have e' : leg V t x y * leg V t y z - leg V t y z * leg V t x y =
        leg V t x z * leg V t x y - leg V t x y * leg V t x z := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, e]
    rw [e']
    abel
  · rw [tripleLeg, tripleLeg, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), if_neg h,
      neg_zero]

/-- The commutator is invariant under cyclic permutations. -/
theorem tripleLeg_cycle (x y z : Fin n) : tripleLeg V t y z x = tripleLeg V t x y z := by
  rw [tripleLeg_reverse ht x z y, tripleLeg_swap ht z x y, tripleLeg_reverse ht y x z,
    tripleLeg_swap ht x y z]
  simp only [neg_neg]

/-- The commutator of two of the operators is a sum of commutators on three factors. -/
theorem offDiagLeg_commutator (a b c d : Fin n) :
    offDiagLeg V t a b * offDiagLeg V t c d - offDiagLeg V t c d * offDiagLeg V t a b =
      (if a = c then tripleLeg V t b a d else 0) + (if a = d then tripleLeg V t b a c else 0) +
        (if b = c then tripleLeg V t a b d else 0) +
          (if b = d then tripleLeg V t a b c else 0) := by
  by_cases hab : a = b
  · subst hab
    simp [offDiagLeg, tripleLeg]
  by_cases hcd : c = d
  · subst hcd
    have h₁ : ∀ x y : Fin n, x = c → tripleLeg V t y x c = 0 := fun x y hx => by
      simp [tripleLeg, hx]
    simp only [offDiagLeg, if_true, mul_zero, zero_mul, sub_zero]
    split_ifs with h h' <;> simp_all
  rw [offDiagLeg, offDiagLeg, if_neg hab, if_neg hcd]
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      simp [tripleLeg, hab, Ne.symm hab]
    · simp only [if_true, if_neg hcd, if_neg (Ne.symm hab), if_neg hbd, add_zero]
      rw [leg_swap ht hab]
      exact (if_pos ⟨Ne.symm hab, hcd, hbd⟩).symm
  by_cases hbd : b = d
  · subst hbd
    simp only [if_true, if_neg hac, if_neg hab, if_neg (Ne.symm hcd), zero_add]
    rw [leg_swap ht hcd]
    exact (if_pos ⟨hab, Ne.symm hcd, hac⟩).symm
  by_cases had : a = d
  · subst had
    by_cases hbc : b = c
    · subst hbc
      simp [tripleLeg, hab, Ne.symm hab, leg_swap ht hcd]
    · simp only [if_true, if_neg hac, if_neg hbc, if_neg hbd, zero_add, add_zero]
      rw [leg_swap ht hab, leg_swap ht hcd]
      exact (if_pos ⟨Ne.symm hab, Ne.symm hcd, hbc⟩).symm
  by_cases hbc : b = c
  · subst hbc
    simp only [if_true, if_neg hac, if_neg had, if_neg hbd, zero_add, add_zero]
    exact (if_pos ⟨hab, hcd, had⟩).symm
  simp only [if_neg hac, if_neg had, if_neg hbc, if_neg hbd, add_zero]
  exact sub_eq_zero.2 (commute_leg_leg t t (Ne.symm hac) (Ne.symm hbc) (Ne.symm had)
    (Ne.symm hbd)).eq

end Relations

/-- The coefficient of `t_ab` in the connection form at the configuration `z`, for the velocity
`v`: `(v_a - v_b) / (4 π i (z_a - z_b))`, each pair being counted in both orders. -/
noncomputable def formCoeff (z v : Fin n → ℂ) (a b : Fin n) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ * ((z a - z b)⁻¹ * (v a - v b))

/-- The connection form of the equations at the configuration `z`, on the velocity `v`. -/
noncomputable def connectionForm (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
    [LieModule ℂ 𝔤 V] (t : 𝔤 ⊗[ℂ] 𝔤) (z v : Fin n → ℂ) : Module.End ℂ (⨂[ℂ]^n V) :=
  ∑ a, ∑ b, formCoeff z v a b • offDiagLeg V t a b

/-- The coefficients are symmetric. -/
theorem formCoeff_swap (z v : Fin n → ℂ) (a b : Fin n) :
    formCoeff z v b a = formCoeff z v a b := by
  rw [formCoeff, formCoeff, ← neg_sub (z a), ← neg_sub (v a), inv_neg, neg_mul_neg]

/-- For a symmetric tensor the operator along a path is the connection form on the velocity. -/
theorem pathOperator_eq_connectionForm {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) (γ : ℝ → Fin n → ℂ) (s : ℝ) :
    pathOperator V t γ s = connectionForm V t (γ s) fun a => deriv (γ · a) s := by
  let h : Fin n → Fin n → Module.End ℂ (⨂[ℂ]^n V) := fun a b =>
    pathCoeff γ (a, b) s • offDiagLeg V t a b
  have hP : pathOperator V t γ s = ∑ a, ∑ b, h a b := by
    rw [pathOperator, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [h, pathCoeff, hab]
    · simp [h, offDiagLeg, hab]
  have hK : ∀ a b, (1 / 2 : ℂ) • (h a b + h b a) =
      formCoeff (γ s) (fun k => deriv (γ · k) s) a b • offDiagLeg V t a b := by
    intro a b
    by_cases hab : a = b
    · simp [h, offDiagLeg, hab]
    · have hsw : offDiagLeg V t b a = offDiagLeg V t a b := by
        simp [offDiagLeg, hab, Ne.symm hab, leg_swap ht hab]
      simp only [h, hsw, ← add_smul, smul_smul]
      congr 1
      simp only [pathCoeff, if_neg hab, if_neg (Ne.symm hab), formCoeff, div_eq_mul_inv, mul_inv]
      rw [← neg_sub (γ s a) (γ s b), inv_neg]
      ring
  rw [connectionForm, ← sum_congr rfl fun a _ => sum_congr rfl fun b _ => hK a b, hP]
  simp only [← smul_sum, sum_add_distrib]
  rw [sum_comm (f := fun a b => h b a), ← two_smul ℂ, smul_smul]
  norm_num

/-- Arnold's identity in the form that the flatness needs. -/
theorem formCoeff_arnold {z : Fin n → ℂ} {a b c : Fin n} (hab : z a ≠ z b) (hbc : z b ≠ z c)
    (hac : z a ≠ z c) (v w : Fin n → ℂ) :
    formCoeff z v a b * formCoeff z w b c + formCoeff z v b c * formCoeff z w c a +
        formCoeff z v c a * formCoeff z w a b =
      formCoeff z v b c * formCoeff z w a b + formCoeff z v c a * formCoeff z w b c +
        formCoeff z v a b * formCoeff z w c a := by
  have h₁ := sub_ne_zero.2 hab
  have h₂ := sub_ne_zero.2 hbc
  have h₃ : z c - z a ≠ 0 := sub_ne_zero.2 hac.symm
  simp only [formCoeff]
  field_simp
  ring

/-- Two values of the connection form at a configuration of distinct points commute: the wedge
square of the connection form is zero. -/
theorem connectionForm_commute {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {z : Fin n → ℂ} (hz : Function.Injective z) (v w : Fin n → ℂ) :
    Commute (connectionForm V t z v) (connectionForm V t z w) := by
  set K := formCoeff z v with hK
  set L := formCoeff z w with hL
  have hKs : ∀ a b, K b a = K a b := formCoeff_swap z v
  have hLs : ∀ a b, L b a = L a b := formCoeff_swap z w
  set T := ∑ x, ∑ y, ∑ u, (K x y * L y u) • tripleLeg V t x y u with hT
  have swap₄ : ∀ g : Fin n → Fin n → Fin n → Fin n → Module.End ℂ (⨂[ℂ]^n V),
      ∑ a, ∑ b, ∑ c, ∑ d, g c d a b = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := fun g => by
    calc ∑ a, ∑ b, ∑ c, ∑ d, g c d a b
        = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, g q.1 q.2 p.1 p.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n, g q.1 q.2 p.1 p.2 := sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by simp only [Fintype.sum_prod_type]
  have expand : connectionForm V t z v * connectionForm V t z w -
      connectionForm V t z w * connectionForm V t z v = T + T + T + T := by
    have : ∀ a b c d, (K a b * L c d) • (offDiagLeg V t a b * offDiagLeg V t c d) -
        (K a b * L c d) • (offDiagLeg V t c d * offDiagLeg V t a b) =
        (if a = c then (K b a * L a d) • tripleLeg V t b a d else 0) +
          (if a = d then (K b a * L a c) • tripleLeg V t b a c else 0) +
          (if b = c then (K a b * L b d) • tripleLeg V t a b d else 0) +
          (if b = d then (K a b * L b c) • tripleLeg V t a b c else 0) := by
      intro a b c d
      refine (smul_sub (K a b * L c d) (offDiagLeg V t a b * offDiagLeg V t c d)
        (offDiagLeg V t c d * offDiagLeg V t a b)).symm.trans ?_
      rw [offDiagLeg_commutator ht]
      simp only [smul_add, smul_ite, smul_zero]
      congr 1
      · congr 1
        · congr 1 <;> split_ifs with h <;> simp [h, hKs, hLs]
        · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp [h, hLs d c]
    have l : connectionForm V t z v * connectionForm V t z w =
        ∑ a, ∑ b, ∑ c, ∑ d, (K a b * L c d) • (offDiagLeg V t a b * offDiagLeg V t c d) := by
      simp only [connectionForm, ← hK, ← hL, sum_mul, mul_sum, smul_mul_smul_comm]
      exact swap₄ fun a b c d => (K a b * L c d) • (offDiagLeg V t a b * offDiagLeg V t c d)
    have r : connectionForm V t z w * connectionForm V t z v =
        ∑ a, ∑ b, ∑ c, ∑ d, (K a b * L c d) • (offDiagLeg V t c d * offDiagLeg V t a b) := by
      simp only [connectionForm, ← hK, ← hL, sum_mul, mul_sum, smul_mul_smul_comm, mul_comm (L _ _)]
    rw [l, r]
    simp only [← sum_sub_distrib, this, sum_add_distrib]
    have i₁ : ∑ a, ∑ b, ∑ c, ∑ d,
        (if a = c then (K b a * L a d) • tripleLeg V t b a d else 0) = T := by
      simp only [hT, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
      rw [sum_comm]
    have i₂ : ∑ a, ∑ b, ∑ c, ∑ d,
        (if a = d then (K b a * L a c) • tripleLeg V t b a c else 0) = T := by
      simp only [hT, sum_ite_eq, mem_univ, if_true]
      rw [sum_comm]
    have i₃ : ∑ a, ∑ b, ∑ c, ∑ d,
        (if b = c then (K a b * L b d) • tripleLeg V t a b d else 0) = T := by
      simp only [hT, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]
    have i₄ : ∑ a, ∑ b, ∑ c, ∑ d,
        (if b = d then (K a b * L b c) • tripleLeg V t a b c else 0) = T := by
      simp only [hT, sum_ite_eq, mem_univ, if_true]
    rw [i₁, i₂, i₃, i₄]
  have cyc : ∀ g : Fin n → Fin n → Fin n → Module.End ℂ (⨂[ℂ]^n V),
      ∑ x, ∑ y, ∑ u, g y u x = ∑ x, ∑ y, ∑ u, g x y u := fun g => by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  have rev : ∀ g : Fin n → Fin n → Fin n → Module.End ℂ (⨂[ℂ]^n V),
      ∑ x, ∑ y, ∑ u, g u y x = ∑ x, ∑ y, ∑ u, g x y u := fun g => by
    rw [sum_comm]
    rw [sum_comm (s := univ) (f := fun x y => ∑ u, g x y u)]
    exact sum_congr rfl fun y _ => sum_comm
  have t₂ : T = ∑ x, ∑ y, ∑ u, (K y u * L u x) • tripleLeg V t x y u := by
    rw [hT, ← cyc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => by
      rw [tripleLeg_cycle ht x y u]
  have t₃ : T = ∑ x, ∑ y, ∑ u, (K u x * L x y) • tripleLeg V t x y u := by
    rw [t₂, ← cyc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => by
      rw [tripleLeg_cycle ht x y u]
  have neg : ∀ f : Fin n → Fin n → Fin n → ℂ,
      ∑ x, ∑ y, ∑ u, f x y u • tripleLeg V t x y u =
        -∑ x, ∑ y, ∑ u, f u y x • tripleLeg V t x y u := fun f => by
    rw [← rev]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => by
      rw [tripleLeg_reverse ht x y u]
      module
  have r₁ : T = -∑ x, ∑ y, ∑ u, (K u y * L y x) • tripleLeg V t x y u := hT.trans (neg _)
  have r₂ : T = -∑ x, ∑ y, ∑ u, (K y x * L x u) • tripleLeg V t x y u := t₂.trans (neg _)
  have r₃ : T = -∑ x, ∑ y, ∑ u, (K x u * L u y) • tripleLeg V t x y u := t₃.trans (neg _)
  have six : (6 : ℕ) • T = 0 := by
    calc (6 : ℕ) • T = T + T + T + T + T + T := by abel
      _ = ∑ x, ∑ y, ∑ u, (K x y * L y u + K y u * L u x + K u x * L x y -
          K u y * L y x - K y x * L x u - K x u * L u y) • tripleLeg V t x y u := by
        have pw : ∀ (a b c d e f : ℂ) (X : Module.End ℂ (⨂[ℂ]^n V)),
            (a + b + c - d - e - f) • X = a • X + b • X + c • X - d • X - e • X - f • X :=
          fun a b c d e f X => by module
        simp only [pw, sum_add_distrib, sum_sub_distrib]
        rw [← hT, ← t₂, ← t₃, ← neg_eq_iff_eq_neg.2 r₁, ← neg_eq_iff_eq_neg.2 r₂,
          ← neg_eq_iff_eq_neg.2 r₃]
        abel
      _ = 0 := by
        refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun u _ => ?_
        by_cases h : x ≠ y ∧ y ≠ u ∧ x ≠ u
        · have e := formCoeff_arnold (hz.ne h.1) (hz.ne h.2.1) (hz.ne h.2.2) v w
          rw [← hK, ← hL] at e
          rw [hKs y u, hKs x y, hKs u x, hLs x y, hLs y u, hLs u x]
          convert zero_smul ℂ (tripleLeg V t x y u)
          linear_combination e
        · simp [tripleLeg, h]
  have hT0 : T = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ] at six
    exact (smul_eq_zero.1 six).resolve_left (by norm_num)
  refine sub_eq_zero.1 ?_
  rw [expand, hT0]
  simp

end KZ
