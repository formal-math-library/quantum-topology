import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.IteratedIntegral
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Matrix.Basis

/-!
# The leg operators on pure tensors, and derivatives read through linear functionals

Lemmas used by the tests and the counter-proofs of the Knizhnik–Zamolodchikov equations.

* `KZ.legOne_apply_tprod`, `KZ.leg_tmul_apply_tprod`, `KZ.leg_finset_sum`,
  `KZ.leg_tmul_zero_one_apply_tprod`, `KZ.leg_tmul_one_zero_apply_tprod`: the operators
  `KZ.legOne` and `KZ.leg` on pure tensors.
* `KZ.reindex_legOne`, `KZ.reindex_leg`: a permutation of the factors of the tensor power
  carries the operator `t_ab` to `t_{σ a, σ b}`.
* `KZ.leg_casimir_zero_one_tprod`, `KZ.leg_casimir_one_zero_tprod`: on two factors `ℂ²` the
  tensor `∑ E_ij ⊗ E_ji` of `gl₂` exchanges the two factors of a tensor of basis vectors.
* `KZ.leg_casimir_tprod_const`: on any number of factors its operators fix `e_c ⊗ ⋯ ⊗ e_c`.
* `KZ.leg_single_tmul_add_zero_one_tprod`, `KZ.leg_single_tmul_add_one_zero_tprod`: the two
  operators of the tensor `E₀₀ ⊗ (E₀₀ + E₁₀)` of `gl₂`, which is not symmetric.
* `KZ.hasDerivAt_dual_sub_zpow_smul`, `KZ.hasDerivAt_dual_const_sub_zpow_smul`,
  `KZ.deriv_dual_update_zero_zpow_smul`, `KZ.deriv_dual_update_one_zpow_smul`: the derivative,
  read through a linear functional, of a power of `w - c` or of `c - w` times a fixed vector.
* `KZ.not_differentiableAt_conj_mul`, `KZ.deriv_dual_conj_smul`: the complex conjugation times a
  non-zero constant is nowhere complex differentiable, so that its `deriv` is zero.
-/

namespace KZ

open scoped TensorProduct

section Leg

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

omit [LieRingModule 𝔤 V] in
/-- An endomorphism acting on one factor of the tensor power, on a pure tensor. -/
theorem legOne_apply_tprod (a : Fin n) (f : Module.End ℂ V) (v : Fin n → V) :
    legOne V a f (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v a (f (v a))) :=
  IteratedIntegral.mapMultilinear_update_tprod a f v

/-- The operator `t_ab` of a pure tensor `x ⊗ y`, on a pure tensor: `x` acts on the factor `a`
and `y` on the factor `b`. -/
theorem leg_tmul_apply_tprod (x y : 𝔤) {a b : Fin n} (hab : a ≠ b) (v : Fin n → V) :
    leg V (x ⊗ₜ[ℂ] y) a b (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update (Function.update v b ⁅y, v b⁆) a ⁅x, v a⁆) := by
  unfold leg
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mul_apply', Module.End.mul_apply, legOne_apply_tprod]
  rw [Function.update_of_ne hab]
  rfl

/-- The operator `t_ab` of a finite sum of tensors is the sum of their operators. -/
theorem leg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) :
    leg V (∑ i ∈ s, f i) a b = ∑ i ∈ s, leg V (f i) a b := by
  unfold leg
  rw [map_sum]

/-- On two factors, `(x ⊗ y)_01` sends `u ⊗ w` to `x u ⊗ y w`. -/
theorem leg_tmul_zero_one_apply_tprod (x y : 𝔤) (u w : V) :
    leg V (x ⊗ₜ[ℂ] y) 0 1 (PiTensorProduct.tprod ℂ ![u, w]) =
      PiTensorProduct.tprod ℂ ![⁅x, u⁆, ⁅y, w⁆] := by
  rw [leg_tmul_apply_tprod V x y (show (0 : Fin 2) ≠ 1 by decide)]
  congr 1
  funext i
  fin_cases i <;> simp

/-- On two factors, `(x ⊗ y)_10` sends `u ⊗ w` to `y u ⊗ x w`. -/
theorem leg_tmul_one_zero_apply_tprod (x y : 𝔤) (u w : V) :
    leg V (x ⊗ₜ[ℂ] y) 1 0 (PiTensorProduct.tprod ℂ ![u, w]) =
      PiTensorProduct.tprod ℂ ![⁅y, u⁆, ⁅x, w⁆] := by
  rw [leg_tmul_apply_tprod V x y (show (1 : Fin 2) ≠ 0 by decide)]
  congr 1
  funext i
  fin_cases i <;> simp

omit [LieRingModule 𝔤 V] in
/-- Permuting the factors of the tensor power carries an endomorphism acting on the factor `a`
to the same endomorphism acting on the factor `σ a`. -/
theorem reindex_legOne (σ : Equiv.Perm (Fin n)) (a : Fin n) (A : Module.End ℂ V)
    (x : ⨂[ℂ]^n V) :
    PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (legOne V a A x) =
      legOne V (σ a) A (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, legOne_apply_tprod, PiTensorProduct.reindex_tprod]
    congr 2
    funext i
    by_cases hi : i = σ a
    · subst hi
      rw [Function.update_self, Function.update_apply, if_pos (σ.symm_apply_apply a)]
      exact congrArg (fun j => A (f j)) (σ.symm_apply_apply a).symm
    · have hi' : σ.symm i ≠ a := fun e => hi (by rw [← e, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hi, Function.update_of_ne hi']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Permuting the factors of the tensor power carries the operator `t_ab` to the operator
`t_{σ a, σ b}`. -/
theorem reindex_leg (σ : Equiv.Perm (Fin n)) (t : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) (x : ⨂[ℂ]^n V) :
    PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (leg V t a b x) =
      leg V t (σ a) (σ b) (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [leg]
  | tmul u v =>
    simp only [leg, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mul_apply', Module.End.mul_apply, reindex_legOne]
  | add s t hs ht =>
    have e : ∀ c d : Fin n, leg V (s + t) c d = leg V s c d + leg V t c d := fun c d => by
      simp [leg]
    simp only [e, LinearMap.add_apply, map_add, hs, ht]

omit [LieRingModule 𝔤 V] in
/-- A pure tensor of two vectors of which the first is zero, is zero. -/
theorem tprod_pair_zero_left (w : V) : PiTensorProduct.tprod ℂ ![(0 : V), w] = 0 :=
  (PiTensorProduct.tprod ℂ).map_coord_zero 0 rfl

omit [LieRingModule 𝔤 V] in
/-- A pure tensor of two vectors of which the second is zero, is zero. -/
theorem tprod_pair_zero_right (u : V) : PiTensorProduct.tprod ℂ ![u, (0 : V)] = 0 :=
  (PiTensorProduct.tprod ℂ).map_coord_zero 1 rfl

omit [LieRingModule 𝔤 V] in
/-- A pure tensor of two vectors is additive in the first. -/
theorem tprod_pair_add_left (u u' w : V) :
    PiTensorProduct.tprod ℂ ![u + u', w] =
      PiTensorProduct.tprod ℂ ![u, w] + PiTensorProduct.tprod ℂ ![u', w] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_add ![u, w] 0 u u'
  have e : ∀ x : V, Function.update ![u, w] 0 x = ![x, w] := fun x => by
    funext i
    fin_cases i <;> simp
  simpa only [e] using h

omit [LieRingModule 𝔤 V] in
/-- A pure tensor of two vectors is additive in the second. -/
theorem tprod_pair_add_right (u w w' : V) :
    PiTensorProduct.tprod ℂ ![u, w + w'] =
      PiTensorProduct.tprod ℂ ![u, w] + PiTensorProduct.tprod ℂ ![u, w'] := by
  have h := (PiTensorProduct.tprod ℂ).map_update_add ![u, w] 1 w w'
  have e : ∀ x : V, Function.update ![u, w] 1 x = ![u, x] := fun x => by
    funext i
    fin_cases i <;> simp
  simpa only [e] using h

end Leg

section Casimir

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- On two factors `ℂ²`, the operator `t_01` of the tensor `t = ∑ E_ij ⊗ E_ji` of `gl₂`
exchanges the two factors of a tensor of basis vectors. -/
theorem leg_casimir_zero_one_tprod (c d : Fin 2) :
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) 0 1
        (PiTensorProduct.tprod ℂ ![Pi.single c 1, Pi.single d 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single d 1, Pi.single c 1] := by
  simp only [leg_finset_sum, LinearMap.sum_apply, leg_tmul_zero_one_apply_tprod,
    Matrix.lie_apply, Matrix.single_mulVec]
  fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_two, tprod_pair_zero_left, tprod_pair_zero_right] <;> rfl

/-- On two factors `ℂ²`, the operator `t_10` of the tensor `t = ∑ E_ij ⊗ E_ji` of `gl₂`
exchanges the two factors of a tensor of basis vectors. -/
theorem leg_casimir_one_zero_tprod (c d : Fin 2) :
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) 1 0
        (PiTensorProduct.tprod ℂ ![Pi.single c 1, Pi.single d 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single d 1, Pi.single c 1] := by
  simp only [leg_finset_sum, LinearMap.sum_apply, leg_tmul_one_zero_apply_tprod,
    Matrix.lie_apply, Matrix.single_mulVec]
  fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_two, tprod_pair_zero_left, tprod_pair_zero_right] <;> rfl

/-- On any number of factors `ℂ²`, each operator `t_ab` of the tensor `t = ∑ E_ij ⊗ E_ji` of
`gl₂` fixes the tensor `e_c ⊗ ⋯ ⊗ e_c`. -/
theorem leg_casimir_tprod_const {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : Fin 2) :
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) a b
        (PiTensorProduct.tprod ℂ fun _ : Fin n => (Pi.single c 1 : Fin 2 → ℂ)) =
      PiTensorProduct.tprod ℂ fun _ : Fin n => (Pi.single c 1 : Fin 2 → ℂ) := by
  have hz1 : ∀ (v : Fin n → Fin 2 → ℂ) (u : Fin 2 → ℂ), PiTensorProduct.tprod ℂ
      (Function.update (Function.update v b 0) a u) = 0 := fun v u =>
    (PiTensorProduct.tprod ℂ).map_coord_zero b (by simp [Function.update_of_ne hab.symm])
  have hz2 : ∀ (v : Fin n → Fin 2 → ℂ) (u : Fin 2 → ℂ), PiTensorProduct.tprod ℂ
      (Function.update (Function.update v b u) a 0) = 0 := fun v u =>
    (PiTensorProduct.tprod ℂ).map_coord_zero a (by simp)
  have hid : Function.update (Function.update (fun _ : Fin n => (Pi.single c 1 : Fin 2 → ℂ)) b
      (Pi.single c 1)) a (Pi.single c 1) = fun _ : Fin n => (Pi.single c 1 : Fin 2 → ℂ) := by
    simp
  have hs : ∀ i j : Fin 2, Matrix.mulVec (Matrix.single i j (1 : ℂ)) (Pi.single c 1 : Fin 2 → ℂ) =
      if j = c then Pi.single i 1 else 0 := fun i j => by
    rw [Matrix.single_mulVec]
    by_cases hj : j = c
    · subst hj
      simp
      rfl
    · simp [hj]
  simp only [leg_finset_sum, LinearMap.sum_apply, leg_tmul_apply_tprod _ _ _ hab,
    Matrix.lie_apply, hs]
  rw [Finset.sum_eq_single c, Finset.sum_eq_single c]
  · simp only [if_true, hid]
  · intro j _ hj
    simp only [if_neg hj, hz2]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [if_neg hi, hz1]
  · simp

/-- On two factors `ℂ²`, the operator `t_01` of the tensor `t = E₀₀ ⊗ (E₀₀ + E₁₀)` of `gl₂` sends
`e₀ ⊗ e₀` to `e₀ ⊗ e₀ + e₀ ⊗ e₁`, and `e₀ ⊗ e₁` and `e₁ ⊗ e₀` to zero. -/
theorem leg_single_tmul_add_zero_one_tprod :
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        0 1 (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1] +
        PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1] ∧
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        0 1 (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1]) = 0 ∧
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        0 1 (PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1]) = 0 := by
  simp only [leg_tmul_zero_one_apply_tprod, Matrix.lie_apply, Matrix.add_mulVec,
    Matrix.single_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · simp [tprod_pair_add_right]
    rfl
  · simp [tprod_pair_zero_right]
  · simp [tprod_pair_zero_left]

/-- On two factors `ℂ²`, the operator `t_10` of the tensor `t = E₀₀ ⊗ (E₀₀ + E₁₀)` of `gl₂` sends
`e₀ ⊗ e₀` to `e₀ ⊗ e₀ + e₁ ⊗ e₀`, and `e₀ ⊗ e₁` and `e₁ ⊗ e₀` to zero. -/
theorem leg_single_tmul_add_one_zero_tprod :
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        1 0 (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1]) =
      PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 0 1] +
        PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1] ∧
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        1 0 (PiTensorProduct.tprod ℂ ![Pi.single 0 1, Pi.single 1 1]) = 0 ∧
    leg (𝔤 := Matrix (Fin 2) (Fin 2) ℂ) (Fin 2 → ℂ)
        (Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] (Matrix.single 0 0 (1 : ℂ) + Matrix.single 1 0 (1 : ℂ)))
        1 0 (PiTensorProduct.tprod ℂ ![Pi.single 1 1, Pi.single 0 1]) = 0 := by
  simp only [leg_tmul_one_zero_apply_tprod, Matrix.lie_apply, Matrix.add_mulVec,
    Matrix.single_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · simp [tprod_pair_add_left]
    rfl
  · simp [tprod_pair_zero_right]
  · simp [tprod_pair_zero_left]

end Casimir

section Dual

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The derivative in `w`, read through a linear functional, of `(w - c) ^ p • T`. -/
theorem hasDerivAt_dual_sub_zpow_smul (φ : Module.Dual ℂ W) (T : W) (c : ℂ) (p : ℤ) {w₀ : ℂ}
    (h : w₀ ≠ c) :
    HasDerivAt (fun w => φ ((w - c) ^ p • T)) (φ ((p * (w₀ - c) ^ (p - 1)) • T)) w₀ := by
  have h1 : HasDerivAt (fun w : ℂ => (w - c) ^ p) (p * (w₀ - c) ^ (p - 1)) w₀ := by
    have := (hasDerivAt_zpow p (w₀ - c) (Or.inl (sub_ne_zero.2 h))).comp w₀
      ((hasDerivAt_id w₀).sub_const c)
    simp only [mul_one] at this
    exact this
  have h2 := h1.mul_const (φ T)
  simpa only [map_smul, smul_eq_mul] using h2

/-- The derivative in `w`, read through a linear functional, of `(c - w) ^ p • T`. -/
theorem hasDerivAt_dual_const_sub_zpow_smul (φ : Module.Dual ℂ W) (T : W) (c : ℂ) (p : ℤ)
    {w₀ : ℂ} (h : w₀ ≠ c) :
    HasDerivAt (fun w => φ ((c - w) ^ p • T)) (φ ((-(p * (c - w₀) ^ (p - 1))) • T)) w₀ := by
  have h1 : HasDerivAt (fun w : ℂ => (c - w) ^ p) (-(p * (c - w₀) ^ (p - 1))) w₀ := by
    have := (hasDerivAt_zpow p (c - w₀) (Or.inl (sub_ne_zero.2 (Ne.symm h)))).comp w₀
      ((hasDerivAt_id w₀).const_sub c)
    simp only [mul_neg, mul_one] at this
    exact this
  have h2 := h1.mul_const (φ T)
  simpa only [map_smul, smul_eq_mul] using h2

/-- The complex conjugation times a non-zero constant is nowhere complex differentiable. -/
theorem not_differentiableAt_conj_mul {c : ℂ} (hc : c ≠ 0) (w₀ : ℂ) :
    ¬DifferentiableAt ℂ (fun w : ℂ => (starRingEnd ℂ) w * c) w₀ := by
  intro h
  have h0 : DifferentiableAt ℂ (fun w : ℂ => (starRingEnd ℂ) w) w₀ := by
    have := h.mul_const c⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hc] using this
  have h1 := h0.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ => (starRingEnd ℂ) w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) w₀ :=
    Complex.conjCLE.hasFDerivAt
  have e := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e
  have eI := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) e
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at e1 eI
  have h3 : fderiv ℂ (fun w : ℂ => (starRingEnd ℂ) w) w₀ Complex.I = Complex.I := by
    simpa [e1] using (fderiv ℂ (fun w : ℂ => (starRingEnd ℂ) w) w₀).map_smul Complex.I 1
  rw [h3] at eI
  have h4 := congrArg Complex.im eI
  norm_num at h4

/-- The `deriv` in `w`, read through a linear functional, of the conjugate of `w` times a fixed
vector is zero: the function is zero or not differentiable. -/
theorem deriv_dual_conj_smul (φ : Module.Dual ℂ W) (T : W) (w₀ : ℂ) :
    deriv (fun w : ℂ => φ ((starRingEnd ℂ) w • T)) w₀ = 0 := by
  by_cases hc : φ T = 0
  · simp [hc]
  · apply deriv_zero_of_not_differentiableAt
    simpa only [map_smul, smul_eq_mul] using not_differentiableAt_conj_mul hc w₀

/-- The `deriv` in the first of two points, read through a linear functional, of
`(z₀ - z₁) ^ p • T`. -/
theorem deriv_dual_update_zero_zpow_smul (φ : Module.Dual ℂ W) (T : W) (p : ℤ) {z : Fin 2 → ℂ}
    (hz : z 0 ≠ z 1) :
    deriv (fun w => φ ((Function.update z 0 w 0 - Function.update z 0 w 1) ^ p • T)) (z 0) =
      p * (z 0 - z 1) ^ (p - 1) * φ T := by
  have e : (fun w => φ ((Function.update z 0 w 0 - Function.update z 0 w 1) ^ p • T)) =
      fun w => φ ((w - z 1) ^ p • T) := by
    funext w
    simp
  rw [e, (hasDerivAt_dual_sub_zpow_smul φ T (z 1) p hz).deriv, map_smul, smul_eq_mul]

/-- The `deriv` in the second of two points, read through a linear functional, of
`(z₀ - z₁) ^ p • T`. -/
theorem deriv_dual_update_one_zpow_smul (φ : Module.Dual ℂ W) (T : W) (p : ℤ) {z : Fin 2 → ℂ}
    (hz : z 0 ≠ z 1) :
    deriv (fun w => φ ((Function.update z 1 w 0 - Function.update z 1 w 1) ^ p • T)) (z 1) =
      -(p * (z 0 - z 1) ^ (p - 1)) * φ T := by
  have e : (fun w => φ ((Function.update z 1 w 0 - Function.update z 1 w 1) ^ p • T)) =
      fun w => φ ((z 0 - w) ^ p • T) := by
    funext w
    simp
  rw [e, (hasDerivAt_dual_const_sub_zpow_smul φ T (z 0) p (Ne.symm hz)).deriv, map_smul,
    smul_eq_mul]

end Dual

end KZ
