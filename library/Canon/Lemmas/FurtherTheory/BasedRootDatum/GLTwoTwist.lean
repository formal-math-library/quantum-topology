/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeneralLinearTwo

/-!
# The automorphisms `g ↦ (det g)⁻¹ d g d⁻¹` of `GL₂`

For a diagonal matrix `d` the group `GL₂` has the automorphism `g ↦ (det g)⁻¹ d g d⁻¹`.  For
`d = 1` this is `g ↦ w (gᵀ)⁻¹ w⁻¹` with the Weyl element `w`, the automorphism that exchanges a
representation with its dual and keeps the upper triangular matrices.

* `FurtherTheory.GLTwoTwist.twist`: the automorphism, on functions.
* `FurtherTheory.GLTwoTwist.twist_one_x`: its entries for `d = 1`, in terms of the inverse matrix.
-/

noncomputable section

open scoped TensorProduct
open HopfPoint

namespace FurtherTheory.GLTwoTwist

variable {K : Type*} [Field K]

theorem counit_dinv : Coalgebra.counit (R := K) (GLTwo.dinv : GLTwo K) = 1 := by
  have h := congrArg (Bialgebra.counitAlgHom K (GLTwo K)) (GLTwo.det_mul_dinv (k := K))
  simpa [GLTwo.counit_x] using h

theorem comul_dinv :
    Coalgebra.comul (R := K) (GLTwo.dinv : GLTwo K) = GLTwo.dinv ⊗ₜ GLTwo.dinv := by
  let iL : GLTwo K →ₐ[K] GLTwo K ⊗[K] GLTwo K := Algebra.TensorProduct.includeLeft
  let iR : GLTwo K →ₐ[K] GLTwo K ⊗[K] GLTwo K := Algebra.TensorProduct.includeRight
  have e : ∀ a b : GLTwo K, a ⊗ₜ[K] b = iL a * iR b := fun a b => by simp [iL, iR]
  have h := congrArg (Bialgebra.comulAlgHom K (GLTwo K)) (GLTwo.det_mul_dinv (k := K))
  have hL := congrArg iL (GLTwo.det_mul_dinv (k := K))
  have hR := congrArg iR (GLTwo.det_mul_dinv (k := K))
  simp only [map_mul, map_sub, map_one, Bialgebra.comulAlgHom_apply, GLTwo.comul_x,
    Fin.sum_univ_two, e] at h hL hR ⊢
  linear_combination (iL GLTwo.dinv * iR GLTwo.dinv) * h -
    Coalgebra.comul (R := K) (GLTwo.dinv : GLTwo K) * ((iR (GLTwo.x 0 0) * iR (GLTwo.x 1 1) -
      iR (GLTwo.x 0 1) * iR (GLTwo.x 1 0)) * iR GLTwo.dinv * hL + hR)

theorem det_twist (d : Fin 2 → Kˣ) :
    (((d 0 / d 0 : Kˣ) : K) • (GLTwo.x 0 0 * GLTwo.dinv)) *
        (((d 1 / d 1 : Kˣ) : K) • (GLTwo.x 1 1 * GLTwo.dinv)) -
      (((d 0 / d 1 : Kˣ) : K) • (GLTwo.x 0 1 * GLTwo.dinv)) *
        (((d 1 / d 0 : Kˣ) : K) • (GLTwo.x 1 0 * GLTwo.dinv)) = (GLTwo.dinv : GLTwo K) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← Units.val_mul, ← Units.val_mul,
    div_mul_div_cancel, div_self', div_self', mul_one, Units.val_one, one_smul, one_smul]
  linear_combination (GLTwo.dinv : GLTwo K) * GLTwo.det_mul_dinv (k := K)

/-- The entries of `(det g)⁻¹ d g d⁻¹`. -/
def twistAlgHom (d : Fin 2 → Kˣ) : GLTwo K →ₐ[K] GLTwo K :=
  GLTwo.lift (fun i j => ((d i / d j : Kˣ) : K) • (GLTwo.x i j * GLTwo.dinv))
    (IsUnit.of_mul_eq_one (GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0)
      (by rw [det_twist, mul_comm, GLTwo.det_mul_dinv]))

theorem twistAlgHom_x (d : Fin 2 → Kˣ) (i j : Fin 2) :
    twistAlgHom d (GLTwo.x i j) = ((d i / d j : Kˣ) : K) • (GLTwo.x i j * GLTwo.dinv) :=
  GLTwo.lift_x _ _ _ _

/-- The homomorphism `g ↦ (det g)⁻¹ d g d⁻¹`, on functions. -/
def twistHom (d : Fin 2 → Kˣ) : GLTwo K →ₐc[K] GLTwo K :=
  BialgHom.ofAlgHom (twistAlgHom d)
    (GLTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, twistAlgHom_x, map_smul, map_mul, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, counit_dinv, GLTwo.counit_x]
      split_ifs with h <;> simp [h])
    (GLTwo.algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, twistAlgHom_x, map_mul, comul_dinv, map_smul,
        Bialgebra.comulAlgHom_apply, GLTwo.comul_x, map_sum, Finset.sum_mul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, Finset.smul_sum,
        TensorProduct.smul_tmul_smul, ← Units.val_mul, div_mul_div_cancel])

theorem twistHom_x (d : Fin 2 → Kˣ) (i j : Fin 2) :
    twistHom d (GLTwo.x i j) = ((d i / d j : Kˣ) : K) • (GLTwo.x i j * GLTwo.dinv) :=
  twistAlgHom_x d i j

theorem twistHom_dinv (d : Fin 2 → Kˣ) :
    twistHom d GLTwo.dinv = (GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0 : GLTwo K) := by
  have h := congrArg (twistHom d) (GLTwo.det_mul_dinv (k := K))
  simp only [map_mul, map_sub, map_one, twistHom_x, det_twist] at h
  linear_combination (GLTwo.x 0 0 * GLTwo.x 1 1 - GLTwo.x 0 1 * GLTwo.x 1 0) * h -
    twistHom d GLTwo.dinv * GLTwo.det_mul_dinv (k := K)

theorem twistHom_twistHom {d d' : Fin 2 → Kˣ} (hd : d' = d⁻¹) (a : GLTwo K) :
    twistHom d (twistHom d' a) = a := by
  subst hd
  have h : (twistAlgHom d).comp (twistAlgHom d⁻¹) = AlgHom.id K (GLTwo K) :=
    GLTwo.algHom_ext fun i j => by
      change twistHom d (twistHom d⁻¹ (GLTwo.x i j)) = GLTwo.x i j
      rw [twistHom_x, map_smul, map_mul, twistHom_x, twistHom_dinv, smul_mul_assoc, smul_smul,
        ← Units.val_mul, Pi.inv_apply, Pi.inv_apply, inv_div_inv, div_mul_div_cancel, div_self',
        Units.val_one, one_smul]
      linear_combination GLTwo.x i j * GLTwo.det_mul_dinv (k := K)
  exact DFunLike.congr_fun h a

/-- The automorphism `g ↦ (det g)⁻¹ d g d⁻¹` of `GL₂`, on functions. -/
def twist (d : Fin 2 → Kˣ) : K ⊗[K] GLTwo K ≃ₐc[K] K ⊗[K] GLTwo K :=
  BialgEquiv.ofBialgHom (Bialgebra.TensorProduct.map (BialgHom.id K K) (twistHom d))
    (Bialgebra.TensorProduct.map (BialgHom.id K K) (twistHom d⁻¹))
    (BialgHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => exact congrArg (a ⊗ₜ[K] ·) (twistHom_twistHom rfl b))
    (BialgHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => exact congrArg (a ⊗ₜ[K] ·) (twistHom_twistHom (inv_inv d).symm b))

theorem twist_inv_twist (d : Fin 2 → Kˣ) (a : K ⊗[K] GLTwo K) : twist d⁻¹ (twist d a) = a :=
  (twist d).symm_apply_apply a

theorem one_tmul_mul (a b : GLTwo K) :
    (1 : K) ⊗ₜ[K] (a * b) = ((1 : K) ⊗ₜ[K] a) * ((1 : K) ⊗ₜ[K] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem twist_x (d : Fin 2 → Kˣ) (i j : Fin 2) : twist d ((1 : K) ⊗ₜ[K] GLTwo.x i j) =
    ((d i / d j : Kˣ) : K) • (((1 : K) ⊗ₜ[K] GLTwo.x i j) * ((1 : K) ⊗ₜ[K] GLTwo.dinv)) := by
  change (1 : K) ⊗ₜ[K] twistHom d (GLTwo.x i j) = _
  rw [twistHom_x, TensorProduct.tmul_smul, one_tmul_mul]

/-- For `d = 1` the automorphism is `g ↦ w (gᵀ)⁻¹ w⁻¹` with `w = (0, 1; -1, 0)`. -/
theorem twist_one_x (i j : Fin 2) : twist (1 : Fin 2 → Kˣ) ((1 : K) ⊗ₜ[K] GLTwo.x i j) =
    (1 : K) ⊗ₜ[K] ((-1) ^ (i + j : ℕ) * HopfAlgebra.antipode K (GLTwo.x (1 - j) (1 - i))) := by
  rw [twist_x, ← one_tmul_mul, Pi.one_apply, Pi.one_apply, div_self', Units.val_one, one_smul,
    GLTwo.antipode_x]
  fin_cases i <;> fin_cases j <;> simp

end FurtherTheory.GLTwoTwist
