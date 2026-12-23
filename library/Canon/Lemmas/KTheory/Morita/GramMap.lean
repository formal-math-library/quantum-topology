/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators with given inner products

A family of vectors of a Hilbert space, indexed by the elements of a vector space and the vectors of
a Hilbert space, is linear in both if its inner products are given by a sesquilinear family of
operators.

## Main results

* `KTheory.exists_linearMap_of_inner`.
-/

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace KTheory

/-- A family of vectors with the inner products of a family of operators is bilinear. -/
theorem exists_linearMap_of_inner {E H₁ H₂ : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] {f : E → H₂ → H₁} {S : E → E → H₂ →L[ℂ] H₂}
    (hf : ∀ e e' k k', ⟪f e k, f e' k'⟫_ℂ = ⟪k, S e e' k'⟫_ℂ)
    (h₁ : ∀ e e' g, S (e + e') g = S e g + S e' g)
    (h₂ : ∀ (c : ℂ) e g, S (c • e) g = star c • S e g)
    (h₃ : ∀ e g g', S e (g + g') = S e g + S e g') (h₄ : ∀ (c : ℂ) e g, S e (c • g) = c • S e g) :
    ∃ w : E →ₗ[ℂ] H₂ →L[ℂ] H₁, ∀ e k, w e k = f e k := by
  have key {u v : H₁} (h : ⟪u - v, u - v⟫_ℂ = 0) : u = v := sub_eq_zero.1 (inner_self_eq_zero.1 h)
  refine ⟨{
    toFun e := LinearMap.mkContinuous {
      toFun := f e
      map_add' k k' := key ?_
      map_smul' c k := key ?_ } (√‖S e e‖) fun k => ?_
    map_add' e e' := ContinuousLinearMap.ext fun k => key ?_
    map_smul' c e := ContinuousLinearMap.ext fun k => key ?_ }, fun e k => rfl⟩
  · simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hf, map_add]
    ring
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hf, map_smul,
      RingHom.id_apply]
    ring
  · have h : ‖f e k‖ ^ 2 ≤ (√‖S e e‖ * ‖k‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), hf, pow_two]
      refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      nlinarith [(S e e).le_opNorm k, norm_nonneg k]
    exact le_of_sq_le_sq h (by positivity)
  · simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hf, h₁, h₃]
    ring
  · simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hf, h₂, h₄,
      RingHom.id_apply]
    simp

end KTheory
