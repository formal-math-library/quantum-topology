/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Normalizer

/-!
# Forms that are multiples of the roots at the coroots

A symmetric form that is a multiple of each root at its coroot is invariant under the reflections,
so under the group of the normalisers, which the reflections generate.

## Main results

* `LieStrata.IsCompactFrame.form_apply_apply`: the invariance.
-/

open Module LieAlgebra

noncomputable section

namespace LieStrata.IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)} (hF : IsCompactFrame G φ b τ)
  (hsymm : ∀ x y, F x y = F y x)
  (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)

include hsymm hFr

/-- **The form is invariant under the Weyl group.** -/
theorem form_apply_apply {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.alcoveSystem.weyl)
    (x y : ι → ℝ) : F (A x) (A y) = F x y := by
  rw [hF.alcoveSystem.weyl_eq_stabilizerGroup_zero] at hA
  induction hA using Subgroup.closure_induction generalizing x y with
  | mem A hA =>
    obtain ⟨β, hβ, -, rfl⟩ := hA
    obtain ⟨q, hq⟩ := hFr β hβ
    have h : ∀ z, F z (hF.alcoveSystem.coroot β) = q * β z := hq
    simp only [reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, h, hsymm _ y, hF.alcoveSystem.apply_coroot β hβ]
    ring
  | one => rfl
  | mul A A' _ _ hA hA' => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hA, hA']
  | inv A _ hA =>
    conv_rhs => rw [← A.apply_symm_apply x, ← A.apply_symm_apply y, hA]
    rfl

end LieStrata.IsCompactFrame
