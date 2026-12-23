/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Near
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Equivalence of idempotents by compression of a scalar intertwiner

Over a commutative algebra whose units are the elements that no point kills, two idempotents
that are self-adjoint at every point, with equal traces, are equivalent as soon as a scalar
intertwiner, compressed to their images, has no kernel at any point.

## Main results

* `KTheory.idemEquiv_of_compression`: the equivalence.
-/

open Matrix
open scoped ComplexOrder

namespace KTheory

variable {G : Type*} [Group G] {R : Type*} [CommRing R] [Algebra ℂ R] {P : Type*}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An idempotent complex matrix with trace zero is zero. -/
theorem eq_zero_of_isIdempotentElem_of_trace_eq_zero {N : Matrix ι ι ℂ} (h : IsIdempotentElem N)
    (h₀ : N.trace = 0) : N = 0 := by
  have h' : IsIdempotentElem (Matrix.toLin' N) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h' (by rw [Matrix.trace_toLin'_eq, h₀])
  simpa using this

/-- Two pointwise self-adjoint idempotents with equal traces are equivalent when the compression
of a scalar intertwiner has no kernel at any point. -/
theorem idemEquiv_of_compression (φ : P → R →ₐ[ℂ] ℂ) (hsep : ∀ r r', (∀ p, φ p r = φ p r') → r = r')
    (hunit : ∀ r, (∀ p, φ p r ≠ 0) → IsUnit r) {σ : G →* (R →ₐ[ℂ] R)}
    {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {E : Matrix ι ι R} {F : Matrix κ κ R}
    (hE : IsIdempotentElem E) (hF : IsIdempotentElem F) (hEq : Intertwines σ ρ ρ E)
    (hFq : Intertwines σ π π F) (J : Matrix κ ι ℂ) (hJ : ∀ g, π g * J = J * ρ g)
    (hJ' : ∀ g, ρ g * Jᴴ = Jᴴ * π g) (hEs : ∀ p, (E.map (φ p))ᴴ = E.map (φ p))
    (hFs : ∀ p, (F.map (φ p))ᴴ = F.map (φ p))
    (htr : ∀ p, (E.map (φ p)).trace = (F.map (φ p)).trace)
    (hinj : ∀ p x, E.map (φ p) *ᵥ x = x → F.map (φ p) *ᵥ (J *ᵥ x) = 0 → x = 0) :
    IdemEquiv σ ρ E π F := by
  have hJR : ∀ p, (J.map (algebraMap ℂ R)).map (φ p) = J := fun p => by ext; simp
  have hJR' : ∀ p, (Jᴴ.map (algebraMap ℂ R)).map (φ p) = Jᴴ := fun p => by ext; simp
  set u := F * J.map (algebraMap ℂ R) * E with hu
  set u' := E * Jᴴ.map (algebraMap ℂ R) * F with hu'
  set K := u' * u + (1 - E) with hK
  have hu₀ : ∀ p, (u'.map (φ p)) = (u.map (φ p))ᴴ := fun p => by
    simp only [hu, hu', Matrix.map_mul, hJR, hJR', conjTranspose_mul, hEs, hFs, Matrix.mul_assoc]
  have huq : Intertwines σ π ρ u := (hFq.mul (intertwines_map_algebraMap hJ)).mul hEq
  have huq' : Intertwines σ ρ π u' := (hEq.mul (intertwines_map_algebraMap hJ')).mul hFq
  have huE : u * E = u := by rw [hu, Matrix.mul_assoc, hE.eq]
  have hEu' : E * u' = u' := by rw [hu', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE.eq]
  have hFu : F * u = u := by rw [hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.eq]
  have hu'F : u' * F = u' := by rw [hu', Matrix.mul_assoc, hF.eq]
  have hKE : K * E = u' * u := by
    rw [hK, Matrix.add_mul, Matrix.mul_assoc, huE, Matrix.sub_mul, Matrix.one_mul, hE.eq, sub_self,
      add_zero]
  have hEK : E * K = u' * u := by
    rw [hK, Matrix.mul_add, ← Matrix.mul_assoc, hEu', Matrix.mul_sub, Matrix.mul_one, hE.eq,
      sub_self, add_zero]
  have hdet : IsUnit K.det := by
    refine hunit _ fun p => ?_
    rw [AlgHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero' ((K.map (φ p)).mulVecLin)).2 fun x => ⟨fun hx => ?_, ?_⟩
    swap
    · rintro rfl
      simp
    simp only [mulVecLin_apply] at hx
    have h₁ : (u'.map (φ p) * u.map (φ p)) *ᵥ x = 0 := by
      rw [← Matrix.map_mul, ← hEK, Matrix.map_mul, ← Matrix.mulVec_mulVec, hx, mulVec_zero]
    have h₂ : u.map (φ p) *ᵥ x = 0 := by
      rw [hu₀, conjTranspose_mul_self_mulVec_eq_zero] at h₁
      exact h₁
    have h₃ : E.map (φ p) *ᵥ x = x := by
      rw [hK, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.add_mulVec, h₁, zero_add,
        Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.sub_mulVec,
        one_mulVec, sub_eq_zero] at hx
      exact hx.symm
    refine hinj p x h₃ ?_
    rw [hu, Matrix.map_mul, Matrix.map_mul, hJR, ← Matrix.mulVec_mulVec, h₃,
      ← Matrix.mulVec_mulVec] at h₂
    exact h₂
  have hKK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hdet
  have hKK' : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hdet
  have hKq : Intertwines σ ρ ρ K := (huq'.mul huq).add hEq.one_sub
  have hKq' : Intertwines σ ρ ρ K⁻¹ := Intertwines.of_inverse hKq hKK hKK'
  have hvu : K⁻¹ * u' * u = E := by
    rw [Matrix.mul_assoc, ← hKE, ← Matrix.mul_assoc, hKK, Matrix.one_mul]
  refine ⟨u, K⁻¹ * u', hvu, ?_, huq, hKq'.mul huq'⟩
  set N := u * (K⁻¹ * u')
  have hNN : N * N = N := by
    show u * (K⁻¹ * u') * (u * (K⁻¹ * u')) = _
    rw [Matrix.mul_assoc u, ← Matrix.mul_assoc (K⁻¹ * u') u, hvu, ← Matrix.mul_assoc u E, huE]
  have hFN : F * N = N := by rw [← Matrix.mul_assoc, hFu]
  have hNF : N * F = N := by rw [Matrix.mul_assoc u, Matrix.mul_assoc K⁻¹, hu'F]
  have hd : IsIdempotentElem (F - N) := by
    rw [IsIdempotentElem, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hF.eq, hFN, hNF, hNN]
    abel
  refine (sub_eq_zero.1 (Matrix.ext fun i j => hsep _ _ fun p => ?_)).symm
  have h₀ : (F - N).map (φ p) = 0 := by
    refine eq_zero_of_isIdempotentElem_of_trace_eq_zero (hd.map (φ p).mapMatrix) ?_
    rw [Matrix.map_sub _ (map_sub _), Matrix.trace_sub, sub_eq_zero, ← htr, ← hvu]
    show _ = ((u * (K⁻¹ * u')).map (φ p)).trace
    simp only [Matrix.map_mul]
    rw [Matrix.trace_mul_comm]
  simpa using congrFun (congrFun h₀ i) j

end KTheory
