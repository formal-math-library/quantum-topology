/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Determinants.SquareDet
import Mathlib.LinearAlgebra.Determinant

/-!
# Resolutions of maps with a finite determinant

Let `T : M₀ → M₁` be a map of modules and `β : M₁ → M₀` a bijective one, such that `T β` is the
identity on the kernel of finitely many coordinates.  Then the matrix of `T β` in these coordinates
is a free resolution of `T`, so the determinant of `T β` is that of a resolution.

## Main results

* `DetCohomology.exists_res_of_finite`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁]

/-- **A map with a finite determinant has a resolution** with this determinant. -/
theorem exists_res_of_finite {J : Type*} [Fintype J] [DecidableEq J] (T : M₀ →ₗ[R] M₁)
    {β : M₁ →ₗ[R] M₀} (hβ : Function.Bijective β) {c : M₁ →ₗ[R] J → R} {σ : (J → R) →ₗ[R] M₁}
    (hcσ : c ∘ₗ σ = LinearMap.id) (hT : ∀ v, c v = 0 → T (β v) = v) :
    ∃ b : Res T, b.1.cx.squareDet = (LinearMap.toMatrix' (c ∘ₗ T ∘ₗ β ∘ₗ σ)).det := by
  let E : (Fin (Fintype.card J) → R) ≃ₗ[R] (J → R) :=
    LinearEquiv.funCongrLeft R R (Fintype.equivFin J)
  let Z : (J → R) →ₗ[R] J → R := c ∘ₗ T ∘ₗ β ∘ₗ σ
  let Z' : (Fin (Fintype.card J) → R) →ₗ[R] Fin (Fintype.card J) → R :=
    E.symm.toLinearMap ∘ₗ Z ∘ₗ E.toLinearMap
  have hZ' : ∀ x, E (Z' x) = Z (E x) := fun x => E.apply_symm_apply _
  have hc : ∀ x, c (σ x) = x := LinearMap.congr_fun hcσ
  have hr : ∀ x, c (σ (Z x) - T (β (σ x))) = 0 := fun x => by
    rw [map_sub, hc]
    exact sub_self _
  let ψ₀ : (J → R) →ₗ[R] M₀ := β ∘ₗ (σ + (σ ∘ₗ Z - T ∘ₗ β ∘ₗ σ))
  have hψ₀ : ∀ x, ψ₀ x = β (σ x + (σ (Z x) - T (β (σ x)))) := fun x => rfl
  have hcomm : ∀ x, T (ψ₀ x) = σ (Z x) := fun x => by
    rw [hψ₀, map_add, map_add, hT _ (hr x), add_sub_cancel]
  have hsplit : ∀ m : M₁, ∃ x r, c r = 0 ∧ m = σ x + r := fun m =>
    ⟨c m, m - σ (c m), by rw [map_sub, hc, sub_self], (add_sub_cancel _ _).symm⟩
  have hcoef : ∀ x r, c r = 0 → c (σ x + r) = x := fun x r h => by
    rw [map_add, hc, h, add_zero]
  let a : Approx T :=
    { cx := ⟨_, _, -LinearMap.toMatrix' Z'⟩
      ψ₀ := ψ₀ ∘ₗ E.toLinearMap
      ψ₁ := -(σ ∘ₗ E.toLinearMap)
      comm := fun x => by
        rw [LinearMap.neg_apply, neg_mulVec, LinearMap.toMatrix'_mulVec, map_neg, neg_neg]
        exact (hcomm _).trans (congrArg σ (hZ' x).symm) }
  have hd : ∀ x, a.cx.d *ᵥ x = -Z' x := fun x => by
    rw [← LinearMap.toMatrix'_mulVec Z']
    exact neg_mulVec _ _
  refine ⟨⟨a, fun x hx hx' => ?_, fun m hm => ?_, fun y m hy => ?_, fun m => ?_⟩, ?_⟩
  · have h0 : Z (E x) = 0 := by
      rw [← hZ', neg_eq_zero.1 ((hd x).symm.trans hx), map_zero]
    have h1 := hβ.1 ((hψ₀ (E x)).symm.trans (hx'.trans (map_zero β).symm))
    have h2 := hcoef (E x) _ (hr (E x))
    rw [h1, map_zero] at h2
    exact E.map_eq_zero_iff.1 h2.symm
  · obtain ⟨u, rfl⟩ := hβ.2 m
    obtain ⟨x, r, hr', rfl⟩ := hsplit u
    have h1 : T (β (σ x)) = -r := by
      rw [map_add, map_add, hT r hr'] at hm
      exact eq_neg_of_add_eq_zero_left hm
    have h2 : Z x = 0 := by
      show c (T (β (σ x))) = 0
      rw [h1, map_neg, hr', neg_zero]
    refine ⟨E.symm x, ?_, ?_⟩
    · rw [hd, neg_eq_zero, ← E.map_eq_zero_iff, hZ', E.apply_symm_apply, h2]
    · show ψ₀ (E (E.symm x)) = _
      rw [E.apply_symm_apply, hψ₀, h2, h1, map_zero, zero_sub, neg_neg]
  · obtain ⟨u, rfl⟩ := hβ.2 m
    obtain ⟨x, r, hr', rfl⟩ := hsplit u
    have h1 : -E y = Z x := by
      have h := congrArg c hy
      rw [map_add, map_add, hT r hr', map_add, hr', add_zero] at h
      refine Eq.trans ?_ h
      show _ = c (-σ (E y))
      rw [map_neg, hc]
    refine ⟨E.symm x, E.injective ?_⟩
    rw [hd, map_neg, hZ', E.apply_symm_apply, ← h1, neg_neg]
  · obtain ⟨x, r, hr', rfl⟩ := hsplit m
    refine ⟨-E.symm x, β r, ?_⟩
    rw [hT r hr']
    refine congrArg (· + r) ?_
    show _ = -σ (E (-E.symm x))
    rw [map_neg, E.apply_symm_apply, map_neg, neg_neg]
  · refine (TwoTerm.squareDet_mk _).trans ?_
    rw [neg_neg, LinearMap.det_toMatrix', LinearMap.det_toMatrix']
    exact LinearMap.det_conj Z E.symm

end DetCohomology
