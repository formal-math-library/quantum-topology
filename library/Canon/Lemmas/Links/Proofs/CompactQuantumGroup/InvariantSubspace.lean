import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.MatrixCoefficient
import Canon.Lemmas.QuantumGroup.Corep.InvariantSubspace
import Canon.Published.CompactQuantumGroup.InvariantSubspace

/-!
# Invariant subspaces by coefficients and by projections

A closed subspace `K` of the space of a corepresentation `v` is invariant if the orthogonal
projection onto `K` is an intertwiner, or, what is the same, if `v` has no nonzero coefficient
between a vector of `K` and a vector orthogonal to `K`. The second condition makes sense for any
subspace, and holds for it exactly when it holds for its closure. It also makes sense for any
bounded sesquilinear map in place of the coefficients; then it is the first condition for a family
of multipliers `S ⊗ 1`.

## Main results

* `Published.Links.InvariantSubspace.isInvariant_iff`: the two conditions agree for the closed
  subspaces.
* `Published.Links.InvariantSubspace.isInvariant_iff_topologicalClosure`: the subspaces that are not
  closed.
* `Published.Links.InvariantSubspace.isInvariant_iff_forall_dual`: any bounded sesquilinear map.
-/

open CompactMatrixQuantumGroup CStarMinTensor MultiplierAlgebra QuantumCorep
open scoped InnerProductSpace

universe u

namespace Published.Links.InvariantSubspace

section Agreement

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {e : H} (he : ‖e‖ = 1) {v : 𝓜(ℂ, compactTensor H A)} {K : Submodule ℂ H}
include he

/-- An operator intertwines `v` with itself, as in `CompactMatrixQuantumGroup.IsIntertwiner`,
exactly when it passes through the coefficients of `v` as its adjoint, as in
`QuantumCorep.Intertwines`. -/
theorem isIntertwiner_iff {S : H →L[ℂ] H} : IsIntertwiner v v S ↔ Intertwines (coeff e v) S := by
  simp only [IsIntertwiner, MatrixCoefficient.isMatrixCoefficient_iff he, Intertwines]
  exact forall₂_congr fun ξ η => ⟨fun h => ((h _).1 rfl).symm, fun h c => by rw [h]⟩

/-- A closed subspace `K` is invariant under the multiplier `v`, as in
`Published.CompactQuantumGroup.IsInvariant`, exactly when the coefficients of `v` do not connect it
with its orthogonal complement, as in `QuantumCorep.IsInvariant`. -/
theorem isInvariant_iff [K.HasOrthogonalProjection] :
    QuantumCorep.IsInvariant (coeff e v) K ↔ CompactQuantumGroup.IsInvariant v K := by
  rw [CompactQuantumGroup.IsInvariant, isIntertwiner_iff he]
  refine ⟨fun h => h.intertwines_starProjection, fun h k hk x hx => ?_⟩
  have h₁ := h k x
  have h₂ := h x k
  rw [(isSelfAdjoint_starProjection K).adjoint_eq, K.starProjection_eq_self_iff.2 hk,
    (K.starProjection_apply_eq_zero_iff).2 hx] at h₁ h₂
  exact ⟨by rw [← h₁, map_zero], by rw [h₂, map_zero, zero_apply]⟩

/-- Any subspace satisfies the condition `QuantumCorep.IsInvariant` for the coefficients of `v`
exactly when its closure is invariant as in `Published.CompactQuantumGroup.IsInvariant`. -/
theorem isInvariant_iff_topologicalClosure :
    QuantumCorep.IsInvariant (coeff e v) K ↔
      CompactQuantumGroup.IsInvariant v K.topologicalClosure := by
  rw [← isInvariant_iff he]
  refine ⟨fun h => ?_, fun h k hk x hx => h k (K.le_topologicalClosure hk) x ?_⟩
  · have := isInvariant_closure_sSup (S := {K}) fun L hL => Set.mem_singleton_iff.1 hL ▸ h
    rwa [sSup_singleton] at this
  · rwa [K.orthogonal_closure]

/-- The matrix coefficients of the multiplier `S ⊗ 1`. -/
theorem coeff_opMultiplier (S : H →L[ℂ] H) (ξ η : H) :
    coeff e (opMultiplier A S) ξ η = ⟪ξ, S η⟫_ℂ • (1 : A) := by
  have h : (opMultiplier A S).fst (rankOneTmul η e 1) = rankOneTmul (S η) e 1 :=
    Subtype.ext ((tmul_mul_rankOne H A S η e 1 1).trans (by rw [one_mul]; rfl))
  rw [coeff_apply, h, coe_rankOneTmul, entry_tmul _ _ he]
  simp [he]

end Agreement

section Sesquilinear

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The bounded operator `S` with `⟪ξ, S η⟫ = φ (c ξ η)`, for a bounded sesquilinear map `c` and a
bounded linear functional `φ` on its values. -/
noncomputable def dualOperator (c : H →L⋆[ℂ] H →L[ℂ] E) (φ : StrongDual ℂ E) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint
    (InnerProductSpace.continuousLinearMapOfBilin ((ContinuousLinearMap.compL ℂ H E ℂ φ).comp c))

theorem inner_dualOperator (c : H →L⋆[ℂ] H →L[ℂ] E) (φ : StrongDual ℂ E) (ξ η : H) :
    ⟪ξ, dualOperator c φ η⟫_ℂ = φ (c ξ η) := by
  rw [dualOperator, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- Any subspace `K` satisfies the condition `QuantumCorep.IsInvariant` for a bounded sesquilinear
map `c` exactly when its closure is invariant, as in `Published.CompactQuantumGroup.IsInvariant`,
under the multipliers `S ⊗ 1` for all the operators `S` that belong to `c`. -/
theorem isInvariant_iff_forall_dual (A : Type u) [CStarAlgebra A] [Nontrivial A]
    (c : H →L⋆[ℂ] H →L[ℂ] E) (K : Submodule ℂ H) :
    QuantumCorep.IsInvariant c K ↔ ∀ φ : StrongDual ℂ E,
      CompactQuantumGroup.IsInvariant (opMultiplier A (dualOperator c φ)) K.topologicalClosure := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine iff_of_true (fun k _ x _ => ?_) fun φ ξ η a => ?_
    · rw [Subsingleton.elim k 0, map_zero, map_zero]
      exact ⟨rfl, rfl⟩
    · exact iff_of_eq (congrArg₂ (IsMatrixCoefficient _ · · a) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _))
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have he : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := norm_smul_inv_norm hx
  simp only [← isInvariant_iff_topologicalClosure he, QuantumCorep.IsInvariant,
    coeff_opMultiplier he, inner_dualOperator, smul_eq_zero, one_ne_zero, or_false]
  refine ⟨fun h φ k hk x hx => ?_, fun h k hk x hx => ⟨?_, ?_⟩⟩
  · rw [(h k hk x hx).1, (h k hk x hx).2, map_zero]
    exact ⟨rfl, rfl⟩
  · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ => (h φ k hk x hx).1
  · exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ => (h φ k hk x hx).2

end Sesquilinear

end Published.Links.InvariantSubspace
