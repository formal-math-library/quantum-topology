/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ConjugateTori
import Canon.Lemmas.FurtherProofs.PushForward.LevelPoint
import Canon.Lemmas.FurtherProofs.PushForward.TorusDirections

/-!
# The level points of conjugate tori

A maximal torus of a simply connected compact group, with its simple roots, is conjugate to the
torus of a given compact frame. Conjugation keeps the level of a twisting and moves the points of
the level.

## Main results

* `FurtherProofs.PushForward.coroot_mem_lieAlgebra`: the coroots of a frame.
* `FurtherProofs.PushForward.exists_conj_frame`: the move to the torus of the frame.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup LieStrata

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H H' : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] [H'.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H' L] {b₀ : (rootSystem H).Base} {b₁ : (rootSystem H').Base}
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {N : ℕ} {C : CartanDatum (Fin N)}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b₀.support} {b : LieAlgebra.Basis b₁.support H'}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- The coroots of a frame are in `i` times the Lie algebra of the group. -/
theorem coroot_mem_lieAlgebra (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
    (hb : ∀ i, b.h i = ((coroot ((i : H'.root) : LieModule.Weight ℂ H' L) : H') : L)) :
    ∀ a ∈ b₁.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H').coroot a : H') ∈
      Gauge.lieAlgebra (matrixSubmonoid G) := by
  intro a ha
  refine (hF.mem_lieAlgebra _).2 ⟨(2 * Real.pi * Complex.I : ℂ) • b.h ⟨a, ha⟩, ?_, ?_⟩
  · rw [LinearMap.map_smulₛₗ, hF.conj_h]
    simp [map_ofNat]
  · rw [map_smul, hb]
    rfl

/-- **Tori with the level and the level points are moved to the torus of a frame.** -/
theorem exists_conj_frame (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
    (hb : ∀ i, b.h i = ((coroot ((i : H'.root) : LieModule.Weight ℂ H' L) : H') : L))
    (hC : IsFactorDecomposition H b₀ (fun _ ↦ C) e)
    (hcor : ∀ a ∈ b₀.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (matrixSubmonoid G)) :
    ∃ (u : G) (e' : (Σ _ : Unit, Fin N) ≃ ↥b₁.support), IsFactorDecomposition H' b₁ (fun _ ↦ C) e' ∧
      (∀ (K P : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [Nontrivial K] [TopologicalSpace P] [MulAction G P]
        (τ : CompactOperatorBundle G (Conjugation G) K P) (k : Unit → ℤ),
          HasLevel φ H (fun _ ↦ C) e τ k → HasLevel φ H' (fun _ ↦ C) e' τ k) ∧
      ∀ (k : Unit → ℕ) (σ : Unit → Fin N → ℤ) (t : G), IsLevelPoint φ H (fun _ ↦ C) e k σ t →
        u * t * u⁻¹ ∈ hF.torusGroup ∧ IsLevelPoint φ H' (fun _ ↦ C) e' k σ (u * t * u⁻¹) := by
  obtain ⟨u, f, hf, hfp⟩ := exists_conj_coroot hF.isCompactForm b₀ b₁ hcor
    (coroot_mem_lieAlgebra hF hb)
  have hC' : IsFactorDecomposition H' b₁ (fun _ ↦ C) (e.trans f) :=
    ⟨hC.isFiniteType, hC.isIndecomposable, fun j i i' ↦ (hfp _ _).trans (hC.pairing_eq j i i'),
      fun j j' i i' h ↦ (h (Subsingleton.elim _ _)).elim⟩
  refine ⟨u, e.trans f, hC', fun K P _ _ _ _ _ _ τ k h ↦ h.conj hf hC',
    fun k σ t ⟨y, hy, hyσ⟩ ↦ ?_⟩
  have h0 : toMatrix G (u * t * u⁻¹) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H').coroot (e.trans f x : H'.root) : H'))) := by
    let U : (Matrix n n ℂ)ˣ :=
      ⟨toMatrix G u, star (toMatrix G u), toMatrix_mul_star u, star_toMatrix_mul u⟩
    have h1 := Matrix.exp_units_conj U (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))
    rw [toMatrix_mul, toMatrix_mul, hy, toMatrix_inv]
    refine h1.symm.trans (congrArg _ ?_)
    simp only [Equiv.trans_apply, hf, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    rfl
  refine ⟨⟨y ∘ (e.trans f).symm, toMatrix_injective
    ((hF.toMatrix_torusElement _).trans (.trans ?_ h0.symm))⟩, y, h0, hyσ⟩
  rw [LieStrata.torusPoint, torusDir]
  congr 1
  change φ ((2 * Real.pi * Complex.I : ℂ) • ∑ j, _) = _
  rw [← (e.trans f).sum_comp]
  simp only [map_smul, map_sum, Finset.smul_sum, hb, Function.comp_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.coe_smul, smul_comm]
  rfl

end FurtherProofs.PushForward
