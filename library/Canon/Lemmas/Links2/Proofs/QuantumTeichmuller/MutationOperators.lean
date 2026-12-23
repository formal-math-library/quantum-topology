/-
The mutation operators of the quantum dilogarithm identities and the official intertwiners.
-/
import Canon.Lemmas.Links2.QuantumCluster.Dilog
import Canon.Lemmas.Links2.QuantumCluster.Representation

/-!
# Mutation operators

A mutation operator of the proofs is a multiple of `Φ^ħ(x k) K`, or of `Φ^ħ(x k) Φ^ħ(x̃ k)⁻¹ K` for
the symplectic double, where `K` is a bounded operator that carries each generator to its image
under the monomial part of the mutation.  Officially `K` is a unitary and the product is not scaled.
So the official intertwiners are the unitary mutation operators, and the other ones are their
multiples.

## Main results

* `Published2.Links.QuantumCluster.mutatedBasis_eq`: the mutation of a basis.
* `Published2.Links.QuantumCluster.oppositeVector_eq`: the vectors of the generators `x̃ p`.
* `Published2.Links.QuantumCluster.isXMutationOperator_iff`: the mutation operators of a feed.
* `Published2.Links.QuantumCluster.isDoubleMutationOperator_iff`: those of its symplectic double.
-/

noncomputable section

open Cluster WeylSystem

namespace Published2.Links.QuantumCluster

open Published2.QuantumCluster

section Unitary

variable {E H H' : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {W : E → H →L[ℂ] H} {W' : E → H' →L[ℂ] H'} {L : E →ₗ[ℝ] E} {U : H →L[ℂ] H}

/-- Let the unitary `T` be a multiple of `U K`, where `U` is a unitary and `K` intertwines two
systems of operators.  Then `K` can be taken to be a unitary, and `T` to be equal to `U K`. -/
theorem exists_intertwines_smul_iff [Nontrivial H] (hU : U ∈ unitary (H →L[ℂ] H))
    (T : H' ≃ₗᵢ[ℂ] H) :
    (∃ (c : ℂ) (K : H' →L[ℂ] H), Intertwines W' W L K ∧
        T.toLinearIsometry.toContinuousLinearMap = c • (U ∘L K)) ↔
      ∃ K : H' ≃ₗᵢ[ℂ] H, (∀ v x, K (W' v x) = W (L v) (K x)) ∧
        T.toLinearIsometry.toContinuousLinearMap =
          U ∘L K.toLinearIsometry.toContinuousLinearMap := by
  refine ⟨fun ⟨c, K, hK, hT⟩ => ?_, fun ⟨K, hK, hT⟩ =>
    ⟨1, K.toLinearIsometry.toContinuousLinearMap, hK, by rw [one_smul, hT]⟩⟩
  let V : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have hV : ∀ x, V x = U x := fun _ => rfl
  have key : ∀ x, V.symm (T x) = c • K x := fun x => by
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hV]
    exact DFunLike.congr_fun hT x
  refine ⟨T.trans V.symm, fun v x => ?_, ContinuousLinearMap.ext fun x => ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, key, key, hK, map_smul]
  · exact (V.apply_symm_apply (T x)).symm

/-- Let `K₀` be a unitary that intertwines two systems of operators along a surjection, where the
second one is an irreducible Weyl system.  The other intertwining operators are its multiples. -/
theorem exists_intertwines_smul_iff_of_surjective {ω : LinearMap.BilinForm ℝ E}
    (hW : WeylSystem ω W) (hirr : WeylSystem.Irreducible W) (hL : Function.Surjective L)
    {K₀ : H' ≃ₗᵢ[ℂ] H} (h₀ : ∀ v x, K₀ (W' v x) = W (L v) (K₀ x)) (T : H' →L[ℂ] H) :
    (∃ (c : ℂ) (K : H' →L[ℂ] H), Intertwines W' W L K ∧ T = c • (U ∘L K)) ↔
      ∃ c : ℂ, T = c • (U ∘L K₀.toLinearIsometry.toContinuousLinearMap) := by
  refine ⟨fun ⟨c, K, hK, hT⟩ => ?_, fun ⟨c, hT⟩ =>
    ⟨c, K₀.toLinearIsometry.toContinuousLinearMap, h₀, hT⟩⟩
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute hW hirr
    (T := K ∘L K₀.symm.toLinearIsometry.toContinuousLinearMap) fun v => by
      obtain ⟨v, rfl⟩ := hL v
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := K₀.surjective x
      change K (K₀.symm (W (L v) (K₀ x))) = W (L v) (K (K₀.symm (K₀ x)))
      rw [← h₀, K₀.symm_apply_apply, K₀.symm_apply_apply, hK]
  have hK' : K = a • K₀.toLinearIsometry.toContinuousLinearMap := by
    ext x
    have h := DFunLike.congr_fun ha (K₀ x)
    change K (K₀.symm (K₀ x)) = _ at h
    rwa [K₀.symm_apply_apply] at h
  exact ⟨c * a, by rw [hT, hK', ContinuousLinearMap.comp_smul, smul_smul]⟩

end Unitary

variable {I : Type*} [DecidableEq I]

/-- **The mutation of a basis** is the same. -/
theorem mutatedBasis_eq {Λ : Type*} [AddCommGroup Λ] (ε : Matrix I I ℤ) (k : I) (e : I → Λ) :
    mutatedBasis ε k e = QuantumTeichmuller.frameMutation ε k e :=
  rfl

variable [Fintype I]

/-- **The vectors of the generators `x̃ p`** are the same. -/
theorem oppositeVector_eq (f : RationalFeed I) (p : I) :
    oppositeVector ℝ f p = QuantumTeichmuller.doubleXTilde f.ε p :=
  rfl

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {f : RationalFeed I} {ħ : ℝ} {k : I}

omit [DecidableEq I] in
/-- The quantum dilogarithm of a generator is a unitary. -/
theorem calculus_dilog_mem_unitary {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U) (hħ : 0 < ħ) :
    hU.calculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∈ unitary (H →L[ℂ] H) :=
  hU.calculus_mem_unitary (QuantumTeichmuller.norm_fockGoncharovPhiLine
    (div_pos hħ (Rat.cast_pos.2 (f.d_pos k))))

section X

variable {lam : LinearMap.ker (latticeForm ℝ f) →ₗ[ℝ] ℝ} {W : (I → ℝ) → H →L[ℂ] H}
  {W' : (I → ℝ) → H' →L[ℂ] H'} (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)

include hW in
/-- A representation of the Heisenberg algebra of a feed as a Weyl system of the proofs. -/
theorem weylSystem_xForm :
    WeylSystem (QuantumTeichmuller.xForm ħ f.ε fun q => (f.d q : ℝ)) W :=
  smul_latticeForm f ħ ▸ hW.weylSystem

/-- **The mutation operators of a feed.**  The unitary mutation operators of the proofs are the
official intertwiners of the mutation. -/
theorem isXMutationOperator_iff (hħ : 0 < ħ) (T : H' ≃ₗᵢ[ℂ] H) :
    QuantumTeichmuller.IsXMutationOperator ħ (fun q => (f.d q : ℝ)) f.ε k (weylSystem_xForm hW) W'
        T.toLinearIsometry.toContinuousLinearMap ↔
      IsMutationIntertwiner k hW W' T.toLinearIsometry.toContinuousLinearMap := by
  have := hW.nontrivial
  rw [IsMutationIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
  exact exists_intertwines_smul_iff (calculus_dilog_mem_unitary _ hħ) T

/-- The mutation operators of the proofs are the multiples of an official intertwiner. -/
theorem isXMutationOperator_iff_exists_smul {T₀ : H' →L[ℂ] H}
    (h₀ : IsMutationIntertwiner k hW W' T₀) (T : H' →L[ℂ] H) :
    QuantumTeichmuller.IsXMutationOperator ħ (fun q => (f.d q : ℝ)) f.ε k (weylSystem_xForm hW)
      W' T ↔ ∃ c : ℂ, T = c • T₀ := by
  obtain ⟨K₀, hK₀, rfl⟩ := h₀
  rw [UnitaryGroup.functionalCalculus_eq_calculus]
  exact exists_intertwines_smul_iff_of_surjective hW.weylSystem hW.irreducible
    (monomialMap_involutive f.ε k).surjective hK₀ T

end X

section Double

variable {lam : LinearMap.ker (doubleForm ℝ f) →ₗ[ℝ] ℝ} {W : (I → ℝ) × (I → ℝ) → H →L[ℂ] H}
  {W' : (I → ℝ) × (I → ℝ) → H' →L[ℂ] H'}
  (hW : IsHeisenbergRepresentation (doubleForm ℝ f) ħ lam W)

include hW in
/-- A representation of the Heisenberg algebra of the symplectic double of a feed as a Weyl system
of the proofs. -/
theorem weylSystem_doubleForm :
    WeylSystem (QuantumTeichmuller.doubleForm ħ f.ε fun q => (f.d q : ℝ)) W :=
  smul_doubleForm f ħ ▸ hW.weylSystem

/-- **The mutation operators of the symplectic double.**  The unitary mutation operators of the
proofs are the official intertwiners of the mutation. -/
theorem isDoubleMutationOperator_iff (hħ : 0 < ħ) (T : H' ≃ₗᵢ[ℂ] H) :
    QuantumTeichmuller.IsDoubleMutationOperator ħ (fun q => (f.d q : ℝ)) f.ε k
        (weylSystem_doubleForm hW) W' T.toLinearIsometry.toContinuousLinearMap ↔
      IsDoubleMutationIntertwiner k hW W' T.toLinearIsometry.toContinuousLinearMap := by
  have := hW.nontrivial
  have h₁ := calculus_dilog_mem_unitary (f := f) (k := k) (hW.unitaryGroup (Pi.single k 1, 0)) hħ
  have h₂ := Unitary.star_mem (calculus_dilog_mem_unitary (f := f) (k := k)
    (hW.unitaryGroup (oppositeVector ℝ f k)) hħ)
  rw [← map_star] at h₂
  have h := exists_intertwines_smul_iff (W := W) (W' := W') (L := doubleMonomialMap ℝ f.ε k)
    (mul_mem h₁ h₂) T
  rw [IsDoubleMutationIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus,
    UnitaryGroup.functionalCalculus_eq_calculus]
  refine Iff.trans ?_ h
  rw [doubleMonomialMap_eq]
  exact Iff.rfl

/-- The mutation operators of the proofs are the multiples of an official intertwiner. -/
theorem isDoubleMutationOperator_iff_exists_smul {T₀ : H' →L[ℂ] H}
    (h₀ : IsDoubleMutationIntertwiner k hW W' T₀) (T : H' →L[ℂ] H) :
    QuantumTeichmuller.IsDoubleMutationOperator ħ (fun q => (f.d q : ℝ)) f.ε k
        (weylSystem_doubleForm hW) W' T ↔ ∃ c : ℂ, T = c • T₀ := by
  obtain ⟨K₀, hK₀, rfl⟩ := h₀
  rw [UnitaryGroup.functionalCalculus_eq_calculus, UnitaryGroup.functionalCalculus_eq_calculus,
    ← ContinuousLinearMap.comp_assoc]
  exact exists_intertwines_smul_iff_of_surjective hW.weylSystem hW.irreducible
    (doubleMonomialMap_eq f.ε k ▸ (doubleMonomialMap_involutive f k).surjective)
    (doubleMonomialMap_eq f.ε k ▸ hK₀) T

end Double

end Published2.Links.QuantumCluster
