/-
The subfactors of index four of a hyperfinite factor, from the standard invariants.
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Weight
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.Subfactor.TracialLatticeConjugacy
import Canon.Subfactor.ADE.Proofs.Existence
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Subfactors of index four of a given hyperfinite factor

When a pointed graph is the principal graph of exactly `c` standard invariants of index four, and
these determine their subfactors, every hyperfinite factor of type II₁ has exactly `c` subfactors of
index four with this principal graph.

## Main results

* `FurtherTheorems.IndexFour.haveIsomorphicStandardInvariants_of_areConjugate`
* `FurtherTheorems.IndexFour.HasInvariants.exists_subfactors`
-/

open scoped ENNReal
open Subfactor VonNeumannAlgebra

universe u v w

namespace FurtherTheorems.IndexFour

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- Conjugate extremal inclusions have isomorphic standard invariants. -/
theorem haveIsomorphicStandardInvariants_of_areConjugate (hNM : IsExtremal N M)
    (hPQ : IsExtremal P Q) (h : AreConjugate N M P Q) :
    HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨𝔄, _, _, _, _, L, -, hL, -⟩ := SmallIndexSubfactors.exists_lambdaLattice_of_isExtremal hNM
  obtain ⟨𝔅, _, _, _, _, L', -, hL', -⟩ :=
    SmallIndexSubfactors.exists_lambdaLattice_of_isExtremal hPQ
  refine (SmallIndexSubfactors.haveIsomorphic_iff hL hL').2 ?_
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, hφe, hφR, -⟩ := hL
  obtain ⟨-, B', _, _, _, _, T', e', tr', hT', φ', hφ', hφe', hφR', -⟩ := hL'
  exact h.isomorphic_of_realisations hT φ hφ hφe
    (Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR) hT' φ' hφ' hφe'
    (Tower.tr_eq_of_realises_toCommutingSquareLattice hT' φ' hφR')

end

/-- **Subfactors from standard invariants.** If the pointed graph `Γ` is the principal graph of
exactly `c` standard invariants of index four, and these determine the subfactors of hyperfinite
factors, then every hyperfinite factor of type II₁ has exactly `c` subfactors of index four with the
principal graph `Γ`, up to conjugacy. -/
theorem HasInvariants.exists_subfactors {V : Type} {Γ : PointedGraph V} {c : ℕ}
    (h : HasInvariants.{v, w} Γ c)
    (hconj : ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (P Q : VonNeumannAlgebra K) (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
      [CompleteSpace L] (N M : VonNeumannAlgebra L), Q.IsHyperfiniteB → M.IsHyperfiniteB →
      jonesIndex P Q = 4 → IsPrincipalGraph P Q Γ → HaveIsomorphicStandardInvariants P Q N M →
        AreConjugate P Q N M)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor) (hyp : R.IsHyperfiniteB) :
    ∃ N : Fin c → VonNeumannAlgebra H,
      (∀ i, jonesIndex (N i) R = 4 ∧ IsPrincipalGraph (N i) R Γ) ∧
      (∀ i j, AreConjugate (N i) R (N j) R → i = j) ∧
      ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K) (W : Type w) (Δ : PointedGraph W),
        IsFiniteIndexHyperfiniteSubfactor P Q → jonesIndex P Q = 4 →
        IsPrincipalGraph P Q Δ → Δ.UnderlyingIsomorphic Γ →
          Δ.Isomorphic Γ ∧ ∃ i, AreConjugate P Q (N i) R := by
  obtain ⟨L, _, _, _, A, B, hAB, hinj, hall⟩ := h
  choose N hN hNΓ using fun i => (hAB i).2.2.2.exists_of_isHyperfiniteB (hAB i).2.1 R hR hyp
  refine ⟨N, fun i => ⟨?_, hNΓ i⟩, fun i j hij => hinj i j
    (haveIsomorphicStandardInvariants_of_areConjugate (hAB i).1 (hAB j).1 ?_),
    fun K _ _ _ P Q W Δ hPQ hidx hΔ hiso => ?_⟩
  · obtain ⟨φ, hφ⟩ := hN i
    exact (jonesIndex_eq_of_starAlgEquiv (hAB i).2.2.2.2.1 hR φ (hAB i).2.2.2.2.2.1 (hNΓ i).2.2.1
      hφ (hAB i).2.2.2.1).trans (hAB i).2.2.1
  · obtain ⟨φ, hφ⟩ := hN i
    obtain ⟨ψ, hψ⟩ := hN j
    obtain ⟨θ, hθ⟩ := hij
    refine ⟨(φ.trans θ).trans ψ.symm, fun x => ?_⟩
    rw [← hφ, ← hθ, ← hψ]
    show (ψ (ψ.symm (θ (φ x))) : H →L[ℂ] H) ∈ N j ↔ _
    rw [ψ.apply_symm_apply]
  · obtain ⟨h1, i, hi⟩ := hall K P Q W Δ (Checks.isExtremal_of_isAmenable
      (isAmenable_of_jonesIndex_eq_four hΔ.1 hΔ.2.1 hΔ.2.2.1 hidx)) hidx hΔ hiso
    obtain ⟨θ, hθ⟩ := hconj K P Q (L i) (A i) (B i) hPQ.2.2.2.1 (hAB i).2.1 hidx
      (isPrincipalGraph_of_isomorphic hΔ h1) hi
    obtain ⟨φ, hφ⟩ := hN i
    exact ⟨h1, i, θ.trans φ, fun x => (hφ (θ x)).trans (hθ x)⟩

end FurtherTheorems.IndexFour
