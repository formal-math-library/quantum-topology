import Canon.Lemmas.Checks.Proofs.AmenableSubfactor
import Canon.Lemmas.Checks.Proofs.SubfactorDepth
import Canon.Lemmas.FurtherTheorems.FiniteIndexHyperfinite.Subfactor
import Canon.Lemmas.FurtherTheorems.IndexFour.FiniteExtremal
import Canon.Subfactor.Conjugacy
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.GraphSeparation
import Canon.Subfactor.StronglyAmenable.Proofs

/-!
# Subfactors of finite depth are strongly amenable

A subfactor of a hyperfinite factor of type II₁ with a finite principal graph is strongly amenable,
so its standard invariant determines it up to conjugacy.

## Main results

* `FurtherTheorems.FiniteDepth.isStronglyAmenable`
* `FurtherTheorems.FiniteDepth.areConjugate_of_isStronglyAmenable`, `areConjugate`
-/

open Subfactor
open scoped ENNReal

universe u v w

namespace FurtherTheorems.FiniteDepth

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A subfactor with a finite principal graph is extremal. -/
theorem isExtremal {V : Type v} [Finite V] {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) :
    IsExtremal N M := by
  obtain ⟨hN, hM, hle, hidx, hΓ'⟩ := hΓ
  have hfd := isFiniteDepth_of_finite hΓ'
  obtain ⟨W, -, Δ, hΔ⟩ := id hfd
  exact Checks.isExtremal_of_isAmenable ⟨hN, hM, hle, hidx, W, Δ, hΔ,
    ((sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hle hidx hΔ).2 hfd).1⟩

/-- **A subfactor of finite depth of a hyperfinite factor is strongly amenable.** -/
theorem isStronglyAmenable {V : Type v} [Finite V] {Γ : PointedGraph V} (hM : M.IsHyperfiniteB)
    (hΓ : N.IsPrincipalGraph M Γ) : IsStronglyAmenable N M := by
  obtain ⟨𝔄, _, _, _, _, L, -, hL, -⟩ :=
    SmallIndexSubfactors.exists_lambdaLattice_of_isExtremal (isExtremal hΓ)
  have hfd := (ChecksSubfactorDepth.hasFiniteDepth_iff_finite hL hΓ).2 inferInstance
  exact (isStronglyAmenable_iff_of_isStandardInvariant hL).2
    ⟨FiniteIndex.isHyperfiniteB_of_jonesIndex_ne_top hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 hM, hM,
      L.isAmenable_of_hasFiniteDepth hfd, IndexFour.isExtremalOn_of_hasFiniteDepth hfd⟩

/-- The standard invariant determines a strongly amenable subfactor up to conjugacy. -/
theorem areConjugate_of_isStronglyAmenable {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    (hNM : IsStronglyAmenable N M) (hPQ : IsStronglyAmenable P Q)
    (h : HaveIsomorphicStandardInvariants N M P Q) : AreConjugate N M P Q := by
  obtain ⟨hN, hM, hle, hidx, hN', hM', -⟩ := id hNM
  obtain ⟨hP, hQ, hle', hidx', hP', hQ', -⟩ := id hPQ
  refine (exists_starAlgEquiv_iff_standardInvariant_isomorphic_proved N M P Q hle hle' hN hM hP hQ
    hN' hM' hP' hQ' hidx.lt_top hidx'.lt_top hNM hPQ).2.2 ?_
  obtain ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, hG⟩ := h
  intro 𝔄' 𝔅' _ _ _ _ _ _ _ _ G₁' G₂' h₁' h₂'
  exact ((SmallIndexSubfactors.standardInvariant_isomorphic h₁' h₁).trans hG).trans
    (SmallIndexSubfactors.standardInvariant_isomorphic h₂ h₂')

/-- **The standard invariant determines a subfactor of finite depth of a hyperfinite factor** up to
conjugacy. -/
theorem areConjugate {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q : VonNeumannAlgebra K} {V : Type v} [Finite V] {Γ : PointedGraph V}
    (hM : M.IsHyperfiniteB) (hQ : Q.IsHyperfiniteB) (hΓ : N.IsPrincipalGraph M Γ)
    (h : HaveIsomorphicStandardInvariants N M P Q) : AreConjugate N M P Q :=
  areConjugate_of_isStronglyAmenable (isStronglyAmenable hM hΓ) (isStronglyAmenable hQ
    ((FarTopology.Subfactor.isPrincipalGraph_congr (isExtremal hΓ) h Γ).1 hΓ)) h

end FurtherTheorems.FiniteDepth
