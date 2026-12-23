import Canon.Lemmas.FurtherTheorems.IndexFour.InfiniteExtremal
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Conjugacy
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Weight

/-!
# The subfactors of index four with principal graph `A∞` or `D∞` up to conjugacy

A subfactor of index four of a hyperfinite factor of type II₁ with principal graph `A∞` or `D∞` is
hyperfinite, and the trace is extremal on its standard invariant. So these subfactors are strongly
amenable, and their standard invariants determine them up to conjugacy.

## Main results

* `FurtherTheorems.IndexFour.isStronglyAmenable_of_isomorphic_dynkinAInfty`,
  `FurtherTheorems.IndexFour.isStronglyAmenable_of_isomorphic_dynkinDInfty`
* `FurtherTheorems.IndexFour.areConjugate_of_infinite`
-/

open Module PointedGraph Subfactor VonNeumannAlgebra

universe u v w

namespace FurtherTheorems.IndexFour

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- A subfactor of index four of a hyperfinite factor is strongly amenable if the trace is extremal
on every standard λ-lattice of modulus two with its principal graph. -/
theorem isStronglyAmenable_of_isExtremalOn (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (hM : M.IsHyperfiniteB)
    (h : ∀ {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄},
      L.IsStandard → L.modulus = 2 → Γ.Isomorphic L.principalGraph → L.IsExtremalOn (L.core 0)) :
    IsStronglyAmenable N M := by
  obtain ⟨𝔄, _, _, _, _, L, hst, hd, hL⟩ := exists_lambdaLattice hΓ.1 hΓ.2.1 hΓ.2.2.1 h4
  refine (isStronglyAmenable_iff_of_isStandardInvariant hL).2 ⟨
    FiniteIndex.isHyperfiniteB_of_jonesIndex_ne_top hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 hM, hM, ?_,
    h hst hd ((SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL).1 hΓ)⟩
  show L.principalGraph.graphNorm ^ 2 = _
  rw [graphNorm_eq_two ((SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL).2
    ⟨.refl _, rfl, fun _ _ => rfl⟩) h4, hd]
  norm_num

/-- **The subfactors with graph `A∞`** of a hyperfinite factor are strongly amenable. -/
theorem isStronglyAmenable_of_isomorphic_dynkinAInfty (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : jonesIndex N M = 4) (h : Γ.Isomorphic dynkinAInfty) (hyp : M.IsHyperfiniteB) :
    IsStronglyAmenable N M :=
  isStronglyAmenable_of_isExtremalOn hΓ h4 hyp fun _ hd hL =>
    isExtremalOn_of_finrank_eq_catalan hd fun k =>
      (finrank_alg_eq_walkCount (isomorphic_trans (isomorphic_symm h) hL) k).trans
        (SmallIndexSubfactors.walkCount_dynkinAInfty_two_mul k)

/-- **The subfactors with graph `D∞`** of a hyperfinite factor are strongly amenable. -/
theorem isStronglyAmenable_of_isomorphic_dynkinDInfty (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : jonesIndex N M = 4) (h : Γ.Isomorphic dynkinDInfty) (hyp : M.IsHyperfiniteB) :
    IsStronglyAmenable N M :=
  isStronglyAmenable_of_isExtremalOn hΓ h4 hyp fun hst hd hL => by
    have e := isomorphic_trans (isomorphic_symm h) hL
    have := e.choose.infinite_iff.1 inferInstance
    have hf := isLeafFork_dynkinDInfty hd e
    exact isExtremalOn_of_isLeafFork hf (hf.isGeneratedFrom hst fun _ => exists_fst_eq hst)

/-- **The standard invariant determines a subfactor with graph `A∞` or `D∞`** of index four in a
hyperfinite factor up to conjugacy. -/
theorem areConjugate_of_infinite {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    (hΔ : Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinDInfty) (hM : M.IsHyperfiniteB)
    (hQ : Q.IsHyperfiniteB) (h4 : jonesIndex N M = 4) (hΓ : N.IsPrincipalGraph M Γ)
    (h : HaveIsomorphicStandardInvariants N M P Q) : AreConjugate N M P Q := by
  have hΓ' : P.IsPrincipalGraph Q Γ := (FarTopology.Subfactor.isPrincipalGraph_congr
    (Checks.isExtremal_of_isAmenable (isAmenable_of_jonesIndex_eq_four hΓ.1 hΓ.2.1 hΓ.2.2.1 h4)) h
      Γ).1 hΓ
  have h4' : jonesIndex P Q = 4 := (SmallIndexSubfactors.jonesIndex_congr h).symm.trans h4
  refine FiniteDepth.areConjugate_of_isStronglyAmenable ?_ ?_ h <;> rcases hΔ with hΔ | hΔ
  · exact isStronglyAmenable_of_isomorphic_dynkinAInfty hΓ h4 hΔ hM
  · exact isStronglyAmenable_of_isomorphic_dynkinDInfty hΓ h4 hΔ hM
  · exact isStronglyAmenable_of_isomorphic_dynkinAInfty hΓ' h4' hΔ hQ
  · exact isStronglyAmenable_of_isomorphic_dynkinDInfty hΓ' h4' hΔ hQ

end FurtherTheorems.IndexFour
