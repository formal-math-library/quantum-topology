import Canon.Lemmas.FurtherTheorems.IndexFour.ExceptionalUnique
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.ExceptionalModels
import Canon.Subfactor.SmallIndex.Proofs.GroupSubgroupExistence

/-!
# One standard invariant of index four for each exceptional or infinite diagram

Two subfactors of index four whose principal graph is the same extended diagram `E₆`, `E₇`, `E₈`, or
the one-sided path, or the infinite diagram of type `D`, have isomorphic standard invariants,
because the λ-lattices of modulus two with these principal graphs are unique. So one hyperfinite
subfactor with such a principal graph is enough for the count.

## Main results

* `FurtherTheorems.IndexFour.haveIsomorphicStandardInvariants`: uniqueness.
* `FurtherTheorems.IndexFour.hasInvariants_one`: the count, given one hyperfinite subfactor.
* `FurtherTheorems.IndexFour.hasInvariants_affineDynkinE`: the count for `E₆`, `E₇` and `E₈`.
-/

open PointedGraph Subfactor

universe u v w

namespace FurtherTheorems.IndexFour

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {V : Type w} {Γ : PointedGraph V}

/-- **Uniqueness.** Two subfactors of index four with the same exceptional or infinite diagram as
principal graph have isomorphic standard invariants. -/
theorem haveIsomorphicStandardInvariants
    (hΓ : Γ.Isomorphic affineDynkinE6 ∨ Γ.Isomorphic affineDynkinE7 ∨ Γ.Isomorphic affineDynkinE8 ∨
      Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinDInfty)
    (h : VonNeumannAlgebra.IsPrincipalGraph N M Γ) (h4 : VonNeumannAlgebra.jonesIndex N M = 4)
    (h' : VonNeumannAlgebra.IsPrincipalGraph P Q Γ)
    (h4' : VonNeumannAlgebra.jonesIndex P Q = 4) : HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨𝔄, _, _, _, _, L, hst, hd, hL⟩ := exists_lambdaLattice h.1 h.2.1 h.2.2.1 h4
  obtain ⟨𝔅, _, _, _, _, L', hst', hd', hL'⟩ := exists_lambdaLattice h'.1 h'.2.1 h'.2.2.1 h4'
  refine ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, _, _, hL, hL',
    LambdaLattice.isomorphic_toCommutingSquareLattice_iff.2 ?_⟩
  have g := (SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL).1 h
  have g' := (SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL').1 h'
  rcases hΓ with e | e | e | e | e <;>
    have i := isomorphic_trans (isomorphic_symm e) g <;>
    have i' := isomorphic_trans (isomorphic_symm e) g'
  · exact isomorphic_affineDynkinE6 hst hst' hd hd' i i'
  · exact isomorphic_affineDynkinE7 hst hst' hd hd' i i'
  · exact isomorphic_affineDynkinE8 hst hst' hd hd' i i'
  · exact isomorphic_dynkinAInfty hd hd' i i'
  · exact isomorphic_dynkinDInfty hst hst' hd hd' i i'

/-- **The count.** An exceptional or infinite diagram that is the principal graph of a hyperfinite
subfactor of index four is the principal graph of exactly one standard invariant of index four. -/
theorem hasInvariants_one {V : Type} {Γ : PointedGraph V}
    (hΓ : Γ.Isomorphic affineDynkinE6 ∨ Γ.Isomorphic affineDynkinE7 ∨ Γ.Isomorphic affineDynkinE8 ∨
      Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinDInfty)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} (hM : M.IsHyperfiniteB)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) (h : VonNeumannAlgebra.IsPrincipalGraph N M Γ) :
    HasInvariants.{v, w} Γ 1 := by
  refine ⟨fun _ => H, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => N, fun _ => M, fun _ => ⟨Checks.isExtremal_of_isAmenable
      (isAmenable_of_jonesIndex_eq_four h.1 h.2.1 h.2.2.1 h4), hM, h4, h⟩,
    fun i j _ => Subsingleton.elim i j, fun K _ _ _ P Q W Δ _ h4' hΔ hu => ?_⟩
  have e := isomorphic_of_underlyingIsomorphic hΔ h4' (isMarkedDiagram_of_isPrincipalGraph h h4) hu
  exact ⟨e, 0, haveIsomorphicStandardInvariants hΓ (isPrincipalGraph_of_isomorphic hΔ e) h4' h h4⟩

/-- **The count for the exceptional diagrams.** -/
theorem hasInvariants_affineDynkinE {V : Type} {Γ : PointedGraph V}
    (hΓ : Γ.Isomorphic affineDynkinE6 ∨ Γ.Isomorphic affineDynkinE7 ∨
      Γ.Isomorphic affineDynkinE8) : HasInvariants.{v, w} Γ 1 := by
  obtain ⟨H, _, _, _, R, -, hR, hyp, -⟩ :=
    SmallIndexSubfactors.exists_hyperfinite_outerAction.{0} Unit
  obtain ⟨N, h4, hN⟩ : ∃ N, VonNeumannAlgebra.jonesIndex N R = 4 ∧
      VonNeumannAlgebra.IsPrincipalGraph N R Γ := by
    rcases hΓ with e | e | e
    · obtain ⟨N, h4, hN⟩ := exists_isPrincipalGraph_affineDynkinE6 R hR hyp
      exact ⟨N, h4, isPrincipalGraph_of_isomorphic hN (isomorphic_symm e)⟩
    · obtain ⟨N, h4, hN⟩ := exists_isPrincipalGraph_affineDynkinE7 R hR hyp
      exact ⟨N, h4, isPrincipalGraph_of_isomorphic hN (isomorphic_symm e)⟩
    · obtain ⟨N, h4, hN⟩ := exists_isPrincipalGraph_affineDynkinE8 R hR hyp
      exact ⟨N, h4, isPrincipalGraph_of_isomorphic hN (isomorphic_symm e)⟩
  exact hasInvariants_one (by tauto) hyp h4 hN

end FurtherTheorems.IndexFour
