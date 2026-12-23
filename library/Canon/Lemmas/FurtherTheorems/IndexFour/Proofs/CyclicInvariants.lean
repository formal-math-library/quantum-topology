import Canon.Lemmas.FurtherTheorems.IndexFour.CyclicStructure
import Canon.Lemmas.FurtherTheorems.IndexFour.ExceptionalUnique
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Lemmas.FurtherTheorems.IndexFour.OuterPeriod
import Canon.Lemmas.FurtherTheorems.IndexFour.PairInvariance
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Conjugacy
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicGraph
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicModel
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Position
import Canon.Subfactor.ADE.Proofs.Existence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The standard invariants of index four with a cycle as principal graph

A subfactor of index four whose principal graph is the cycle of length `2 n` is the subfactor of an
automorphism of outer period `n`, and its standard invariant is decided by the obstruction, an
`n`-th root of unity. So there are `n` such standard invariants.

## Main results

* `FurtherTheorems.IndexFour.hasInvariants_affineDynkinA`: the count.
* `FurtherTheorems.IndexFour.exists_isTwist_of_isPrincipalGraph`: every subfactor of index four with
  such a principal graph is of this form.
-/

universe u v

open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open PointedGraph Subfactor Module

attribute [local instance 2000] StarSubalgebra.starModule

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V} {n : ℕ}

/-- A subfactor whose principal graph is a cycle is not irreducible. -/
theorem not_isIrreducible_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : jonesIndex N M = 4) (hn : 1 ≤ n) (h : Γ.Isomorphic (affineDynkinA (2 * n - 1))) :
    ¬ IsIrreducible N M := fun hirr => by
  obtain ⟨𝔄, _, _, _, _, G, -, -, hG⟩ := exists_lambdaLattice hΓ.1 hΓ.2.1 hΓ.2.2.1 h4
  have h1 := finrank_alg_eq_walkCount
    ((SmallIndexSubfactors.isPrincipalGraph_iff_lattice hG).1 hΓ) 1
  rw [walkCount_base_of_isomorphic h, walkCount_affineDynkinA_base hn] at h1
  have h2 := centralBinom_le_cycleCount n 1
  have h3 : G.alg 0 1 = ⊥ := (SmallIndexSubfactors.isIrreducible_iff hG).1 hirr
  have := G.nontrivial
  rw [← h1, h3] at h2
  exact absurd (h2.trans_eq Subalgebra.finrank_bot) (by decide)

/-- **A subfactor of index four whose principal graph is the cycle of length `2 n`** is that of an
automorphism of outer period `n`. -/
theorem exists_isTwist_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : jonesIndex N M = 4) (hn : 1 ≤ n) (h : Γ.Isomorphic (affineDynkinA (2 * n - 1))) :
    ∃ (θ : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (u : N.toStarSubalgebra) (γ : ℂ),
      IsTwist θ n u γ ∧ IsCyclicPair θ N M ∧ γ ^ n = 1 := by
  obtain ⟨θ, hp⟩ := exists_isCyclicPair hΓ.1 hΓ.2.1 hΓ.2.2.1 h4
    (not_isIrreducible_of_isPrincipalGraph hΓ h4 hn h)
  obtain ⟨φ, hφ⟩ := exists_isTracialFactor hΓ.1
  have := hφ.nontrivial
  have hcount := fun k => (walkCount_base_of_isomorphic h (2 * k)).trans
    (walkCount_affineDynkinA_base hn k)
  rcases exists_isTwist_or_isFree hφ.hasTrivialCentre θ with ⟨m, u, γ, ht⟩ | hfree
  · obtain rfl : m = n := eq_of_cycleCount_eq fun k _ => by
      rw [← hcount, walkCount_base_of_isomorphic (hp.isomorphic_affineDynkinA hφ hΓ h4 ht),
        walkCount_affineDynkinA_base ht.pos]
    exact ⟨θ, u, γ, ht, hp, ht.pow_eq_one⟩
  · have h0 : 0 = n := eq_of_cycleCount_eq fun k _ => by
      rw [← hcount, walkCount_base_of_isomorphic (hp.isomorphic_dynkinAInftyInfty hφ hΓ h4 hfree),
        walkCount_dynkinAInftyInfty_base]
    omega

/-- **The count for the cycles of even length.** -/
theorem hasInvariants_affineDynkinA (hn : 1 ≤ n) :
    HasInvariants.{u, v} (affineDynkinA (2 * n - 1)) n := by
  have : NeZero n := ⟨by omega⟩
  let e : Fin n ≃ rootsOfUnity n ℂ := (Finite.equivFinOfCardEq (Complex.card_rootsOfUnity n)).symm
  have he : ∀ i, ((e i : ℂˣ) : ℂ) ^ n = 1 := fun i => by
    have h := (mem_rootsOfUnity n (e i : ℂˣ)).1 (e i).2
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  choose L H _ _ _ _ _ _ P θ u N M hP _ ht hNM hN hM hyp h4 hp using
    fun i => exists_isCyclicPair_of_pow_eq_one hn (he i)
  have hext : ∀ i, IsExtremal (N i) (M i) := fun i =>
    Checks.isExtremal_of_isAmenable (isAmenable_of_jonesIndex_eq_four (hN i) (hM i) (hNM i) (h4 i))
  have hgraph : ∀ i, (N i).IsPrincipalGraph (M i) (affineDynkinA (2 * n - 1)) := fun i => by
    obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top (hN i) (hM i) (hNM i)
      (h4 i ▸ ENNReal.ofNat_ne_top)
    obtain ⟨φ, hφ⟩ := exists_isTracialFactor (hP i)
    exact isPrincipalGraph_of_isomorphic hΓ ((hp i).isomorphic_affineDynkinA hφ hΓ (h4 i) (ht i))
  refine ⟨H, _, _, _, N, M, fun i => ⟨hext i, hyp i, h4 i, hgraph i⟩, fun i j hij => ?_,
    fun K _ _ _ Q R W Δ hE hidx hΔ hu => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isTracialFactor (hP i)
    obtain ⟨ψ, hψ⟩ := exists_isTracialFactor (hP j)
    have := hφ.nontrivial
    have := hψ.nontrivial
    exact e.injective (Subtype.ext (Units.ext ((hp i).eq_of_areConjugate (hp j) hψ.hasTrivialCentre
      (ht i) (ht j) (FiniteDepth.areConjugate (hyp i) (hyp j) (hgraph i) hij))))
  · have hiso := isomorphic_of_underlyingIsomorphic hΔ hidx
      (.inl ⟨2 * n - 1, by omega, Equiv.refl _, rfl, fun _ _ => rfl⟩) hu
    obtain ⟨θ', u', γ, ht', hp', hγ⟩ := exists_isTwist_of_isPrincipalGraph hΔ hidx hn hiso
    have hi := ht (e.symm (rootsOfUnity.mkOfPowEq γ hγ))
    rw [e.apply_symm_apply, rootsOfUnity.val_mkOfPowEq_coe] at hi
    exact ⟨hiso, _, hp'.haveIsomorphicStandardInvariants ht' hi (hp _) hE.1 (hP _) hE (hext _)⟩

end FurtherTheorems.IndexFour
