import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Lemmas.FurtherTheorems.IndexFour.OuterPeriod
import Canon.Lemmas.FurtherTheorems.IndexFour.PairInvariance
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Conjugacy
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralGraph
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralModel
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralStructure
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Position
import Canon.Subfactor.ADE.Proofs.Existence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The standard invariants of index four with an extended diagram of type `D`

A subfactor of index four whose principal graph is the extended diagram of type `D` with `m + 3`
vertices is the subfactor of two outer involutions with a product of outer period `m`, and its
standard invariant is decided by the obstruction of the product, an `m`-th root of unity. So there
are `m` such standard invariants.

## Main results

* `FurtherTheorems.IndexFour.hasInvariants_affineDynkinD`: the count.
* `FurtherTheorems.IndexFour.exists_isDihedralTwist_of_isPrincipalGraph`: every subfactor of index four
  with such a principal graph is of this form.
-/

universe u v

open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open PointedGraph Subfactor

attribute [local instance 2000] StarSubalgebra.starModule

/-- **A subfactor of index four whose principal graph is an extended diagram of type `D`** is that
of two outer involutions. -/
theorem exists_isDihedralTwist_of_isPrincipalGraph {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} {V : Type v}
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4) {m : ℕ}
    (hm : 2 ≤ m) (h : Γ.Isomorphic (affineDynkinD (m + 2))) :
    ∃ (P : VonNeumannAlgebra H) (σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (u w : P.toStarSubalgebra) (γ : ℂ), P.IsIIOneFactor ∧ IsDihedralTwist σ τ m u w γ ∧
        IsDihedralPair σ τ N M ∧ γ ^ m = 1 := by
  obtain ⟨P, σ, τ, w, hP, -, -, -, -, hp, hw, -⟩ :=
    exists_isDihedralPair hΓ h4 h (isEnd_affineDynkinD (by omega))
      (exists_isEnd_affineDynkinD (by omega))
  obtain ⟨φ, hφ⟩ := exists_isTracialFactor hP
  have := hφ.nontrivial
  have hirr : IsIrreducible N M := by
    obtain ⟨ε, hε, hadj⟩ := isomorphic_symm h
    exact isIrreducible_of_isEnd hΓ h4 (hε ▸ (isEnd_affineDynkinD (by omega)).map ε hadj)
  have hcount : ∀ k, 1 ≤ k → 2 * Γ.walkCount (2 * k) Γ.base = cycleCount m k := fun k hk => by
    rw [walkCount_base_of_isomorphic h, walkCount_affineDynkinD_base hm hk]
  rcases exists_isTwist_or_isFree hφ.hasTrivialCentre (τ * σ) with ⟨l, u, γ, ht⟩ | hfree
  · have ht' : IsDihedralTwist σ τ l u w γ := ⟨hw, ht, hp.two_le hirr ht⟩
    obtain rfl : l = m := eq_of_cycleCount_eq fun k hk => by
      rw [← hcount k hk, walkCount_base_of_isomorphic (hp.isomorphic_affineDynkinD hφ hΓ h4 ht'),
        walkCount_affineDynkinD_base ht'.two_le hk]
    exact ⟨P, σ, τ, u, w, γ, hP, ht', hp, ht.pow_eq_one⟩
  · have h0 : 0 = m := eq_of_cycleCount_eq fun k hk => by
      rw [← hcount k hk,
        walkCount_base_of_isomorphic (hp.isomorphic_dynkinDInfty hφ hΓ h4 hw hfree),
        walkCount_dynkinDInfty_base hk]
    omega

/-- **The count for the extended diagrams of type `D`.** -/
theorem hasInvariants_affineDynkinD {n : ℕ} (hn : 4 ≤ n) :
    HasInvariants.{u, v} (affineDynkinD n) (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [Nat.add_sub_cancel]
  have : NeZero m := ⟨by omega⟩
  let e : Fin m ≃ rootsOfUnity m ℂ := (Finite.equivFinOfCardEq (Complex.card_rootsOfUnity m)).symm
  have he : ∀ i, ((e i : ℂˣ) : ℂ) ^ m = 1 := fun i => by
    have h := (mem_rootsOfUnity m (e i : ℂˣ)).1 (e i).2
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  choose L H _ _ _ _ _ _ P σ τ u w N M hP _ ht _ hNM hN hM hyp h4 hp using
    fun i => exists_isDihedralPair_of_pow_eq_one hm (he i)
  have hext : ∀ i, IsExtremal (N i) (M i) := fun i =>
    Checks.isExtremal_of_isAmenable (isAmenable_of_jonesIndex_eq_four (hN i) (hM i) (hNM i) (h4 i))
  have hgraph : ∀ i, (N i).IsPrincipalGraph (M i) (affineDynkinD (m + 2)) := fun i => by
    obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top (hN i) (hM i) (hNM i)
      (h4 i ▸ ENNReal.ofNat_ne_top)
    obtain ⟨φ, hφ⟩ := exists_isTracialFactor (hP i)
    exact isPrincipalGraph_of_isomorphic hΓ ((hp i).isomorphic_affineDynkinD hφ hΓ (h4 i) (ht i))
  refine ⟨H, _, _, _, N, M, fun i => ⟨hext i, hyp i, h4 i, hgraph i⟩, fun i j hij => ?_,
    fun K _ _ _ Q R W Δ hE hidx hΔ hu => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isTracialFactor (hP i)
    obtain ⟨ψ, hψ⟩ := exists_isTracialFactor (hP j)
    have := hφ.nontrivial
    have := hψ.nontrivial
    exact e.injective (Subtype.ext (Units.ext ((hp i).eq_of_areConjugate (hp j) hφ.hasTrivialCentre
      hψ.hasTrivialCentre (ht i) (ht j)
      (FiniteDepth.areConjugate (hyp i) (hyp j) (hgraph i) hij))))
  · have hiso := isomorphic_of_underlyingIsomorphic hΔ hidx
      (.inr (.inl ⟨m + 2, by omega, Equiv.refl _, rfl, fun _ _ => rfl⟩)) hu
    obtain ⟨S, σ', τ', u', w', γ, hS, ht', hp', hγ⟩ :=
      exists_isDihedralTwist_of_isPrincipalGraph hΔ hidx hm hiso
    have hi := ht (e.symm (rootsOfUnity.mkOfPowEq γ hγ))
    rw [e.apply_symm_apply, rootsOfUnity.val_mkOfPowEq_coe] at hi
    exact ⟨hiso, _, hp'.haveIsomorphicStandardInvariants ht' hi (hp _) hS (hP _) hE (hext _)⟩

end FurtherTheorems.IndexFour
