/-
The split property of a pure state of the chain as a type I property of the right half-chain.
-/
import Canon.Lemmas.Quantum.Lattice.SplitTypeI

/-!
# The split property of a pure state of the chain

Let `ω` be a pure state of the chain, whose sites are the integers, and let `ω_R` be its
restriction to the algebra of the right half-line `{0, 1, 2, …}`.  The split property is defined
in `Canon.Quantum.Lattice.SplitState` by quasi-equivalence of `ω` with the product of its two
restrictions.  Here it is shown to be the condition on one half-chain that is the usual definition:
the double commutant of the GNS representation of `ω_R` is a factor of type I, that is, a factor
isomorphic as a star algebra to all bounded operators on a Hilbert space.

## Main results

* `FurtherNotions.exists_isGNSTriple_restrictRegion`: the restriction of a state has a GNS triple.
* `FurtherNotions.isSplit_Ici_iff_forall`, `FurtherNotions.isSplit_Ici_iff_exists`: the split property is
  type I of the right half-chain, in every and in some GNS representation of `ω_R`.
* `FurtherNotions.isSplit_Ici_iff_isSplit_Iio`: the left half-chain gives the same condition.
-/

open Quantum.Lattice

universe u v

namespace FurtherNotions

section regions

variable {V : Type v} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

/-- The restriction of a state to the algebra of a set of sites has a GNS triple. -/
theorem exists_isGNSTriple_restrictRegion (Γ : Set V) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) (Θ : K),
      σ.IsGNSTriple (hι.restrictRegion Γ ω) Θ := by
  obtain ⟨H, _, _, _, π, Ω, hπ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hω
  exact StarAlgHom.exists_isGNSTriple_of_vector (π.comp (hι.regionAlgebra Γ).subtype) Ω
    (hι.restrictRegion Γ ω) fun a => hπ.inner_apply (a : A)

end regions

variable {d : ℤ → ℕ} {A : Type u} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp d X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra d ι) {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω)

include hω

/-- **The split property of a pure state of the chain.** A pure state `ω` has the split property
exactly when the double commutant of every GNS representation of its restriction to the right
half-chain is a factor of type I. -/
theorem isSplit_Ici_iff_forall :
    hι.IsSplit (Set.Ici 0) ω ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (σ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Θ : K),
        σ.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Θ →
          σ.generatedVonNeumannAlgebra.IsTypeI := by
  refine ⟨fun h K _ _ _ σ Θ hσ => (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ).1 h, fun h => ?_⟩
  obtain ⟨K, _, _, _, σ, Θ, hσ⟩ := exists_isGNSTriple_restrictRegion hι (Set.Ici 0) hω.1
  exact (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ).2 (h K σ Θ hσ)

/-- A pure state of the chain has the split property exactly when the double commutant of some GNS
representation of its restriction to the right half-chain is a factor of type I. -/
theorem isSplit_Ici_iff_exists :
    hι.IsSplit (Set.Ici 0) ω ↔
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (σ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Θ : K),
        σ.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Θ ∧
          σ.generatedVonNeumannAlgebra.IsTypeI := by
  refine ⟨fun h => ?_, fun ⟨K, _, _, _, σ, Θ, hσ, hI⟩ =>
    (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ).2 hI⟩
  obtain ⟨K, _, _, _, σ, Θ, hσ⟩ := exists_isGNSTriple_restrictRegion hι (Set.Ici 0) hω.1
  exact ⟨K, _, _, _, σ, Θ, hσ, (IsQuasiLocalAlgebra.isSplit_iff_isTypeI hω hσ).1 h⟩

omit hω in
/-- The split property does not distinguish the two half-chains. -/
theorem isSplit_Ici_iff_isSplit_Iio : hι.IsSplit (Set.Ici 0) ω ↔ hι.IsSplit (Set.Iio 0) ω := by
  rw [← Set.compl_Ici]
  exact ⟨fun h => h.compl, fun h => by simpa only [compl_compl] using h.compl⟩

end FurtherNotions
