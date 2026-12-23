import Canon.Lemmas.Links2.LocalCoefficients.Relative
import Canon.Published2.LocalCoefficients.Acyclic

/-!
# Acyclic pairs in terms of chains

A pair `(X, A)` is acyclic for local coefficients exactly if every relative cycle is a relative
boundary.
-/

universe u v w

namespace Published2.LocalCoefficients

/-- A pair is acyclic exactly if every chain whose boundary lies in the subspace differs from a
boundary by a chain of the subspace. In degree zero this is asked of every chain. -/
theorem isAcyclicPair_iff {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
    {L : LocalSystem.{u, v, w} R X} {A : Set X} : IsAcyclicPair L A ↔
      (∀ c : Chain L 0, ∃ d, boundary L 0 d - c ∈ chainsIn L A 0) ∧
        ∀ (n : ℕ) (c : Chain L (n + 1)), boundary L n c ∈ chainsIn L A n →
          ∃ d, boundary L (n + 1) d - c ∈ chainsIn L A (n + 1) :=
  ⟨fun h => ⟨isZero_relativeHomology_zero_iff.1 (h 0), fun n =>
    isZero_relativeHomology_succ_iff.1 (h (n + 1))⟩, fun h n =>
    n.casesOn (isZero_relativeHomology_zero_iff.2 h.1) fun n =>
      isZero_relativeHomology_succ_iff.2 (h.2 n)⟩

end Published2.LocalCoefficients
