import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.StableAlgebra
import Canon.Published2.LambdaLattice.Stable

/-!
# Stable depths of a λ-lattice

The λ-lattices of the proofs carry a trace; without it they are official λ-lattices of commuting
squares. Stability at a depth is the same condition.

## Main statement

* `Published2.Links.SmallIndexSubfactors.isStableAt_iff`
-/

namespace Published2.Links.SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **A λ-lattice is stable at a depth** in the sense of the proofs exactly when it is so
officially. -/
theorem isStableAt_iff {L : _root_.LambdaLattice 𝔄} {k : ℕ} :
    _root_.SmallIndexSubfactors.IsStableAt L k ↔
      LambdaLattice.IsStableAt L.toCommutingSquareLattice k := by
  have h : ∀ i, StarAlgebra.adjoin ℂ ((L.alg i (i + k) : Set 𝔄) ∪ {L.e (i + k)}) =
      L.alg i (i + k) ⊔ StarAlgebra.adjoin ℂ {L.e (i + k)} := fun i =>
    StarAlgebra.gc.l_sup.trans (by rw [StarAlgebra.adjoin_eq])
  exact ⟨fun hs i => (hs i i.isLt).trans_eq (h i), fun hs i hi => (hs ⟨i, hi⟩).trans_eq (h i).symm⟩

end Published2.Links.SmallIndexSubfactors
