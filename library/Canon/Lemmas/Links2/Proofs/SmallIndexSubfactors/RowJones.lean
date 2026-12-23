import Canon.Lemmas.Links2.LambdaLattice.MultiStep
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.RowJones

/-!
# Multi-step Jones projections of the rows of a λ-lattice

The proofs define the `k`-step Jones projection of a row by recursion in `k`.  It is the word of
`Published2.multiStepJonesProjection`.

## Main result

* `Published2.Links.SmallIndexSubfactors.rowJones_eq`: the two agree.
-/

open SmallIndexSubfactors

namespace Published2.Links.SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **Multi-step Jones projections of a row.**  The `k`-step Jones projection of the row `m` is the
official one of the inclusion of the level `m` in the level `m + k`. -/
theorem rowJones_eq (L : LambdaLattice 𝔄) (m k : ℕ) :
    rowJones L m k = multiStepJonesProjection (L.modulus : ℂ) L.e m k := by
  induction k with
  | zero => simp [rowJones, multiStepJonesProjection]
  | succ k ih => rw [rowJones_succ, ih, LambdaLattice.multiStepJonesProjection_succ]

end Published2.Links.SmallIndexSubfactors
