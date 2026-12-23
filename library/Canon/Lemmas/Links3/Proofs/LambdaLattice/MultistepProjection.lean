import Canon.Lemmas.Links2.LambdaLattice.MultiStep

/-!
# The Jones projection of several steps

Some proofs define the Jones projection of `k` steps at once in a λ-lattice by a recursion on `k`.
It is the official multiple of a word in the Jones projections.
-/

open Published2

namespace Published3.Links.MultistepProjection

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- **The Jones projection of several steps.** The recursion of the proofs gives the official word
for the inclusion `A 0 0 ⊆ A 0 k`. -/
theorem multiJones_agreement (k : ℕ) :
    L.multiJones k = multiStepJonesProjection (L.modulus : ℂ) L.e 0 k :=
  (LambdaLattice.multiStepJonesProjection_zero_left L k).symm

end Published3.Links.MultistepProjection
