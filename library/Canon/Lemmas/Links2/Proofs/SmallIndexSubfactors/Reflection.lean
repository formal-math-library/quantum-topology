/-
The reflection of a standard λ-lattice.
-/
import Canon.Lemmas.SmallIndexSubfactors.Duality.Reflection
import Canon.Published2.LambdaLattice.Reflection

/-!
# The reflection of a standard λ-lattice

The reflection about the level `k` of a standard λ-lattice is an anti-isomorphism of the
star-algebra `A 0 k` onto `A k (2 k)`.  The proofs have it as a linear map of the ambient algebra.

## Main results

* `Published2.Links.SmallIndexSubfactors.reflect_eq_reflection`: its values are the official ones.
-/

namespace Published2.Links.SmallIndexSubfactors

/-- The reflection about the level `k` of a standard λ-lattice `L` is the official one: it sends an
element `x` of `A 0 k` to its image under the anti-isomorphism onto `A k (2 k)`. -/
theorem reflect_eq_reflection {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (hL : L.IsStandard) (k : ℕ) (x : L.alg 0 k) :
    SmallIndexSubfactors.reflect L k x = (LambdaLattice.reflection L hL k x).unop := by
  rw [SmallIndexSubfactors.reflect_apply, ← pow_mul]
  exact congrArg (fun f => (L.modulus : ℂ) ^ (2 * k) • L.cond k (2 * k) (x * f))
    (LambdaLattice.multiStepJonesProjection_zero_left ..).symm

end Published2.Links.SmallIndexSubfactors
