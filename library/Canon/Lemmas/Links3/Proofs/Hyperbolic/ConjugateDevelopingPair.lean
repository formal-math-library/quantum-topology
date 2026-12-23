import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies
import Canon.Published3.Hyperbolic.ConjugateDevelopingPair

/-!
# Changing a developing map by an isometry

The developing pair that the proofs obtain from a developing pair by an isometry of hyperbolic space
is the official one.

## Main results

* `Published3.Links.ConjugateDevelopingPair.postcomp_eq`
-/

open Hyperbolic

namespace Published3.Links.ConjugateDevelopingPair

/-- **The developing pair `P` followed by the isometry `g`** is the official conjugate developing
pair. -/
theorem postcomp_eq {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : P.postcomp g = conjugateDevelopingPair g P :=
  rfl

end Published3.Links.ConjugateDevelopingPair
