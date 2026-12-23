import Canon.Lemmas.Links2.Proofs.Flow.Flowout
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse

/-!
# Reversed flows on three-manifolds

The construction of Heegaard splittings reverses a flow with linear zeros.  As a continuous action
of the real numbers the reversed flow is the time reversal of the flow in Mathlib.
-/

open Canon

namespace Published2.Links.Flow

variable {M : ClosedOrientedManifold 3}

/-- Reversing a flow with linear zeros on a closed oriented three-manifold is the time reversal of
flows in Mathlib: the manifold with the opposite orientation has the same points. -/
theorem linearZeroFlow_reverse (H : LinearZeroFlow M) :
    toFlow H.reverse.isFlow = (toFlow H.isFlow).reverse :=
  rfl

/-- Reversing a flow with one source and one sink is the time reversal of flows in Mathlib. -/
theorem heegaardFlow_reverse (H : HeegaardFlow M) :
    toFlow H.reverse.isFlow = (toFlow H.isFlow).reverse :=
  rfl

end Published2.Links.Flow
