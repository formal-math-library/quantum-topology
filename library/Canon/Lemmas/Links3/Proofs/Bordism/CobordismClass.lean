import Canon.Lemmas.Bordism.BordismGroup
import Canon.Published3.Bordism.BordismInvariant

/-!
# The classes of cobordant manifolds

The relation and the classes with which the lemmas on the oriented bordism group are proved agree
with the official ones.

## Main results

* `Published3.Links.CobordismClass.cobordismSetoid_iff`: the relation of being cobordant.
* `Published3.Links.CobordismClass.toCobordismClass_bordismClass`: the class of a manifold.
* `Published3.Links.CobordismClass.lift_eq`: the homomorphism of a bordism invariant.
-/

namespace Published3.Links.CobordismClass

open BordismB

variable {d : ℕ}

/-- **The relation of being cobordant.** -/
theorem cobordismSetoid_iff (M N : ClosedOrientedManifold d) :
    cobordismSetoid d M N ↔ AreCobordant M N :=
  Iff.rfl

/-- **The class of a manifold.** The isomorphism from the bordism group onto the group of classes
takes the official class of a manifold to its class. -/
theorem toCobordismClass_bordismClass (M : ClosedOrientedManifold d) :
    BordismGroup.toCobordismClass d (bordismClass M) = BordismB.CobordismClass.mk M :=
  BordismGroup.toCobordismClass_mk M

/-- **The homomorphism of a bordism invariant.** -/
theorem lift_eq {A : Type*} [AddCommGroup A] (f : ClosedOrientedManifold d → A)
    (hf : ∀ M N, AreCobordant M N → f M = f N) (hsum : ∀ M N, f (M.sum N) = f M + f N) :
    BordismGroup.lift f hf hsum = bordismInvariantHom f hf hsum :=
  rfl

end Published3.Links.CobordismClass
