import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.Published3.Hopf.UniversalQuantumTrace

/-!
# The universal quantum trace

Both versions project a Hopf algebra to the coinvariants of its adjoint action.

## Main results

* `Published3.Links.UniversalQuantumTrace.ker_eq`: the submodules divided by are equal.
* `Published3.Links.UniversalQuantumTrace.eq`: the projections are equal.
-/

namespace Published3.Links.UniversalQuantumTrace

variable (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The submodules by which one divides are equal. -/
theorem ker_eq : Canon.adjointCoinvariantsKer k H = adjointRelations k H := rfl

/-- The projections to the coinvariants are equal. -/
theorem eq : Canon.universalQuantumTrace k H = universalQuantumTrace k H := rfl

end Published3.Links.UniversalQuantumTrace
