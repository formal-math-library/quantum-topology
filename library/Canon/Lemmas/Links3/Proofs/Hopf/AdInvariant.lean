import Canon.Hopf.Adjoint
import Canon.Other.Proofs.HopfAlgebra.AdInvariant

/-!
# Functionals invariant under the adjoint action

The adjoint action of a Hopf algebra on itself is given by one formula in both versions, so the
invariant functionals are the same.

## Main results

* `Published3.Links.AdInvariant.adjointValue_eq`: the two adjoint actions are equal.
* `Published3.Links.AdInvariant.isAdInvariant_iff`: the invariant functionals are the same.
-/

namespace Published3.Links.AdInvariant

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The two adjoint actions are equal. -/
theorem adjointValue_eq (h x : H) : Canon.adjointValue (k := k) h x = Hopf.adjoint k h x := rfl

/-- A functional is invariant in one version exactly when it is in the other. -/
theorem isAdInvariant_iff (χ : H →ₗ[k] k) : Canon.IsAdInvariant χ ↔ Hopf.IsAdInvariant k χ :=
  Iff.rfl

end Published3.Links.AdInvariant
