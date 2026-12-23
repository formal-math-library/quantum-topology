/-
The integral of an involutory Hopf algebra given by the regular character of its dual.
-/
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Average
import Canon.Published3.Hopf.Cotrace

/-!
# The character integral of a Hopf algebra

The element of a finite-dimensional Hopf algebra that is the character of the regular representation
of the dual algebra, over which linear maps are averaged in the theorem of Larson and Radford, is
the cotrace.

## Main result

* `Published3.Links.characterIntegral_eq_cotrace`: the two elements are equal.
-/

namespace Published3.Links

/-- The element on which a linear form `φ` takes the trace of the map `a ↦ ∑ φ(a₁) a₂` is the
cotrace. -/
theorem characterIntegral_eq_cotrace (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] : Canon.InvolutoryHopf.characterIntegral k A = cotrace k A :=
  rfl

end Published3.Links
