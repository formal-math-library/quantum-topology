/-
The isomorphism of a Hopf algebra with its dual space given by an integral, and the dual integral.
-/
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Integral
import Canon.Published3.Hopf.DualIntegral

/-!
# Dual integrals

The isomorphism of a finite-dimensional Hopf algebra with its dual space given by a left integral,
and the element dual to the counit, agree with `Published3.integralEquiv` and
`Published3.dualIntegral`.

## Main results

* `Published3.Links.DualIntegral.pairingEquiv_eq`: the isomorphisms are equal.
* `Published3.Links.DualIntegral.integralElement_eq`: the dual integrals are equal.
-/

namespace Published3.Links.DualIntegral

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H] {χ : H →ₗ[k] k}

/-- The isomorphism `x ↦ χ (· x)` from the Hopf algebra to its dual space. -/
theorem pairingEquiv_eq (hχ : Canon.IsLeftIntegral χ) (hne : χ ≠ 0) :
    hχ.pairingEquiv hne = Published3.integralEquiv χ hχ hne :=
  LinearEquiv.ext fun _ => rfl

/-- The element `Λ` with `χ (y Λ) = ε y` for all `y`. -/
theorem integralElement_eq (hχ : Canon.IsLeftIntegral χ) (hne : χ ≠ 0) :
    hχ.integralElement hne = Published3.dualIntegral χ hχ hne := by
  rw [Canon.IsLeftIntegral.integralElement, pairingEquiv_eq]
  rfl

end Published3.Links.DualIntegral
