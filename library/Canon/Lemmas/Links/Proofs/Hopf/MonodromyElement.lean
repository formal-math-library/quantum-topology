import Canon.Other.Proofs.HopfAlgebra.Quasitriangular
import Canon.Published.QuantumGroup.MonodromyElement

/-!
# The monodromy element of a universal R-matrix

`Canon.monodromy` is defined for a two-tensor of a bialgebra and
`Published.QuantumGroup.monodromyElement` for one of a Hopf algebra. Both flip the tensor and
multiply it by the tensor itself.

## Main results

* `Published.Links.MonodromyElement.monodromy_eq`: the two elements are equal.
-/

open TensorProduct

namespace Published.Links.MonodromyElement

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `Canon.monodromy` agrees with `Published.QuantumGroup.monodromyElement`: for every `R` in the
tensor square of a Hopf algebra they are the same element `R₂₁ R`. -/
theorem monodromy_eq (R : A ⊗[k] A) : Canon.monodromy R = QuantumGroup.monodromyElement k R :=
  rfl

end Published.Links.MonodromyElement
