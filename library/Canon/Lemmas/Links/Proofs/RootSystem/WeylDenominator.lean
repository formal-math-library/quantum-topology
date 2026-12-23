import Canon.Lemmas.RootSystem.WeylDenominator
import Canon.Published.RootSystem.WeylDenominator

/-!
# The Weyl denominator of a Cartan datum

The definitions `QuantumGroup.CartanDatum.weylDenominator` and
`Published.RootSystem.weylDenominator` both take the product of the factors `1 - e^(-β)` over the
positive roots `β` and multiply it by `e^ρ`, in the group ring of the weight lattice.

## Main results

* `Published.Links.RootSystem.weylDenominator_eq`: the two elements are equal.
-/

namespace Published.Links.RootSystem

variable {I : Type*} [Fintype I]

/-- The Weyl denominator `QuantumGroup.CartanDatum.weylDenominator` is the Weyl denominator
`Published.RootSystem.weylDenominator`, for every Cartan datum, of finite type or not. -/
theorem weylDenominator_eq (C : QuantumGroup.CartanDatum I) :
    C.weylDenominator = Published.RootSystem.weylDenominator C :=
  rfl

end Published.Links.RootSystem
