import Canon.Lemmas.RootSystem.WeylDenominatorEval
import Canon.Published.QuantumGroup.WeylProduct

/-!
# The quantum Weyl product: two definitions

`QuantumGroup.CartanDatum.qWeylProduct` is defined for a unit of a field and
`Published.QuantumGroup.weylProduct` for a unit of a commutative ring. Over a field they are equal.
-/

namespace Published.Links.WeylProduct

/-- The quantum Weyl products `QuantumGroup.CartanDatum.qWeylProduct` and
`Published.QuantumGroup.weylProduct` of a Cartan datum are equal, for every unit of a field and
every weight. -/
theorem qWeylProduct_eq {I k : Type*} [Fintype I] [Field k]
    (C : _root_.QuantumGroup.CartanDatum I) (ζ : kˣ) (y : I → ℤ) :
    C.qWeylProduct ζ y = Published.QuantumGroup.weylProduct C ζ y :=
  rfl

end Published.Links.WeylProduct
