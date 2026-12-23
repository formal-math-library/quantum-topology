import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Published.DrinfeldDouble.MultiplicationMap

/-!
# The multiplication map of the Drinfeld double

The map `Hopf.DrinfeldDouble.mulInrInl` from `H ⊗ H*` to the Drinfeld double of `H` is the
multiplication map `Published.DrinfeldDouble.multiplicationMap`.

## Main results

* `mulInrInl_eq_multiplicationMap`: the two maps are equal.
-/

namespace Published.Links.DoubleMultiplication

/-- The linear map `Hopf.DrinfeldDouble.mulInrInl` is the multiplication map
`Published.DrinfeldDouble.multiplicationMap` of the Drinfeld double. -/
theorem mulInrInl_eq_multiplicationMap (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    Hopf.DrinfeldDouble.mulInrInl k H = Published.DrinfeldDouble.multiplicationMap k H :=
  TensorProduct.ext' fun _ _ => rfl

end Published.Links.DoubleMultiplication
