import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Published3.Hopf.DrinfeldMap

/-!
# The Drinfeld map

`Canon.drinfeldMap` and `Published3.drinfeldMap` contract the first leg of the monodromy `R₂₁ R` of
an element `R` with a linear form.

## Main results

* `Published3.Links.DrinfeldMap.drinfeldMap_eq`: they are equal.
-/

open scoped TensorProduct

namespace Published3.Links.DrinfeldMap

/-- **The two Drinfeld maps agree**, for every element `R` of the square of a Hopf algebra. -/
theorem drinfeldMap_eq {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (R : H ⊗[k] H) :
    Canon.drinfeldMap R = Published3.drinfeldMap k R :=
  rfl

end Published3.Links.DrinfeldMap
