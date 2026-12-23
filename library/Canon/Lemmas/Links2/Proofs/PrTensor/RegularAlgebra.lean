/-
The canonical regular structure of a braided tensor category gives the official regular algebra.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.PrTensor.RegularAlgebra

/-!
# The regular central algebra

`PrTensor.CentralAlg.Regular.canonical A` is a regular central algebra structure on a braided tensor
category `A`.  The central algebra with this structure is the official regular central algebra.

## Main results

* `Published2.Links.RegularAlgebra.toCentralAlg_canonical`
-/

namespace Published2.Links.RegularAlgebra

open PrTensor

/-- **The canonical regular structure gives the official regular central algebra** of every braided
tensor category. -/
theorem toCentralAlg_canonical {k : Type*} [Field k] (A : BrTensCat k) :
    (CentralAlg.Regular.canonical A).toCentralAlg = CentralAlg.regular A :=
  rfl

end Published2.Links.RegularAlgebra
