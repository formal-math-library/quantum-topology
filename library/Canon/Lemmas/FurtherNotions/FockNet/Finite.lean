/-
The Fock net is finite.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TypeOneIndex
import Canon.Lemmas.FurtherNotions.FockNet.Net

/-!
# The Fock net is finite

The algebras of the Fock net are factors of type I, so its μ-index is one.

## Main results

* `FurtherNotions.FockNet.isFinite`: finiteness.
-/

namespace FurtherNotions.FockNet

/-- **The Fock net is finite.** -/
theorem isFinite : net.IsFinite := ConformalNets.isFinite_of_isTypeI isConformal isTypeI

end FurtherNotions.FockNet
