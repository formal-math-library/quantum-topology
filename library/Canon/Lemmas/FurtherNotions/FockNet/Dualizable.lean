/-
The Fock net is fully dualisable.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TypeOneNet
import Canon.Lemmas.FurtherNotions.FockNet.Finite

/-!
# The Fock net is fully dualisable

The algebras of the Fock net are factors of type I, so it is a fully dualisable conformal net. Its
algebras are not constant: those of proper subintervals are proper subalgebras.

## Main results

* `FurtherNotions.FockNet.isFullyDualizable`: full dualizability.
-/

namespace FurtherNotions.FockNet

/-- **The Fock net is fully dualisable.** -/
theorem isFullyDualizable : net.IsFullyDualizable :=
  ConformalNets.isFullyDualizable_of_isTypeI isConformal isTypeI

end FurtherNotions.FockNet
