import Canon.Lemmas.Frobenius.OpenClosed.Identities
import Canon.Published3.Frobenius.Pairing

/-!
# The pairing in the open-closed state sum

The rules of the open-closed state sum use the pairing and the copairing of a Frobenius object of a
monoidal category. They are the official ones.

## Main results

In the namespace `Published3.Links.StateSumPairing`:

* `pairing_eq`: the pairings agree.
* `copairing_eq`: the copairings agree.
-/

open CategoryTheory

namespace Published3.Links.StateSumPairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [FrobeniusObj X]

/-- The pairing of the state sum is the Frobenius pairing, for every Frobenius object. -/
theorem pairing_eq : OpenClosedTFT.StateSum.pairing X = Frobenius.pairing X :=
  rfl

/-- The copairing of the state sum is the copairing of the Frobenius object. -/
theorem copairing_eq : OpenClosedTFT.StateSum.copairing X = Frobenius.copairing X :=
  rfl

end Published3.Links.StateSumPairing
