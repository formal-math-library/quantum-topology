/-
The Cartan datum of rank one of the proofs.
-/
import Canon.QuantumGroup.CartanSlTwo
import Canon.Lemmas.QuantumGroup.GabberKac.Defs
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalRMatrixSl2

/-!
# The Cartan datum of rank one

The proofs on the universal R-matrix of `𝔰𝔩₂` use a Cartan datum on the one-element type `Unit`;
the official datum `QuantumGroup.CartanDatum.slTwo` lives on `Fin 1`.

## Main statements

* `Published2.Links.RankOne.datum_eq_slTwo`: the two are equal after the only renaming of the
  index.
-/

namespace Published2.Links.RankOne

open QuantumGroup (CartanDatum)

/-- The datum of rank one of the proofs is the official datum of `𝔰𝔩₂` with its index renamed. -/
theorem datum_eq_slTwo :
    Canon.FormalQuantumGroup.RankOne.datum =
      (CartanDatum.slTwo.comap (Equiv.ofUnique Unit (Fin 1)) (Equiv.injective _)).toOther :=
  rfl

end Published2.Links.RankOne
