import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# The normalising constant of the SO(3) Turaev–Viro invariants

## Main results

* `Published2.Links.TuraevViro.so3TuraevViroEta_eq`
-/

namespace Published2.Links.TuraevViro

/-- **The constants agree.** The constant `(q - q⁻¹) / √(-r)` by which the proofs normalise the
`SO(3)` Turaev–Viro invariants is the official one, for every level `r` and every `q`. -/
theorem so3TuraevViroEta_eq (r : ℕ) (q : ℂˣ) :
    Canon.so3TuraevViroEta r q = _root_.TuraevViro.so3Eta r q :=
  rfl

end Published2.Links.TuraevViro
