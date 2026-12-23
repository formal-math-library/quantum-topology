import Canon.Lemmas.QuantumGroup.SmallFrobenius.InverseParameter
import Canon.Published.QuantumGroup.InverseParameter

/-!
# The maps between the quantum groups at inverse parameters in two versions

The library has two versions of the algebra map from the quantum group at `q⁻¹` to the quantum
group at `q` that keeps the `E_i` and `F_i` and inverts the `K_μ`, and two versions of the map that
exchanges the `E_i` with the `F_i` and keeps the `K_μ`. This file proves that they are equal.

## Main results

* `Published.Links.InverseParameter.invParameterHom_eq`: the maps that keep the `E_i` and `F_i`.
* `Published.Links.InverseParameter.invParameterSwap_eq`: the maps that exchange them.
-/

namespace Published.Links.InverseParameter

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (k : Type*) [Field k] (q : kˣ)
  (R : LatticeDatum C Λ)

/-- **The two maps `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_{-μ}` agree.** The algebra maps
`QuantumGroup.Uq.invParameterHom` and `Published.QuantumGroup.invParameterMap` from the quantum
group at `q⁻¹` to the quantum group at `q` are equal. -/
theorem invParameterHom_eq :
    Uq.invParameterHom k q R = Published.QuantumGroup.invParameterMap k q R :=
  rfl

/-- **The two maps `E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_μ` agree.** The algebra maps
`QuantumGroup.Uq.invParameterSwap` and `Published.QuantumGroup.invParameterSwap` from the quantum
group at `q⁻¹` to the quantum group at `q` are equal. -/
theorem invParameterSwap_eq :
    Uq.invParameterSwap k q R = Published.QuantumGroup.invParameterSwap k q R :=
  rfl

end Published.Links.InverseParameter
