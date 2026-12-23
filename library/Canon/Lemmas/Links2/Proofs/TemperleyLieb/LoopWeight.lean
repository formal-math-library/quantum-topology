/-
The loop value of the natural module of quantum `sl₂` and the official loop weight.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NaturalPowers
import Canon.Skein.TemperleyLieb.Diagram

/-!
# The loop value of the natural module and the official loop weight

A closed loop of the Temperley–Lieb category on the tensor powers of the natural module of quantum
`sl₂` at `ζ` has the value `-(ζ + ζ⁻¹)`.  The official loop weight of the Temperley–Lieb algebra at
`q` is `q + q⁻¹`.  So the loop value at `ζ` is the official loop weight at `-ζ`, for every `ζ`.

## Main statements

* `Published2.Links.LoopWeight.naturalPowers_loop_eq`: the loop value as a loop weight.
* `Published2.Links.LoopWeight.loopWeight_eq_naturalPowers_loop`: the loop weight as a loop value.
-/

namespace Published2.Links.LoopWeight

variable {k : Type} [Field k]

/-- The loop value of the natural module of quantum `sl₂` at `ζ` is the official loop weight
`q + q⁻¹` at `q = -ζ`. -/
theorem naturalPowers_loop_eq (ζ : kˣ) :
    Canon.NaturalPowers.loop ζ = TemperleyLieb.loopWeight (-ζ) := by
  rw [Canon.NaturalPowers.loop_eq, TemperleyLieb.loopWeight, inv_neg, Units.val_neg, Units.val_neg,
    neg_add]

/-- The official loop weight at `q` is the loop value of the natural module of quantum `sl₂` at
`-q`. -/
theorem loopWeight_eq_naturalPowers_loop (q : kˣ) :
    TemperleyLieb.loopWeight q = Canon.NaturalPowers.loop (-q) := by
  rw [naturalPowers_loop_eq, neg_neg]

end Published2.Links.LoopWeight
