import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Colour
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Parameter
import Canon.QuantumRep.Colour
import Canon.Skein.FormalParameter

/-!
# Colours and parameters of the skein-theoretic quantum theories

The proofs have their own versions of the colours of the SU(2) and the SO(3) theory at a level, of
the scalar by which a small loop around a coloured puncture acts, and of the formal Kauffman
parameter. They are the official ones, at all levels and all invertible parameters.

## Main statements

* `Published2.Links.QuantumRep.soThreeColours_eq_evenColours`
* `Published2.Links.QuantumRep.meridianEigenvalue_eq_peripheralValue`
* `Published2.Links.QuantumRep.formalParameter_eq`
-/

namespace Published2.Links.QuantumRep

/-- The colours `0, …, r - 2` of the SU(2) theory in the proofs are the official colours at level
`r`, for every `r`. -/
theorem suTwoColours_eq_colours (r : ℕ) :
    Canon.QuantumRep.suTwoColours r = _root_.QuantumRep.colours r :=
  rfl

/-- The colours of the SO(3) theory in the proofs are the official even colours at level `r`, for
every `r`. -/
theorem soThreeColours_eq_evenColours (r : ℕ) :
    Canon.QuantumRep.soThreeColours r = _root_.QuantumRep.evenColours r :=
  rfl

/-- The scalar by which a small loop around a puncture of colour `c` acts in the proofs is the
official `λ_c`, for every colour and every invertible parameter in a field. -/
theorem meridianEigenvalue_eq_peripheralValue {K : Type*} [Field K] (A : Kˣ) (c : ℕ) :
    Canon.QuantumRep.meridianEigenvalue A c = _root_.QuantumRep.peripheralValue (A : K) c := by
  rw [Canon.QuantumRep.meridianEigenvalue, _root_.QuantumRep.peripheralValue, neg_add, inv_pow,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, mul_add_one, sub_eq_add_neg]

/-- The formal parameter `-exp(iħ/4)` of the proofs is the official formal Kauffman parameter, as a
unit of the ring of complex power series in `ħ`. -/
theorem formalParameter_eq : Canon.QuantumRep.formalParameter = Skein.formalParameter :=
  Units.ext rfl

end Published2.Links.QuantumRep
