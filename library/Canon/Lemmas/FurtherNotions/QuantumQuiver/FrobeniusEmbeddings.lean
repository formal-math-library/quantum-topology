/-
The quantum Frobenius homomorphism of the general linear group.
-/
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.QuantumGroup.GlDatum

/-!
# Quantum Frobenius for `GL_N`

* `FurtherNotions.QuantumQuiver.isLusztigFrobenius_gl`: its laws at roots of unity of odd order.
-/

open QuantumGroup ReductiveDatum

namespace FurtherNotions.QuantumQuiver

/-- At a primitive root of unity of odd order `ℓ > 1` the quantum Frobenius homomorphism of `GL_N`
has its laws. -/
theorem isLusztigFrobenius_gl {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) :
    (gl N).IsLusztigFrobenius q ((gl N).lusztigFrobenius q) := by
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  exact isLusztigFrobenius_of_isFrobeniusOrder ⟨hℓ1, hℓ, fun _ => Nat.coprime_one_right _⟩

end FurtherNotions.QuantumQuiver
