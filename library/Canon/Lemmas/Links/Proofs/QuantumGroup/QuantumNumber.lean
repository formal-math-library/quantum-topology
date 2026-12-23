import Canon.Bridge.Proofs.QuantumGroup.QNumber

/-!
# Quantum integers and Gaussian binomial coefficients

The balanced quantum integers `QuantumGroup.qInt` and Gaussian binomial coefficients
`QuantumGroup.qBinomial` at a unit `v` of a commutative ring are equal to `Canon.qInt` and
`Canon.qBinom`. The two Pascal rules that define the binomial coefficients differ by the change of
`v` into `v⁻¹`, under which the balanced coefficients are invariant.

## Main results

* `Published.Links.QuantumNumber.qInt_eq`: the quantum integers agree.
* `Published.Links.QuantumNumber.qBinom_eq`: the Gaussian binomial coefficients agree.
-/

namespace Published.Links.QuantumNumber

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- **The quantum integers `Canon.qInt` and `QuantumGroup.qInt` agree**, at every unit `v` of a
commutative ring and for every integer `n`. -/
theorem qInt_eq (n : ℤ) : Canon.qInt v n = QuantumGroup.qInt v n :=
  QuantumGroup.otherQInt_eq v n

/-- **The Gaussian binomial coefficients `Canon.qBinom` and `QuantumGroup.qBinomial` agree**, at
every unit `v` of a commutative ring and for all natural numbers `n` and `k`. -/
theorem qBinom_eq (n k : ℕ) : Canon.qBinom v n k = QuantumGroup.qBinomial v n k :=
  QuantumGroup.otherQBinom_eq v n k

end Published.Links.QuantumNumber
