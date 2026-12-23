/-
The quantum dilogarithm of Fock and Goncharov on the real line: the version of the proofs and the
official one.
-/
import Canon.Lemmas.QuantumTeichmuller.Dilog.Identities

/-!
# The quantum dilogarithm of Fock and Goncharov

The proofs write the quantum dilogarithm of Fock and Goncharov with the parameter `b > 0` of
Faddeev's function, the official definition with `ħ = b ^ 2`.  On the real line the two functions
agree, for every positive parameter.

## Main results

* `Published2.Links.QuantumDilogarithm.fgPhi_eq`
* `Published2.Links.QuantumDilogarithm.fockGoncharovPhiLine_eq`
-/

namespace Published2.Links.QuantumDilogarithm

/-- The function `Φ^ħ` of the proofs, for the parameter `b > 0`, is the official function of Fock
and Goncharov on the real line for `ħ = b ^ 2`. -/
theorem fgPhi_eq {b : ℝ} (hb : 0 < b) :
    StateIntegral.fgPhi hb = Complex.fockGoncharovPhiLine (b ^ 2) :=
  QuantumTeichmuller.fgPhi_eq hb

/-- Every official function `Φ^ħ` on the real line with `ħ > 0` is the function of the proofs, for
the parameter `b = √ħ`. -/
theorem fockGoncharovPhiLine_eq {ħ : ℝ} (h : 0 < ħ) :
    Complex.fockGoncharovPhiLine ħ = StateIntegral.fgPhi (Real.sqrt_pos.2 h) := by
  rw [fgPhi_eq, Real.sq_sqrt h.le]

end Published2.Links.QuantumDilogarithm
