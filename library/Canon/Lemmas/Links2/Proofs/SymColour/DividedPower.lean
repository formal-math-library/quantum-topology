/-
Divided powers of the lowering operators on pairs of monomials.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.BraidExpansion
import Canon.Lemmas.Links2.Proofs.QuantumSymmetricPower.Monomial
import Canon.QuantumGroup.DividedPower

/-!
# Divided powers of the lowering operators

The proofs on invariants coloured by symmetric powers define the divided powers of the generator
`F_i` on pairs of monomials by the recursion `[t + 1] F^(t + 1) = F F^(t)`.  These are the official
quantum divided powers `F^t / [t]!` of the lowering operator, which
`Published2.Links.SymColour.lowerPair_pairMap` identifies with the action of `F_i` on tensor
products of symmetric powers.

## Main result

* `Published2.Links.SymColour.divLower_eq_dividedPowerB`: the two notions agree.
-/

open Homfly.SymColour

namespace Published2.Links.SymColour

variable {K : Type*} [Field K]

/-- **Divided powers agree.**  For every parameter `v` with `v² ≠ 1` the divided powers of `F_i` in
the proofs are the official quantum divided powers of the operator of `F_i` on pairs of
monomials. -/
theorem divLower_eq_dividedPowerB {v : Kˣ} (hv : v ^ 2 ≠ 1) (i t : ℕ) :
    divLower v i t = QuantumGroup.dividedPowerB (U := Module.End K _) v (lowerPair v i) t := by
  induction t with
  | zero => simp [divLower, QuantumGroup.dividedPowerB, Module.End.one_eq_id]
  | succ t ih =>
    rw [divLower, ih, QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB,
      QuantumGroup.qFactorial_succ, Ring.inverse_eq_inv', mul_inv, SymmetricPower.qInt_eq hv,
      pow_succ', ← Module.End.mul_eq_comp, mul_smul_comm, smul_smul, mul_comm]

end Published2.Links.SymColour
