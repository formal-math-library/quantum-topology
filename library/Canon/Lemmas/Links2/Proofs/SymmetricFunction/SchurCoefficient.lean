import Canon.Lemmas.LMOV.Expansion
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Canon.Published2.SchurExpansion

/-!
# The coefficients of Schur functions in power sums

`LMOV.schurCoeff` reads the coefficient of a product of power sums in a Schur function off from the
expansion of this function. The official coefficient `Published2.SchurExpansion.powerSumCoeff` is a
value of a character of a symmetric group, divided by the order of a centraliser.
-/

namespace Published2.Links.SymmetricFunction

/-- **Schur functions in power sums**: the coefficient in the expansion of the Schur function of a
Young diagram is the official one. -/
theorem schurCoeff_eq_powerSumCoeff (A : YoungDiagram) (μ : ℕ →₀ ℕ) :
    LMOV.schurCoeff A μ = SchurExpansion.powerSumCoeff A μ :=
  (mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.2 (SymmetricFunction.cycleTypeCentralizer_pos μ).ne')).symm

end Published2.Links.SymmetricFunction
