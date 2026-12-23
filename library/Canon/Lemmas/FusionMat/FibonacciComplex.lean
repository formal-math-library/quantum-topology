/-
Parameters of a Fibonacci category over the complex numbers.
-/
import Canon.Lemmas.FSymbol.Fibonacci
import Canon.Lemmas.FusionMat.Fibonacci

namespace FSymbol.Fibonacci

/-- The parameters of the Fibonacci category over the complex numbers with
`a = ζ - ζ⁴ - 1 = 2 cos (π / 5) - 1`, the inverse of the golden ratio, for `ζ = e^{πi/5}`, and
`b` the positive square root of `a`. -/
noncomputable def complexDatum : Datum ℂ where
  a := zeta - zeta ^ 4 - 1
  b := sqrtInvPhi
  b_mul_self := sqrtInvPhi_mul_self
  a_mul_self_add := invPhi_sq_add zeta zeta_cyclotomic

end FSymbol.Fibonacci
