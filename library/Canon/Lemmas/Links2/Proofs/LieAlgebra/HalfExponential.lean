/-
The exponential of half a tensor in the square of an enveloping algebra.
-/
import Canon.Lie.LegPair
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided

/-!
# The exponential of half a tensor

The proofs on Drinfeld's associators and the official library both use the power series
`exp (ℏ t / 2)` in the tensor square of an enveloping algebra.  It is the same series.
-/

open scoped TensorProduct

namespace Published2.Links.HalfExponential

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- **The exponential of half a tensor.**  For every Lie algebra `g` over a commutative ring that
contains the rational numbers and every `t` in `g ⊗ g`, the series of the proofs is the official
one. -/
theorem halfExp_eq_expHalf [Algebra ℚ k] (t : g ⊗[k] g) :
    Canon.FiniteType.halfExp t = UniversalEnvelopingAlgebra.expHalf k g t := by
  ext m
  rw [UniversalEnvelopingAlgebra.expHalf, Canon.FiniteType.halfExp, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, one_div, inv_pow, mul_inv, div_eq_mul_inv]
  rfl

end Published2.Links.HalfExponential
