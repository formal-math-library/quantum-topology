/-
The equivariant Euler class of the dual Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEuler

/-!
# The dual Hodge polynomial as an Euler class

A torus acts with the weight `w` on the fibres of the dual Hodge bundle.  Its equivariant Euler
class is `Λ^∨_g(w) = ∑ (-1) ^ i λ_i w ^ (g - i)`.

## Main results

* `GromovWitten.aeval_dualHodgePolynomial_eq_eulerAt`: the value of the polynomial is this class.
-/

open MvPolynomial

namespace GromovWitten

/-- **The dual Hodge polynomial** has at the Chern classes of the Hodge bundle the equivariant Euler
class of the dual bundle, on whose fibres a torus acts with the weight `w`, as its value. -/
theorem aeval_dualHodgePolynomial_eq_eulerAt {g n : ℕ} (hg : 2 < 2 * g + n) (w : ℂ) :
    aeval (hodgeClass g n) (dualHodgePolynomial g w) = (hodgeBundle g n).dual.eulerAt hg w :=
  ((eulerAt_dual_hodgeBundle hg w).trans (FurtherNotions.FixedLocus.dualHodgeClass_eq g n w)).symm

end GromovWitten
