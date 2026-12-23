import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Have

/-!
# From the plus complex of a surgery to the regions of a knot complex

The generators of one structure of a large surgery form a complex over `F₂[U]` all whose levels
`j - i` are equal to a number `s`.  A map over `F₂[U]` from it to a knot complex whose terms
`U ^ k · v` have `A v - k ≤ s` gives chain maps from its plus complex, on the pairs `[x, i]` with
`i ≥ 0`, to the quotient complex of every region `S` closed upwards that meets the diagonal
`(a, a + s)` in `a ≥ 0`, commuting with `U`.

## Main definitions

* `KnotFloer.SurgeryFormula.regionMap f A s S`: the map to the region.
-/

noncomputable section

namespace FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

open Finsupp

variable {G X : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def R : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The terms `U ^ k · v` of `f` have `A v - k ≤ s`. -/
def HasLevelLE (f : (X →₀ R) →ₗ[R] (G →₀ R)) (A : G → ℤ) (s : ℤ) : Prop :=
  ∀ x v, ∀ m ∈ (f (single x 1) v).support, A v - (m 0 : ℤ) ≤ s

end FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

end
