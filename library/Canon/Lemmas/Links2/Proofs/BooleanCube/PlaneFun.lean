/-
The indicator of a sector in a plane is the multilinear extension of a Boolean function.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlaneShare
import Canon.Published2.BooleanCube.MultilinearExtension
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Functions of two Boolean variables and their extensions

The lattice proofs extend a truth value `m i j` for each pair of `i` and `j` to a polynomial of two
variables.  This is the multilinear extension of the function on the vertices of the square that is
`1` where `m` is true and `0` elsewhere.

## Main results

* `Published2.Links.BooleanCube.planeFun_eq`
-/

namespace Published2.Links.BooleanCube

open FloerLinks.Lattice (planeFun)

/-- **The indicator of a sector in a plane** at the shares `X` and `Z` is the multilinear extension
at `(X, Z)` of the indicator of the sector on the four quadrants, for all sets `m` of quadrants and
all real numbers `X` and `Z`. -/
theorem planeFun_eq (m : Bool → Bool → Bool) (X Z : ℝ) :
    planeFun m X Z =
      Published2.BooleanCube.multilinearExtension
        (fun b : Fin 2 → Bool => if m (b 0) (b 1) then 1 else 0) ![X, Z] := by
  rw [planeFun, Published2.BooleanCube.multilinearExtension, ← Fintype.sum_prod_type',
    ← (finTwoArrowEquiv Bool).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, ite_mul, one_mul, zero_mul]
  rfl

end Published2.Links.BooleanCube
