import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.Links3.LinearAlgebra.BareissDeterminant
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# The determinant of a list of rows

`Complexity.intDet` works on the list of the rows of a matrix of integers, each written as a
difference of two natural numbers, and returns a number of this form.

## Main result

* `Published3.Links.IntegerDeterminant.intDet_ofFn`: it computes the same as fraction-free
  elimination on the matrix.
-/

namespace Published3.Links.IntegerDeterminant

open Complexity

/-- **The determinant on lists of rows** is the determinant by fraction-free elimination. -/
theorem intDet_ofFn {n : ℕ} (A : Fin n → Fin n → NatDiff) :
    intDet (List.ofFn fun i => List.ofFn (A i)) =
      NatDiff.ofInt (bareissDet (Matrix.of fun i j => (A i j).val)) := by
  rw [bareissDet_eq_det]
  exact Complexity.intDet_ofFn A

end Published3.Links.IntegerDeterminant
