/-
The Lagrange polynomials of the addable contents under the shift of all contents by one.
-/
import Canon.Lemmas.Hecke.Seminormal.PathElement

/-!
# Lagrange polynomials and the shift of contents

Adding a column of `n` cells in front of a Young diagram `μ` with at most `n` rows moves every
cell one column to the right, so the contents of the cells that can be added in the first `n`
rows all increase by `1`. The quantum integers satisfy `[c + 1] = 1 + t [c]`, hence the Lagrange
polynomial of the shifted diagram at `c + 1`, composed with `1 + t X`, is the Lagrange polynomial
of `μ` at `c` (`HeckeAlgebraB.ContentRep.lagPoly_comp_shift`), with no condition on the
denominators.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Polynomial

variable {R : Type*} [CommRing R]

/-- `[d + 1] = 1 + t [d]`. -/
theorem qnum_add_one_eq (t : Rˣ) (d : ℤ) : qnum t (d + 1) = 1 + (t : R) * qnum t d := by
  rw [add_comm d 1, qnum_add, qnum_one, zp_one]

/-- The Lagrange polynomial of the content `c + 1` for a diagram whose addable contents are
those of `μ` increased by `1`, composed with `1 + t X`, is the Lagrange polynomial of the
content `c` for `μ`. -/
theorem lagPoly_comp_shift (t : Rˣ) (n : ℕ) {μ μ' : YoungDiagram}
    (h : addContents n μ' = (addContents n μ).image (· + 1)) (c : ℤ) :
    (lagPoly t n μ' (c + 1)).comp (1 + C (t : R) * X) = lagPoly t n μ c := by
  have hinj : Function.Injective (fun d : ℤ => d + 1) := add_left_injective 1
  have herase : (addContents n μ').erase (c + 1) =
      ((addContents n μ).erase c).image (· + 1) := by
    rw [h, Finset.image_erase hinj]
  rw [lagPoly, lagPoly, herase, Finset.prod_image (fun a _ b _ hab => hinj hab), prod_comp]
  refine Finset.prod_congr rfl fun c' _ => ?_
  have hinv : Ring.inverse (qnum t (c + 1) - qnum t (c' + 1)) * (t : R) =
      Ring.inverse (qnum t c - qnum t c') := by
    have e : qnum t (c + 1) - qnum t (c' + 1) = (t : R) * (qnum t c - qnum t c') := by
      rw [qnum_add_one_eq, qnum_add_one_eq]
      ring
    rw [e, Ring.mul_inverse_rev, Ring.inverse_unit, mul_assoc, Units.inv_mul, mul_one]
  have e2 : (1 + C (t : R) * X - C (qnum t (c' + 1)) : R[X]) =
      C (t : R) * (X - C (qnum t c')) := by
    rw [qnum_add_one_eq, C_add, C_mul, C_1]
    ring
  rw [mul_comp, C_comp, sub_comp, X_comp, C_comp, e2, ← mul_assoc, ← C_mul, hinv]

end ContentRep

end HeckeAlgebraB
