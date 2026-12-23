import Canon.Lemmas.SixJ.EdgeAlgebra
import Canon.Published.SixJ.EuclideanTetrahedron
import Canon.Published.SixJ.SaddlePoint

/-!
# Polynomials in the edge lengths of a tetrahedron

Six labels on the edges of a tetrahedron have four face sums, three sums over the quadrilaterals, a
quadratic polynomial whose roots are the saddle points of Racah's sum, and a Cayley–Menger
determinant. Each of these is written in two ways. The two versions agree over every commutative
ring.

## Main results

* `Published.Links.EdgePolynomials.faceSum_eq`: the face sums.
* `Published.Links.EdgePolynomials.pairSum_eq_quadSum`: the sums over the quadrilaterals.
* `Published.Links.EdgePolynomials.quad_eq_eval`: the quadratic polynomial.
* `Published.Links.EdgePolynomials.gramDet_eq_cayleyMengerDet`: the determinant.
-/

namespace Published.Links.EdgePolynomials

open Polynomial

/-- The face sums `SixJ.faceSum` of six labels are the face sums `Published.SixJ.faceSum`. -/
theorem faceSum_eq {R : Type*} [Add R] (l : Fin 6 → R) :
    _root_.SixJ.faceSum l = Published.SixJ.faceSum l :=
  rfl

/-- The sums `SixJ.pairSum` of six labels over two pairs of opposite edges are the quadrilateral
sums `Published.SixJ.quadSum`, in the same order. -/
theorem pairSum_eq_quadSum {R : Type*} [AddCommSemigroup R] (l : Fin 6 → R) :
    _root_.SixJ.pairSum l = Published.SixJ.quadSum l := by
  refine funext fun b => ?_
  fin_cases b <;> exact congrArg (· + _) (add_right_comm ..)

variable {R : Type*} [CommRing R] (l : Fin 6 → R)

/-- The saddle point polynomial `Published.SixJ.saddlePolynomial` is the value of `SixJ.quad` for
the constant polynomials of the labels at the variable. -/
theorem quad_C_X : _root_.SixJ.quad (fun e => C (l e)) X = Published.SixJ.saddlePolynomial l := by
  simp only [_root_.SixJ.quad, _root_.SixJ.quadA, _root_.SixJ.quadB, _root_.SixJ.faceSum,
    _root_.SixJ.pairSum, Published.SixJ.saddlePolynomial, Published.SixJ.faceSum,
    Published.SixJ.quadSum, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val, map_add]
  ring

/-- **The quadratic of the saddle point.** The value of `SixJ.quad` at `z` is the value of the
polynomial `Published.SixJ.saddlePolynomial` at `z`. -/
theorem quad_eq_eval (z : R) :
    _root_.SixJ.quad l z = (Published.SixJ.saddlePolynomial l).eval z := by
  rw [← quad_C_X]
  simp [_root_.SixJ.quad, _root_.SixJ.quadA, _root_.SixJ.quadB, _root_.SixJ.faceSum,
    _root_.SixJ.pairSum, Fin.prod_univ_four]

/-- **The Cayley–Menger determinant.** The polynomial `SixJ.gramDet` in six edge lengths is the
determinant `Published.SixJ.cayleyMengerDet`. -/
theorem gramDet_eq_cayleyMengerDet :
    _root_.SixJ.gramDet l = Published.SixJ.cayleyMengerDet l := by
  have h : Published.SixJ.cayleyMengerMatrix !![0, l 2, l 1, l 3; l 2, 0, l 0, l 4;
      l 1, l 0, 0, l 5; l 3, l 4, l 5, 0] = !![0, 1, 1, 1, 1; 1, 0, l 2 ^ 2, l 1 ^ 2, l 3 ^ 2;
        1, l 2 ^ 2, 0, l 0 ^ 2, l 4 ^ 2; 1, l 1 ^ 2, l 0 ^ 2, 0, l 5 ^ 2;
        1, l 3 ^ 2, l 4 ^ 2, l 5 ^ 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact zero_pow two_ne_zero
  rw [Published.SixJ.cayleyMengerDet, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, _root_.SixJ.gramDet,
    _root_.SixJ.twiceDotUX, _root_.SixJ.twiceDotUY, _root_.SixJ.twiceDotXY]
  ring

end Published.Links.EdgePolynomials
