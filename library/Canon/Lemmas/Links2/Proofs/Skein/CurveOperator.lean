import Canon.Lemmas.FurtherNotions.LensSkein.Relations
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.ShellDegree
import Canon.Skein.CollarAction

/-!
# Curves of the boundary torus next to polynomials in the core of a solid torus

The skein module of the solid torus consists of the polynomials in its core.  The proofs about
surgery on torus knots put a curve of the boundary torus next to such a polynomial by an operator
that is given by a recursion.  It is the official action of the curves of the boundary.

## Main results

* `filling_shell`: the rules from which the proofs derive their recursion hold in the solid torus.
* `curveOperator_eq_collarAction`: the operator of the proofs is the official action.
-/

open Polynomial Canon.ProductToSum MulOpposite _root_.Skein _root_.Skein.Lens

noncomputable section

namespace Published2.Links.CurveOperator

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A skein of the boundary torus acts on a skein pushed off the boundary by the product. -/
theorem collarAction_solidTorusPush (x y : SkeinAlgebra Surface.torusOrientation R A) :
    collarAction isCollarOfEnd_shell R A x (solidTorusPush R A y) = solidTorusPush R A (x * y) :=
  (map_shell_mul R A x y).symm

/-- The rules from which the proofs derive their recursion hold for the curves of the boundary of
the solid torus, for products in the opposite order and the inverse of the parameter `A`: the
proofs count the sides of the torus from the other side. -/
theorem filling_shell : Filling A⁻¹ (fun v => op (torusThreaded R A v))
    (solidTorusPush R A ∘ₗ (opLinearEquiv R).symm.toLinearMap)
    (collarAction isCollarOfEnd_shell R A (torusThreaded R A (1, 0))) where
  threaded n x hx := by
    show op (torusThreaded R A (n • x)) = aeval (op (torusThreaded R A (x.1, x.2))) _
    rw [torusThreaded_zsmul R A hx, torusThreaded_of_isCoprime R A hx, aeval_op_apply]
  holds v w := by
    have h := (torusThreaded_isThreadedFamily R A).2.2 w v
    have hn := (torusThreaded_isThreadedFamily R A).2.1 (w - v)
    rw [neg_sub] at hn
    unfold Holds
    have hd : _root_.Skein.TorusProductToSum.det w v = -det v w := by
      simp only [_root_.Skein.TorusProductToSum.det, det]
      ring
    rw [← op_mul, h, op_add, op_smul, op_smul, add_comm w v, ← hn, hd, neg_neg, inv_zpow, inv_zpow,
      ← zpow_neg, ← zpow_neg, neg_neg]
    rfl
  disc y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_opLinearEquiv_symm, unop_mul, unop_op]
    rw [← collarAction_solidTorusPush, FurtherNotions.solidTorusPush_meridian, map_neg, map_smul,
      ← FurtherNotions.solidTorusPush_one, collarAction_solidTorusPush, mul_one, ← neg_smul]
    congr 1
    rw [inv_zpow' A (-2), neg_neg, neg_add_rev, sub_eq_add_neg]
    norm_cast
  framed y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_opLinearEquiv_symm, unop_mul, unop_op]
    rw [← collarAction_solidTorusPush, FurtherNotions.solidTorusPush_twist, map_neg, map_smul,
      collarAction_solidTorusPush, neg_smul]
    norm_cast
  outer y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_opLinearEquiv_symm, unop_mul, unop_op]
    exact (collarAction_solidTorusPush R A _ _).symm

/-- For a curve of slope `v` on the boundary of the solid torus, the operator of the proofs on
polynomials in the core is the official operator `Skein.collarAction` of this curve, for every ring
and every parameter.  The proofs have the opposite orientation, so the parameter is inverted. -/
theorem curveOperator_eq_collarAction (v : ℤ × ℤ) (g : R[X]) :
    curveOperator A⁻¹ v g = annulusPolynomialEquiv R A
      (collarAction isCollarOfEnd_shell R A (torusThreaded R A v)
        ((annulusPolynomialEquiv R A).symm g)) := by
  have h (p : R[X]) : solidTorusPush R A (aeval (torusThreaded R A (1, 0)) p) =
      (annulusPolynomialEquiv R A).symm p := solidTorusPush_aeval R A p
  have h1 := (filling_shell R A).apply_aeval_mul v g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_opLinearEquiv_symm, unop_mul, unop_op,
    aeval_op_apply, h] at h1
  rw [← h g, collarAction_solidTorusPush, h1, AlgEquiv.apply_symm_apply]

end Published2.Links.CurveOperator
