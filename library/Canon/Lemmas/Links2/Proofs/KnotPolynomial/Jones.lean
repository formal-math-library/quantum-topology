import Canon.Bridge.Proofs.KnotPolynomial.UnnormalizedJones
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.LinkPoly.Jones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues

/-!
# The Jones polynomial of a diagram

The proofs take the Jones polynomial of an oriented code `Canon.LinkDiagram`, as a sum over the
sets of crossings that get the second smoothing. Officially it is `LinkPoly.jones`, a sum over the
states of an oriented labelled code. Both are Laurent polynomials in `t ^ (1 / 2)`, and they are
equal.

## Main results

* `jonesPolynomial_toLinkDiagram`: the code read from an oriented labelled code has the official
  Jones polynomial of the latter.
* `jonesPolynomial_eq_jones`: the Jones polynomial of a planar code is the official one of the
  labelled code read from it.
-/

namespace Published2.Links.KnotPolynomial

open _root_.Diagram PD LaurentPolynomial

/-- The Jones polynomial that the proofs compute from the code of an oriented labelled code is the
official Jones polynomial of the labelled code. -/
theorem jonesPolynomial_toLinkDiagram (P : PD) (o : P.Orientation) :
    (P.toLinkDiagram o).jonesPolynomial = LinkPoly.jones P o := by
  classical
  set q := (isUnit_T (R := ℤ) 1).unit with hq
  have hqv : (q : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hqi : ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hqv, ← T_add, add_neg_cancel, T_zero])
  let e : Finset P.Crossing ≃ P.State :=
    { toFun := fun B c => decide (c ∈ B)
      invFun := fun s => Finset.univ.filter fun c => s c = true
      left_inv := fun B => Finset.ext fun c => by simp
      right_inv := fun s => funext fun c => by simp }
  have hsign : (C ((-1) ^ (P.toLinkDiagram o).numCrossings) : ℤ[T;T⁻¹]) =
      (-1) ^ P.numCrossings := by simp
  unfold Canon.LinkDiagram.jonesPolynomial LinkPoly.jones LinkPoly.jonesAt
  rw [filter_sign_eq_one, filter_sign_eq_neg_one, ← hq, hqv, hqi, T_pow, T_pow,
    Canon.LinkDiagram.negOnePow_writhe, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun B => ?_
  have hB : (Finset.univ.filter fun c => e B c = true) = B := e.left_inv B
  have hc : (P.toLinkDiagram o).stateCircles B = P.numCircles (e B) :=
    P.stateCircles_toLinkDiagram o B
  have hT : (T ((P.toLinkDiagram o).numPositive - 2 * (P.toLinkDiagram o).numNegative +
        (B.card : ℤ)) : ℤ[T;T⁻¹]) =
      T (((Finset.univ.filter fun c => P.isPositiveAt o c = true).card : ℤ) * 1) *
        T (((2 * (Finset.univ.filter fun c => P.isPositiveAt o c = false).card : ℕ) : ℤ) * -1) *
          T ((B.card : ℤ) * 1) := by
    rw [← T_add, ← T_add]
    congr 1
    change ((Finset.univ.filter fun c => P.isPositiveAt o c = true).card : ℤ) -
      2 * ((Finset.univ.filter fun c => P.isPositiveAt o c = false).card : ℤ) + B.card = _
    push_cast
    ring
  rw [hB, T_pow, hsign, hc]
  exact (congrArg (fun t => (-1) ^ P.numCrossings *
    (t * (-T 1 - T (-1)) ^ (P.numCircles (e B) - 1))) hT).trans (by ring)

/-- **Jones polynomials agree.** The Jones polynomial that the proofs compute from a planar
oriented code is the official Jones polynomial of the labelled code with directions read from it. -/
theorem jonesPolynomial_eq_jones (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    D.jonesPolynomial =
      LinkPoly.jones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) := by
  rw [← jonesPolynomial_toLinkDiagram, Published3.Links.toLinkDiagram_ofUnoriented]

end Published2.Links.KnotPolynomial
