import Canon.Bridge.Proofs.KnotPolynomial.UnnormalizedJones
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Links2.Proofs.Diagram.UnitCircleBracket

/-!
# The unnormalized Jones polynomial of a diagram

The proofs compute the Kauffman bracket in the variable `q` and the unnormalized Jones polynomial
from a code `Canon.LinkDiagram`, as sums over the sets of crossings that get the second smoothing.
Officially they are `LinkPoly.qBracket` and `LinkPoly.unnormalizedJones`, sums over the states of a
labelled code. They are equal for every planar code.

## Main results

* `khovanovBracket_eq_qBracket`: the brackets, for unoriented codes.
* `unnormalizedJones_eq`: the polynomials, for oriented codes.
-/

namespace Published2.Links.KnotPolynomial

open _root_.Diagram PD LaurentPolynomial

/-- The bracket in the variable `q` that the proofs compute from a planar unoriented code is the
official one of the labelled code read from it. -/
theorem khovanovBracket_eq_qBracket (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    D.khovanovBracket = LinkPoly.qBracket (ofUnoriented D h) := by
  set q := (isUnit_T (R := ℤ) 1).unit with hq
  have hqv : (q : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hqi : ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hqv, ← T_add, add_neg_cancel, T_zero])
  refine (Fintype.sum_equiv (Diagram.stateEquiv D.numCrossings) _ _
    fun s => congrArg₂ (· * ·) ?_ ?_).symm
  · exact (neg_pow _ _).trans
      (congrArg (_ * ·) ((congrArg (· ^ _) hqv).trans ((T_pow _ _).trans (by rw [mul_one]; rfl))))
  · exact congrArg₂ (· ^ ·) (congrArg₂ (· + ·) hqv hqi) (numCircles_ofUnoriented D h s)

/-- **Unnormalized Jones polynomials agree.** The polynomial that the proofs compute from a planar
oriented code is the official one of the labelled code with directions read from it. -/
theorem unnormalizedJones_eq (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    D.unnormalizedJones = LinkPoly.unnormalizedJones (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) := by
  rw [← unnormalizedJones_toLinkDiagram, Published3.Links.toLinkDiagram_ofUnoriented]

end Published2.Links.KnotPolynomial
