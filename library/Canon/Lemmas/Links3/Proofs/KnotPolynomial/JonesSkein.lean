/-
The skein function of a diagram for the Jones parameters.
-/
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.Bracket
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredJonesSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SublinkValue

/-!
# The skein function of a diagram for the Jones parameters

The proof of the first-order formula for the quantum invariants of homology spheres uses the
function `Canon.LinkDiagram.jonesSkein` of the over and under crossings of a diagram, which is found
from the skein relation of the Jones polynomial. Its value at the diagram itself is the official
Kauffman bracket at `A = exp h`, with the factor that makes it invariant and the sign `(-1) ^ k` for
a diagram with `k` components. As the function depends on the diagram only through the numbers of
crossings and of circles without crossings, this also gives its values at the diagrams in which
crossings are changed.

## Main results

* `Published3.Links.JonesSkein.jonesSkein_eq`: the value in terms of the Kauffman bracket.
* `Published3.Links.JonesSkein.jonesSkein_eq_normalisedKauffmanBracket`: the same with the official
  normalised bracket.
* `Published3.Links.JonesSkein.jonesSkein_switchCrossing`: the function of a diagram in which a
  crossing is changed is the same function.
-/

open Diagram.PD LaurentPolynomial

namespace Published3.Links.JonesSkein

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

open Canon Canon.KnotPolynomial Canon.SkeinState in
include h in
/-- The value of the skein function at the diagram is its signed bracket with the writhe factor. -/
private theorem jonesSkein_eq_expSubst :
    D.jonesSkein D.visitPerm Finset.univ D.upperVisit = expSubst 1 D.jonesBracket := by
  refine (LinkDiagram.map_jonesBracket_eq_skeinValue (expSubst 1) (v := expUnit (-4))
    (z := smoothingSeries) ?_ ?_ ?_ (g := fun c => 1 * circleSeries ^ c)
    (fun c _ => smoothingSeries_rule 1 c) (fun c => ?_) h).symm
  · rw [expSubst_T]
    norm_num
  · rw [show (expUnit (-4))⁻¹ = expUnit 4 from
      inv_eq_of_mul_eq_one_right (by rw [expUnit_mul]; norm_num [expUnit_zero]), expSubst_T]
    norm_num
  · rw [map_sub, expSubst_T, expSubst_T, smoothingSeries]
    norm_num
  · rw [one_mul, map_pow, map_add, expSubst_T, expSubst_T, circleSeries]
    norm_num

/-- **The value at the diagram** is the official Kauffman bracket at `A = exp h`, times `(-1) ^ k`
for a diagram with `k` components and the power `-w` of `-A ^ 3`, where `w` is the writhe. -/
theorem jonesSkein_eq : D.jonesSkein D.visitPerm Finset.univ D.upperVisit =
    expExpansion 1 ((-1) ^ D.numComponents *
      (((-(isUnit_T (R := ℤ) 3).unit) ^ (-D.writhe) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.kauffmanBracket (ofUnoriented D.toUnorientedDiagram h)) := by
  have h₁ : (-3 * D.writhe).negOnePow = D.writhe.negOnePow :=
    (Int.negOnePow_eq_iff _ _).2 ⟨-2 * D.writhe, by ring⟩
  have h₂ : C (((D.numComponents : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ[T;T⁻¹]) ^ D.numComponents := by
    simp [Int.negOnePow_def]
  rw [jonesSkein_eq_expSubst D h, ColouredJonesSeries.expSubst_eq,
    Bracket.kauffmanBracket_ofUnoriented, Bracket.neg_unit_T_three_zpow, h₁,
    Canon.LinkDiagram.jonesBracket, Int.negOnePow_add, Units.val_mul, C.map_mul, h₂,
    mul_assoc (_ ^ _)]

/-- **The value at the diagram** is the official normalised bracket at `A = exp h`, times `(-1) ^ k`
for a diagram with `k` components. -/
theorem jonesSkein_eq_normalisedKauffmanBracket :
    D.jonesSkein D.visitPerm Finset.univ D.upperVisit = (-1) ^ D.numComponents *
      expExpansion 1 (LinkPoly.normalisedKauffmanBracket (ofUnoriented D.toUnorientedDiagram h)
        (ofLinkOrientation D h)) := by
  have hw : (ofUnoriented D.toUnorientedDiagram h).writhe (ofLinkOrientation D h) = D.writhe :=
    Finset.sum_congr rfl fun c _ => sign_ofLinkOrientation D h c
  rw [jonesSkein_eq D h, mul_assoc, map_mul, LinkPoly.normalisedKauffmanBracket, hw, map_pow,
    map_neg, map_one]

/-- Changing a crossing does not change the skein function, so that its values at all choices of the
over strands are those of diagrams. -/
theorem jonesSkein_switchCrossing (c : Fin D.numCrossings) :
    (D.switchCrossing c).jonesSkein = D.jonesSkein :=
  rfl

end Published3.Links.JonesSkein
