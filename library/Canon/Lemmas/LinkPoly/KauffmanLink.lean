/-
Kauffman's regular isotopy invariant, corrected by the self-writhe, is an invariant of unoriented
links in Euclidean 3-space.
-/
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Kauffman's `Λ` on the codes of one link

Kauffman's invariant `Λ` of regular isotopy is multiplied by `a ^ (± 1)` by a curl.  Dividing it
by `a ^ s(P)`, where `s(P)` is the sum of the signs of the crossings of a component of the code
`P` with itself (a number that does not depend on directions), gives an invariant of unoriented
links of `ℝ³`.

* `Diagram.PD.IsDiagramOf.writhe_eq_selfWrithe_add`: the writhe of an oriented code of a link is
  `s(P)` plus twice the total linking number of the link.
* `LinkPoly.IsKauffmanLambda.selfWrithe_mul_eq`: `a ^ (-s(P)) * Λ(P)` is the same for all codes of
  one link.
* `LinkPoly.IsKauffmanLambda.selfWrithe_mul_eq_of_unorientedEquivalent`: the same for codes of
  two links that are equivalent as unoriented links.
-/

open scoped Manifold ContDiff

namespace LinkPoly

open Diagram KauffmanDescent

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R} {k : ℕ} {P P' : PD} {o : P.Orientation}
  {o' : P'.Orientation}
  {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The writhe of an oriented code of a link in `ℝ³` is the sum of the signs of the crossings of
a component with itself plus twice the total linking number of the link. -/
theorem _root_.Diagram.PD.IsDiagramOf.writhe_eq_selfWrithe_add (h : P.IsDiagramOf o L) :
    P.writhe o = selfWrithe P + 2 * L.totalLinkingNumber := by
  classical
  rw [← h.sum_sign_mixed_eq, selfWrithe_eq P o, PD.writhe, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : P.componentOf (c, 0) = P.componentOf (c, 1)
  · have hc' : StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1) :=
      (P.componentOf_eq_iff_rel _ _).1 hc
    rw [if_pos hc, if_pos hc', add_zero]
  · have hc' : ¬ StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1) := fun h' =>
      hc ((P.componentOf_eq_iff_rel _ _).2 h')
    rw [if_neg hc, if_neg hc', zero_add]

/-- **The framing-free value of Kauffman's `Λ`.**  For two codes of one link in `ℝ³`, with any
directions, the values `a ^ (-s(P)) * Λ(P)`, where `s(P)` is the sum of the signs of the
crossings of a component with itself, are equal. -/
theorem IsKauffmanLambda.selfWrithe_mul_eq {Λ : PD → R} (hΛ : IsKauffmanLambda a z Λ)
    (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L) :
    ((a ^ (-selfWrithe P) : Rˣ) : R) * Λ P = ((a ^ (-selfWrithe P') : Rˣ) : R) * Λ P' := by
  obtain ⟨hinv, -, hpos, hneg, -⟩ := hΛ.planarForm
  have hF := eq_of_planarChain_of_regular (a := a) (Λ := Λ)
    (F := fun X => ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ X.1) hinv hpos hneg
    (fun D o _ => rfl) (h.planarChain h')
  simp only at hF
  rw [h.writhe_eq_selfWrithe_add, h'.writhe_eq_selfWrithe_add, neg_add, neg_add, zpow_add,
    zpow_add, Units.val_mul, Units.val_mul, mul_comm (((a ^ (-selfWrithe P) : Rˣ) : R)),
    mul_comm (((a ^ (-selfWrithe P') : Rˣ) : R)), mul_assoc, mul_assoc] at hF
  have hu : IsUnit (((a ^ (-(2 * L.totalLinkingNumber)) : Rˣ) : R)) := Units.isUnit _
  exact hu.mul_left_cancel hF

/-- **The framing-free value of Kauffman's `Λ` is an invariant of unoriented links.**  For codes
of two links in `ℝ³` that are equivalent as unoriented links with unnumbered components, the
values `a ^ (-s(P)) * Λ(P)`, where `s(P)` is the sum of the signs of the crossings of a component
with itself, are equal. -/
theorem IsKauffmanLambda.selfWrithe_mul_eq_of_unorientedEquivalent {Λ : PD → R}
    (hΛ : IsKauffmanLambda a z Λ) (hLL' : L.UnorientedEquivalent L')
    (h : P.IsDiagramOf o L) (h' : P'.IsDiagramOf o' L') :
    ((a ^ (-selfWrithe P) : Rˣ) : R) * Λ P = ((a ^ (-selfWrithe P') : Rˣ) : R) * Λ P' := by
  obtain ⟨o₁, h₁⟩ := Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent h hLL'
  exact hΛ.selfWrithe_mul_eq h₁ h'

end LinkPoly
