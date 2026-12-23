import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Lemmas.Links2.Proofs.Knot.SphereDiagram

/-!
# The knots `5₂` and `6₁`

The proofs on knot families call a knot of `ℝ³` the knot `5₂` or `6₁` when it has the diagram of
the table or its mirror image, read as an unoriented code.  Officially a knot of the `3`-sphere is
`5₂` or `6₁` when one of the two diagrams, with some direction, is a diagram of it.  The two notions
agree for every knot of `ℝ³` and its image in the sphere.

## Main results

* `Published2.Links.SmallTwistKnots.isSixOne_iff`, `Published2.Links.SmallTwistKnots.isFiveTwo_iff`
-/

open scoped Manifold

namespace Published2.Links.SmallTwistKnots

open SphereDiagram

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot of `ℝ³`, run in the time one, is the knot `6₁` of the proofs exactly when its image in
the `3`-sphere is officially the knot `6₁`. -/
theorem isSixOne_iff : K.toPeriodOneKnot.IsSixOne ↔ Knot.IsSixOne K.toSphere :=
  (or_congr (exists_isDiagramOfSphere_iff Knot.isIso_doubleTwistDiagram_two_neg_four)
    (exists_isDiagramOfSphere_iff Knot.isIso_doubleTwistDiagram_neg_two_four)).symm

/-- A knot of `ℝ³`, run in the time one, is the knot `5₂` of the proofs exactly when its image in
the `3`-sphere is officially the knot `5₂`. -/
theorem isFiveTwo_iff : K.toPeriodOneKnot.IsFiveTwo ↔ Knot.IsFiveTwo K.toSphere :=
  (or_congr (exists_isDiagramOfSphere_iff Knot.isIso_doubleTwistDiagram_two_neg_three)
    (exists_isDiagramOfSphere_iff Knot.isIso_doubleTwistDiagram_neg_two_three)).symm

end Published2.Links.SmallTwistKnots
