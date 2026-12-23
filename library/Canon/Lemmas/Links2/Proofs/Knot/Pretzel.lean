import Canon.Knot.Pretzel
import Canon.Lemmas.Links2.Proofs.Diagram.Pretzel
import Canon.Lemmas.Links2.Proofs.Knot.SphereDiagram

/-!
# Pretzel knots

The proofs on knot families call a knot of `ℝ³` a pretzel knot when the pretzel diagram of a list of
integers, read as an unoriented code, represents it.  Officially a knot of the `3`-sphere is a
pretzel knot when the pretzel diagram, with some direction, is a diagram of it.  The two notions
agree for every list of integers and every knot of `ℝ³` and its image in the sphere.

## Main results

* `Published2.Links.PretzelKnot.isPretzel_iff`
-/

open scoped Manifold

namespace Published2.Links.PretzelKnot

/-- For every list `q` of integers, a knot of `ℝ³`, run in the time one, is the pretzel knot of `q`
in the sense of the proofs exactly when its image in the `3`-sphere officially is. -/
theorem isPretzel_iff {q : List ℤ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsPretzel q ↔ Knot.IsPretzel q K.toSphere :=
  (SphereDiagram.exists_isDiagramOfSphere_iff (Pretzel.isIso_pretzel_toUnoriented q)).symm

end Published2.Links.PretzelKnot
