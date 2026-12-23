import Canon.Lemmas.Knot.GordonLitherland.PushedSurface
import Canon.Published3.Knot.PushIn

/-!
# The radial push into the 4-ball

The map by which some proofs push a surface of `ℝ³` into the 4-ball is the official one.
-/

open scoped Manifold

namespace Published3.Links.PushPoint

/-- **The push.** The map that moves the points of `ℝ³`, seen in the 3-sphere, inwards along their
radii to the depth of a push carries the surface to the pushed surface. -/
theorem pushPoint_agreement {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (P : Push L F) :
    Knot.pushPoint P.depth '' F = pushIn P := rfl

end Published3.Links.PushPoint
