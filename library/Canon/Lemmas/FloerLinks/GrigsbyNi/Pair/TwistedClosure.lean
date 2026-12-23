/-
The closure of a strand family, twisted along the spanning disc of the axis, together with the axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TangleClosure.StrandFamily

/-!
# Twisted closures with the axis

The solid torus in which strands close up is the complement of the great circle on which the
first two coordinates of the sphere vanish, read by the standard tube of the other great circle:
the point `(z, t)` is `(e^{2πit}, z) / √(1 + |z|²)`.  Reading it by the `a` times twisted tube
composes the closure with `a` full twists.

## Main definitions

* `FloerLinks.GrigsbyNi.IsTwistedClosure`
-/

noncomputable section

open Metric Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- The link is made of the axis, run backwards if `rev`, and of one component for every cycle of
the strands at time `0`, read by the `a` times twisted tube and run with period `2π` upwards
through the period of the cycle. -/
structure IsTwistedClosure {n : ℕ} (E : Knot.StrandFamily n) (a : ℤ) (rev : Bool)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (numCycles E.next + 1)) :
    Prop where
  /-- The first component is the axis. -/
  axis : ∀ θ : ℝ, (L 0 θ : EuclideanSpace ℝ (Fin 4)) =
    !₂[0, 0, Real.cos (bif rev then -θ else θ), Real.sin (bif rev then -θ else θ)]
  /-- The others are the twisted closed strands. -/
  strand : ∀ (j : Fin (numCycles E.next)) (θ : ℝ),
    L j.succ θ = Knot.SphereTube.tubeMap a
      (2 * π * (E.curve 0 (cycleMin E.next j)
          ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * π) * θ)).2,
        (E.curve 0 (cycleMin E.next j)
          ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * π) * θ)).1)

end FloerLinks.GrigsbyNi

end
