/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesMove
import Canon.Lemmas.Skein.SLnCounit.Horseshoe

/-!
# A tube over the bottom of a face

The parallel edges of two neighbouring vertices at the bottom of a face lie in the two arms of a
U-shaped tube.  In the coordinates of the tube the two vertices are a sink next to a source, and the
strands of a braid are nested cups with the braid in the left arm.

## Main definitions

* `FurtherTheorems.SLnInjective.tubeMap`: the coordinates of the tube.
* `FurtherTheorems.SLnInjective.cupPicture`: nested cups under a braid.
-/

open scoped Manifold ContDiff
open Set Skein WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The side of the tube: `-1` up to `-1/2` and `1` from `1/2` on. -/
def tubeSide (t : ℝ) : ℝ :=
  SLnCounit.bendSide (1 / 2) t

/-- The coordinates of the U-shaped tube around the plane `x₁ = 0`.  The lines parallel to the first
coordinate `t` are nested arcs, which are vertical for `1/2 ≤ |t|`; those with positive `t` lie on
the left, at positive `x₁`, if `b` holds. -/
def tubeMap (b : Bool) (q : Space) : Space :=
  !₂[1 / 2 + (q 0 * tubeSide (q 0) - (1 + dirSign b * q 1 / 4) * (1 - tubeSide (q 0) ^ 2)) / 16,
    (dirSign b + q 1 / 4) * tubeSide (q 0), q 2 / 4]

/-- The nested cups under the positive braid of `σ`, which is in the left arm of the tube. -/
def cupPicture (n : ℕ) (b : Bool) (σ : Equiv.Perm (Fin n)) : Set (TangentPair (𝓡 3) Space) :=
  tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
    (tangentPairMap (J' := 𝓡 3) (stretch fun t => t + 4 * dirSign b) '' braid σ)

end FurtherTheorems.SLnInjective
