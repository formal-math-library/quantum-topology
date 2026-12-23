/-
The turned-over surface of a layered setting and the official reversal of orientation.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.TurnOver

/-!
# The surface of a turned-over setting

The proofs on layered links turn a setting over and give its surface the other orientation, as
`Canon.LayeredSetting.turnedSurface`.  This is the official reversal
`BordismB.ClosedOrientedManifold.reverse` of the surface.

## Main results

* `Published2.Links.TurnedSurface.ofOther_turnedSurface`
-/

noncomputable section

open BordismB.ClosedOrientedManifold (ofOther)

namespace Published2.Links.TurnedSurface

/-- **The turned-over surface** of every layered setting is the official reversal of its surface:
the same surface, each tangent plane with the other orientation. -/
theorem ofOther_turnedSurface {g : ℕ} (s : Canon.LayeredSetting g) :
    ofOther s.turnedSurface = BordismB.ClosedOrientedManifold.reverse (ofOther s.surface) :=
  BordismB.ClosedOrientedManifold.ofOther_reverse s.surface

end Published2.Links.TurnedSurface

end
