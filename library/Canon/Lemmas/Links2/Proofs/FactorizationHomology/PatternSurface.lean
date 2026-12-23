import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SurfaceMap
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.GluingPattern

/-!
# The surface of a gluing pattern

The proofs glue the surface of a gluing pattern from a half plane with legs and from bands, whose
ends are glued to the legs.  The official surface lies over the plane.  They are homeomorphic for
every gluing pattern.

## Main definitions

* `Published2.Links.FactorizationHomology.surfaceHomeomorph`: the homeomorphism.
-/

universe u

namespace Published2.Links.FactorizationHomology

variable {n : ℕ}

/-- **The surface of a gluing pattern.**  For every gluing pattern, the surface of the proofs is
homeomorphic to the official one.  The half plane becomes the strip, its legs become the legs of the
handles, and each band becomes the bar that joins the two legs to which its ends are glued. -/
noncomputable def surfaceHomeomorph (P : GluingPattern n) :
    (patternEquiv.symm P).Surface ≃ₜ (GluingPattern.markedInterval.{u} P).1.carrier :=
  _root_.FactorizationHomology.Bridge.surfaceHomeomorph P

end Published2.Links.FactorizationHomology
