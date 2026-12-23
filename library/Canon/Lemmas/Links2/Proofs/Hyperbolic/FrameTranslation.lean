import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Canon.Published2.Cusp.Parabolic

/-!
# Parabolic isometries with a given frame

The translation by a complex number in a frame, in the proofs, is the official parabolic isometry
with the same frame and the same number.

* `isometryGroupEquiv_cuspTranslation`: the isometries agree.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.Parabolic

/-- The translation `Canon.UpperHalfSpace3.frameTranslation` by a complex number in a frame is the
parabolic isometry `Published2.Parabolic.cuspTranslation`, in the coordinates of the other upper
half-space.  This holds for all frames in `SL(2, ℂ)` and all complex numbers. -/
theorem isometryGroupEquiv_cuspTranslation (g : SL(2, ℂ)) (w : ℂ) :
    isometryGroupEquiv (Published2.Parabolic.cuspTranslation g w) =
      Canon.UpperHalfSpace3.frameTranslation g w :=
  isometryGroupEquiv_moebius _

end Published2.Links.Parabolic
