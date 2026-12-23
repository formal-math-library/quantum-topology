/-
The punctured surface of a marked surface: the notions used in the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Other.Proofs.Manifold.Surface.Marked
import Canon.Published2.MarkedSurface.Punctured

/-!
# The punctured surface of a marked surface

The proofs remove the marked points of a marked surface and orient the open subset that is left as
the whole surface (`Canon.MarkedSurface.punctured`, `Canon.MarkedSurface.puncturedOrientation`), and
they ask that all marked points be on the boundary (`Canon.MarkedSurface.BoundaryMarked`).  The
official notions are `Published2.MarkedSurface.punctured`,
`Published2.MarkedSurface.puncturedOrientation` and `Published2.MarkedSurface.IsUnpunctured`.  They
agree for every marked surface.

## Main results

* `Published2.Links.MarkedSurface.punctured_eq`: the punctured surfaces are equal.
* `Published2.Links.MarkedSurface.puncturedOrientation_eq`: they have the same orientation.
* `Published2.Links.MarkedSurface.boundaryMarked_iff`: marked points on the boundary only.
-/

open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- The punctured surface of a marked surface in the proofs is the official one, the open subset
of the points that are not marked. -/
theorem punctured_eq (S : Canon.MarkedSurface) :
    S.punctured = Published2.MarkedSurface.punctured S.marked := rfl

/-- The punctured surface of a marked surface has the same orientation in the proofs and
officially. -/
theorem puncturedOrientation_eq (S : Canon.MarkedSurface) :
    S.puncturedOrientation = Manifold.Orientation.otherEquiv
      (Published2.MarkedSurface.puncturedOrientation
        (Manifold.Orientation.otherEquiv.symm S.orientation) S.marked) :=
  (ManifoldOrientation.otherEquiv_restrict (Manifold.Orientation.otherEquiv.symm S.orientation)
    (Published2.MarkedSurface.punctured S.marked)).symm

/-- In the proofs all marked points of a marked surface lie on the boundary exactly when the
surface is officially unpunctured. -/
theorem boundaryMarked_iff (S : Canon.MarkedSurface) :
    S.BoundaryMarked ↔ Published2.MarkedSurface.IsUnpunctured (𝓡∂ 2) S.marked :=
  Iff.rfl

end Published2.Links.MarkedSurface
