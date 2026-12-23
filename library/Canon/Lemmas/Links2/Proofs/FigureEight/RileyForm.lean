/-
The images of the meridians of the figure-eight knot in Riley's normal form.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Holonomy
import Canon.Published2.RileyForm

/-!
# The meridians of the figure-eight knot in Riley's normal form

The proofs deform the holonomy of the figure-eight knot complement by a pair of complex numbers,
the eigenvalue of the meridians and Riley's parameter.  The images of the two meridians are the
official matrices of Riley's normal form.  At the eigenvalue zero, where there is no such matrix,
the proofs take the identity.

## Main results

* `Published2.Links.FigureEight.meridianMatrix_eq`,
  `Published2.Links.FigureEight.secondMeridianMatrix_eq`: the two matrices agree.
-/

open Canon.UpperHalfSpace3.FigureEight (Parameters)
open Published2.RileyForm

namespace Published2.Links.FigureEight

/-- The image of the first meridian is the official one, for every nonzero eigenvalue. -/
theorem meridianMatrix_eq (P : Parameters) (h : P.eigen ≠ 0) :
    P.meridianMatrix = firstMeridian (Units.mk0 P.eigen h) :=
  dif_neg h

/-- The image of the second meridian is the official one, for every nonzero eigenvalue. -/
theorem secondMeridianMatrix_eq (P : Parameters) (h : P.eigen ≠ 0) :
    P.secondMeridianMatrix = secondMeridian (Units.mk0 P.eigen h) P.root :=
  dif_neg h

end Published2.Links.FigureEight
