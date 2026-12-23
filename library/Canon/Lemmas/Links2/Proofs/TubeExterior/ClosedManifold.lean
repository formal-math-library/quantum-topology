/-
The exterior of a framed knot in a closed 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.TubeExterior.Blowup
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.Filling

/-!
# The exterior of a framed knot in a closed 3-manifold

A tube of a closed 3-manifold is a framed knot.  Its exterior, a bordism from the torus to the empty
surface, is the official exterior.

## Main results

* `Published2.Links.TubeBlowup.isExterior_closedExterior`: the exteriors agree.
-/

noncomputable section

open Canon.TubeExterior
open Published2.TubeExterior

namespace Published2.Links.TubeBlowup

variable {M : Canon.ClosedOrientedManifold 3} {t : Circle × ℂ → M.carrier}

/-- The exterior of a framed knot in a closed 3-manifold `M`, given by an open solid torus `t`, is
the official exterior of this solid torus in `M`, seen as a bordism between empty surfaces. -/
theorem isExterior_closedExterior
    (h : Canon.IsFramedLinkTubes M.orientation fun _ : Fin 1 => t) :
    IsExterior (X := Bordism.official (closedExterior h))
      (fun _ : Fin 1 => pointFromEmpty (Canon.closedBordism 2 M) ∘
        Canon.closedBordismDiffeomorph 2 M ∘ t) (toriEquiv (Equiv.refl (Fin 1)))
      (inclusion (Equiv.refl (Fin 1)) (isFramedLinkTubes_closedTube h)
        range_subset_interior_closed) :=
  isExterior_blowup _ _ _

end Published2.Links.TubeBlowup

end
