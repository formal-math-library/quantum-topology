/-
Coordinates of space about the good domain of a slide.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeCoordinates

/-!
# Coordinates of space about the good domain of a slide

## Main definitions

* `HandleCalculus.Site.siteCoords`: space as the product of the plane and the layer coordinate.
-/

noncomputable section

namespace HandleCalculus.Site

/-- Space as the product of the plane and the layer coordinate, which comes first in space. -/
def siteCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  Bridge.tubeCoords.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ)

/-- The coordinates. -/
theorem siteCoords_apply (y : EuclideanSpace ℝ (Fin 3)) : siteCoords y = (⟨y 1, y 2⟩, y 0) := rfl

end HandleCalculus.Site
