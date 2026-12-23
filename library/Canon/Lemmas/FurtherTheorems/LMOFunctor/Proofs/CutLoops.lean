/-
The cores of the two new leaves of a cut edge.
-/
import Canon.Bridge.Proofs.Clasper.Model.Scalar
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceLink
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedFamily

/-!
# The loops at a cut edge

When an edge of a clasper is cut, each of the two short edges gets a new leaf.  Its core is the image
of an ellipse under the map that moves the short edge into the old one.

## Main definitions

* `FurtherTheorems.LMOFunctor.cutLoop`: the two cores.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations Clasper

/-- The core of the new leaf at the side `b` of an edge cut by the maps `K`. -/
def cutLoop (K : Bool → Space → Space) (b : Bool) (z : Circle) : Space :=
  K b (Canon.Clasper.leafPlace b !₂[(z : ℂ).re,
    (if b then -(z : ℂ).im else (z : ℂ).im) / ModelBridge.breadth, 0])

end FurtherTheorems.LMOFunctor

end
