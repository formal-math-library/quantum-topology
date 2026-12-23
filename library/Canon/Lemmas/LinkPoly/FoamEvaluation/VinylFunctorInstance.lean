/-
The pieces in the frames of resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidCupCap
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidExchange
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidFramesConnected
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorUnit

/-!
# Pieces in the frames of resolutions

The frames of the resolutions of drawn braid closures have pieces.

* `GlFoam.BraidDrawing.hasPieces_resolutionFrames`: all fields.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace BraidDrawing

open Vinyl

/-- **Resolutions have pieces.** -/
theorem hasPieces_resolutionFrames (N m : ℕ) [NeZero N] :
    HasPieces (resolutionFrames N m) where
  nonempty _ hv := resolutionFrames_nonempty N hv
  connected v _ := resolutionFrames_connected N m v
  cup := row_unitElement_mem N m (resolutionFrames_connected N m [])
  cap := exists_capColumn N m (resolutionFrames_connected N m [])
  variableMul v x := hasRealisation_variableMul v x
  unit h v := hasRealisation_unit h v
  counit h v := hasRealisation_counit h v
  split h v := hasRealisation_split h v
  merge h v := hasRealisation_merge h v
  exchange ha hb hab v := hasRealisation_exchange ha hb hab v
  braid h v := hasRealisation_sixBraid h v
  braidBack h v := hasRealisation_sixBraidBack h v

end BraidDrawing

end GlFoam
