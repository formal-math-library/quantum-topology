import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.CoreData

/-!
# The knot with four rings in the join of two cycles

Stellar moves make the arcs of the grid diagram in the join of two cycles a full subcomplex of a
smaller triangulation.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon Canon.FacetComplex VolumeConjecture.Expansion

set_option maxRecDepth 100000 in
/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 320 coreMoves1
    (joinFacets 25, gridEdges) = some (coreFacets1, coreEdges1) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 320 coreMoves2
    (coreFacets1, coreEdges1) = some (coreFacets2, coreEdges2) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 320 coreMoves3
    (coreFacets2, coreEdges2) = some (coreFacets3, coreEdges3) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 4 is allowed and gives this result. -/
theorem coreStep4 : applyMoves 320 coreMoves4
    (coreFacets3, coreEdges3) = some (coreFacets4, coreEdges4) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 5 is allowed and gives this result. -/
theorem coreStep5 : applyMoves 320 coreMoves5
    (coreFacets4, coreEdges4) = some (coreFacets5, coreEdges5) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 6 is allowed and gives this result. -/
theorem coreStep6 : applyMoves 320 coreMoves6
    (coreFacets5, coreEdges5) = some (coreFacets6, coreEdges6) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 7 is allowed and gives this result. -/
theorem coreStep7 : applyMoves 320 coreMoves7
    (coreFacets6, coreEdges6) = some (coreFacets7, coreEdges7) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 8 is allowed and gives this result. -/
theorem coreStep8 : applyMoves 320 coreMoves8
    (coreFacets7, coreEdges7) = some (fullFacets, fullEdges) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 320 fullFacets fullEdges (joinFacets 25) gridEdges :=
  (((((((isPairHomeomorphic_of_applyMoves coreStep8).trans
    (isPairHomeomorphic_of_applyMoves coreStep7)).trans
    (isPairHomeomorphic_of_applyMoves coreStep6)).trans
    (isPairHomeomorphic_of_applyMoves coreStep5)).trans
    (isPairHomeomorphic_of_applyMoves coreStep4)).trans
    (isPairHomeomorphic_of_applyMoves coreStep3)).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end FurtherProofs.HaydenSundberg.RingDrilling
