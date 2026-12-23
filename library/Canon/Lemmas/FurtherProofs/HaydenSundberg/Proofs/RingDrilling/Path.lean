import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.DrilledData
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.PathData

/-!
# Simplifying the coned-off complex

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon.FacetComplex VolumeConjecture.Expansion

set_option maxRecDepth 100000 in
/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 320 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 320 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 320 pathMoves3
    (pathFacets2, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 320 reducedFacets apex drilledFacets apex :=
  ((isPairHomeomorphic_of_applyMoves pathStep3).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end FurtherProofs.HaydenSundberg.RingDrilling
