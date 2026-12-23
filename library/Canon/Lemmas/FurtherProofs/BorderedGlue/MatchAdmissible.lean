/-
Provincial admissibility of matched diagrams.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedAdmissible

/-!
# Admissibility along matches

A match that carries all curves to curves keeps provincial admissibility.

## Main results

* `FurtherProofs.BorderedGlue.isProvinciallyAdmissible_of_match`: matched diagrams.
-/

open BorderedFloer FloerTheory.BorderedMoves FurtherProofs.BorderedInvariance

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **Matches keep provincial admissibility.** -/
theorem isProvinciallyAdmissible_of_match (e : SurfaceMatch H H') (ha : e.MatchesAlpha)
    (hb : e.MatchesBeta) (hc : e.MatchesArcs) (h : H.IsProvinciallyAdmissible) :
    H'.IsProvinciallyAdmissible :=
  (EndMatch.ofSurfaceMatch e ha hb hc).isProvinciallyAdmissible h

end FurtherProofs.BorderedGlue

end
