/-
Diagrams that are joined by a generic deformation for some generic paths.
-/
import Canon.FloerAnalysis.Naturality.Deformation

/-!
# Generic deformations between diagrams

Any two generic paths of one diagram are joined by a continuation.  So to lead edges from one record
of an embedded diagram to another it suffices to have a generic deformation for some generic paths.

## Main definitions

* `FurtherProofs.FloerNaturality.HasDeformation E E'`: a generic deformation leads from `E` to
  `E'`.
-/

open HeegaardFloer FloerAnalysis

namespace FurtherProofs.FloerNaturality

/-- A generic deformation leads from the diagram `E` to the diagram `E'`, from some generic path to
some generic path. -/
def HasDeformation {N : BasedThreeManifold} (E E' : AnalyticDiagram N.orientation) : Prop :=
  ∃ J ∈ GenericPaths E, ∃ J' ∈ GenericPaths E', IsJoinedByDeformation E J E' J'

end FurtherProofs.FloerNaturality
