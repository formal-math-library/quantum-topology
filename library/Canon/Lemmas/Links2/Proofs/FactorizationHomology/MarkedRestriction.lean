import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscs
import Canon.Published2.MarkedSurfaces.Restriction

/-!
# Open subsets of marked surfaces

The open subset of a marked surface in the proofs, with the marked points that lie in it, is the
official restriction of the marked surface.

## Main results

* `Published2.Links.FactorizationHomology.marked_restrictMarked`
-/

universe u

open FactorizationHomology TopologicalSpace

namespace Published2.Links.FactorizationHomology

/-- **The restrictions of marked surfaces agree**, for every marked surface and every open subset.
The objects `CoveredSurface` of the proofs are marked surfaces `marked`, with other morphisms. -/
theorem marked_restrictMarked (X : Bridge.CoveredSurface.{u}) (U : Opens X.marked.surface) :
    (Bridge.restrictMarked X U).marked = MarkedSurfaces.restrict X.marked U :=
  rfl

end Published2.Links.FactorizationHomology
