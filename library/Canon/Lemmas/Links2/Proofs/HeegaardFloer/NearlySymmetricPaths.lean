import Canon.Lemmas.FloerAnalysis.TR.NearlySymmetricFamily
import Canon.Published2.NearlySymmetricPaths

/-!
# The space of nearly symmetric paths

`FloerAnalysis.NearlySymmetricData.PathsOf A` is the type of the paths of nearly symmetric almost
complex structures for the data `A` of a pointed Heegaard diagram. It is the official space
`Published2.NearlySymmetricPaths.pathSpace` for the curves and marked points of the diagram and the
open set and metric of `A`, with the same topology.

## Main results

* `Published2.Links.NearlySymmetricPaths.pathSpace_eq`: the set of these paths.
* `Published2.Links.NearlySymmetricPaths.homeomorph`: the two spaces.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

noncomputable section

namespace Published2.Links.NearlySymmetricPaths

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- The paths for the data `A` are the official nearly symmetric paths for the same data. -/
theorem pathSpace_eq :
    Published2.NearlySymmetricPaths.pathSpace (range ∘ D.lower) (range ∘ D.upper) A.marked
        A.nearDiagonal A.metric =
      {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
        A.IsPath J} :=
  A.nearlySymmetricPaths_eq

/-- **The space of paths of the data `A`** is the official space of the paths of nearly symmetric
structures for its curves, marked points, open set and metric. -/
def homeomorph :
    A.PathsOf ≃ₜ Published2.NearlySymmetricPaths.pathSpace (range ∘ D.lower) (range ∘ D.upper)
      A.marked A.nearDiagonal A.metric :=
  Homeomorph.setCongr (pathSpace_eq A).symm

/-- The homeomorphism does not change the paths. -/
theorem coe_homeomorph (J : A.PathsOf) :
    (homeomorph A J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) =
      J.1 :=
  rfl

end Published2.Links.NearlySymmetricPaths
