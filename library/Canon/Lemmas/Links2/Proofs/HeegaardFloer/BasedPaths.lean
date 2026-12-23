import Canon.Lemmas.FloerApplications.Based.TR.NearlySymmetricFamily
import Canon.Published2.NearlySymmetricPaths

/-!
# The space of nearly symmetric paths of a based diagram

`FarFloer.Based.NearlySymmetricData.PathsOf A` is the type of the paths of nearly symmetric almost
complex structures for the data `A` of a based diagram, in which the number of circles of a family
is free. It is the official space `Published2.NearlySymmetricPaths.pathSpace` for the circles and
marked points of the diagram and the open set and metric of `A`, with the same topology.

## Main results

* `Published2.Links.BasedPaths.homeomorph`
-/

open Set HeegaardFloer FarFloer.Based
open scoped Manifold

noncomputable section

namespace Published2.Links.BasedPaths

variable {D : BasedDiagram} (A : NearlySymmetricData D)

/-- The space of paths of the data `A` of a based diagram is the official space of the paths of
nearly symmetric structures for its circles, marked points, open set and metric. -/
def homeomorph :
    A.PathsOf ≃ₜ Published2.NearlySymmetricPaths.pathSpace (range ∘ D.lower) (range ∘ D.upper)
      A.marked A.nearDiagonal A.metric :=
  Homeomorph.setCongr A.nearlySymmetricPaths_eq.symm

/-- The homeomorphism does not change the paths. -/
theorem coe_homeomorph (J : A.PathsOf) :
    (homeomorph A J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) =
      J.1 :=
  rfl

end Published2.Links.BasedPaths
