/-
Pages with room for the circles outside them.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.PageIn

/-!
# Free pages

The circles of a diagram with a page are moved outside the page only.  There is room for this when
neither the lower nor the upper circles disconnect the rest of the surface, none of them stays in
the page, and the basepoint reaches the edge of the page off the circles.

## Main definitions

* `FurtherProofs.ContactClass.HasFreePage D Q G`: the page `Q` of `D` is free.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*}

/-- The page `Q` with the strips `G` of the diagram `D` is *free*: the rest of the surface is not
disconnected by the lower circles and not by the upper ones, each of which leaves the page, and the
basepoint reaches the edge of the page off the circles. -/
structure HasFreePage (D : AnalyticDiagram o) (Q : Set M) (G : κ → ℂ → M) : Prop
    extends HasPage D Q G where
  isPreconnected_lower : IsPreconnected (closure (D.inclusion ⁻¹' Q) ∪ ⋃ i, range (D.lower i))ᶜ
  isPreconnected_upper : IsPreconnected (closure (D.inclusion ⁻¹' Q) ∪ ⋃ i, range (D.upper i))ᶜ
  lower_notSubset : ∀ i, ¬range (D.lower i) ⊆ closure (D.inclusion ⁻¹' Q)
  upper_notSubset : ∀ i, ¬range (D.upper i) ⊆ closure (D.inclusion ⁻¹' Q)
  exists_joinedIn : ∃ p ∈ closure (closure (D.inclusion ⁻¹' Q))ᶜ,
    JoinedIn (closure (D.inclusion ⁻¹' Q) \
      ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))) D.basepoint p

end FurtherProofs.ContactClass
