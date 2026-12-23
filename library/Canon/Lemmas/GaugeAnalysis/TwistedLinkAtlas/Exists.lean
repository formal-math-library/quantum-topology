/-
Positive bifold atlases with convex domains, and metrics, for links in oriented three-manifolds.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.TwistedAtlas
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Boxes

/-!
# The bifold of a link

The atlas of boxes around a link is positive, so every link in a compact oriented three-manifold
has a positive bifold atlas with convex domains and a metric.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_bifold`: the atlas and a metric, for any link.
* `GaugeAnalysis.TwistedLinkAtlas.exists_positiveAtlas`: the same for a twisted link.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel Module
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The atlas of the boxes is positive. -/
theorem isPositive_linkAtlas {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p) :
    IsPositiveAtlas o (linkAtlas hcov) :=
  frameSign_linkAtlas hcov

/-- **The bifold of a link.**  A link in a compact oriented three-manifold has a positive bifold
atlas with convex chart domains and a metric on it. -/
theorem exists_bifold [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {K : Set Y}
    (hK : InstantonFloer.IsSmoothLink K) :
    ∃ A : BifoldAtlas 3 (𝓡 3) Y K, IsPositiveAtlas o A ∧ A.IsOriented ∧
      (∀ i, Convex ℝ (A.domain i)) ∧ Nonempty (BifoldMetric A) := by
  obtain ⟨f, g, -, -, hcov⟩ := exists_boxCover o hK
  exact ⟨linkAtlas hcov, isPositive_linkAtlas hcov,
    isOriented_of_isPositiveAtlas (isPositive_linkAtlas hcov), fun i => convex_boxDomain i,
    nonempty_metric_linkAtlas hcov⟩

/-- Every twisted link has a positive orbifold structure with convex chart domains and a metric. -/
theorem exists_positiveAtlas (X : TwistedLink) :
    ∃ P : PositiveAtlas X.orientation X.link,
      (∀ i, Convex ℝ (P.atlas.domain i : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        Nonempty (BifoldMetric P.atlas) := by
  obtain ⟨A, hA, hA', hconv, hm⟩ := exists_bifold X.orientation X.isSmoothLink
  exact ⟨⟨A, hA, hA'⟩, hconv, hm⟩

end GaugeAnalysis.TwistedLinkAtlas

end
