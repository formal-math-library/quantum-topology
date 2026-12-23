/-
Every knot of the 3-sphere has a preferred closure.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Exists

/-!
# Preferred closures exist

A closure in which the two edges of each meridional annulus go to one curve keeps the meridian, as
that curve lies in the surface.  So the closure of a knot exterior by an annulus is preferred.

## Main results

* `GaugeAnalysis.PreferredClosure.isPreferredClosure_of_edges`: the criterion.
* `GaugeAnalysis.PreferredClosure.exists_isPreferredClosure`: every knot has a preferred closure.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.PreferredClosure

/-- A closure by an annulus in which the two edges of each meridional annulus go to one curve is
preferred. -/
theorem isPreferredClosure_of_edges {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
    [Fact (∃ F, Knot.IsSeifertSurface K F)] (G : Sutured.KnotClosure K oZ)
    (hT : G.closure.genusT = 0)
    (h : ∀ i z, G.closure.inclM (G.sutures.collar i (z, 1)) =
      G.closure.inclM (G.sutures.collar i (z, -1))) : IsPreferredClosure G := by
  refine ⟨hT, fun i => ⟨⟨fun p => G.closure.inclM (G.sutures.collar i (p.2, 1)),
    G.closure.inclM.continuous.comp ((G.sutures.collar i).contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_const))⟩, ?_, fun z => rfl, fun z => h i z⟩,
    G.isSeifertCapping, G.isKnotExterior⟩
  rintro _ ⟨⟨s, z⟩, rfl⟩
  exact Or.inl ⟨_, (G.sutures.mem_rPlus_iff i (z, 1)).2 le_rfl, rfl⟩

/-- **Every knot of the 3-sphere has a preferred closure, of genus one.** -/
theorem exists_isPreferredClosure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ G : Sutured.KnotClosure K, G.closure.genus = 1 ∧ IsPreferredClosure G :=
  let ⟨G, hg, hT, h⟩ := KnotClosure.exists_knotClosure K
  ⟨G, hg, isPreferredClosure_of_edges G hT h⟩

end GaugeAnalysis.PreferredClosure

end
