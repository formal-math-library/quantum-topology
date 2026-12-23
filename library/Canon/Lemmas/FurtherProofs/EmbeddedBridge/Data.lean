/-
Data for the instanton homology of a web with an embedded bridge, with no generator.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.WebSharpSpace
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Colourings
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Flat
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Polar

/-!
# The instanton homology of a web with an embedded bridge

A sphere that crosses the web once is covered, without the crossing, by one chart of space that
surrounds the crossing.  A flat bifold connection would have a parallel frame there, so there is
none: without a perturbation the complex has no generator.

## Main results

* `FurtherProofs.EmbeddedBridge.exists_floerData`: data with no generator, for every marking.
* `FurtherProofs.EmbeddedBridge.exists_sharpData`: data of the web with zero homology.
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis GaugeAnalysis.WebAtlas GaugeAnalysis.SharpBridge FarTopology.Excision

noncomputable section

namespace FurtherProofs.EmbeddedBridge

attribute [local instance] fact_four

variable {K : Web} {e : K.Edge}

/-- **Data with no generator, for every marking.**  For some ball at infinity and any marking a
web with an embedded bridge has, with the link, positive data in normal coordinates with convex
domains, no perturbation, no critical connection and zero homology. -/
theorem exists_floerData (h : K.IsEmbeddedBridge e) :
    ∃ r, IsBallRadius K r ∧ ∀ U w : Set ThreeSphere,
      ∃ d : FloerData (𝓡 3) (sharpSet K r) U w, IsPositiveAtlas d.atlas ∧
        (∀ i, Convex ℝ (d.atlas.domain i)) ∧ (∀ p ∈ sharpSet K r, d.atlas.IsConicalAt p) ∧
        IsEmpty d.CriticalClass ∧ Subsingleton d.homology := by
  obtain ⟨f, x, hf, hfK, hxe, v, hv, hcross⟩ := h
  obtain ⟨g, hg, hinj, hdet, hgK, hbdd, N, hN, hxN, hcover⟩ :=
    exists_chart K.isCompact_carrier.isClosed hf hfK (K.smooth_edge _ (points_subset e hxe)) hv
      hcross
  obtain ⟨R, hR, hsub⟩ := (hbdd.union K.isCompact_carrier.isBounded).exists_pos_norm_lt
  have hr : (0 : ℝ) < R⁻¹ := inv_pos.2 hR
  have hlt : ∀ p, p ∈ range g ∪ K.carrier → R⁻¹ * ‖p‖ < 1 := fun p hp => by
    rw [inv_mul_lt_iff₀ hR, mul_one]
    exact hsub p hp
  have hball : IsBallRadius K R⁻¹ :=
    (WebSharp.isBallRadius_iff K _).2 ⟨hr, fun p hp => hlt p (Or.inr hp)⟩
  refine ⟨R⁻¹, hball, fun U w => ?_⟩
  obtain ⟨A₀, hpos, hconv, hsm, hcone⟩ := exists_atlas hball
  let G : Option (InnerBox g) → E3 → E3 := fun o => o.elim g fun b => boxMap b.1.1 b.1.2
  have hGg : ∀ o z, G o z ∈ range g := fun o z => by
    rcases o with _ | b
    · exact ⟨z, rfl⟩
    · exact b.2.2 (boxMap_mem b.2.1 z)
  have hS : ∀ p ∈ range g, toSphere p ∉ sharpSet K R⁻¹ := by
    rintro _ ⟨z, rfl⟩
    rw [WebSharp.toSphere_mem_sharpSet_iff K hr (hlt _ (Or.inl ⟨z, rfl⟩)).le]
    exact hgK z
  obtain ⟨A, hApos, hAor, hAconv, hAcone, ⟨m⟩, i, hi⟩ := exists_addCharts A₀ hpos hconv
    (K.finite_vertices.image _) hsm G
    (fun o => by
      rcases o with _ | b
      · exact hg
      · exact isDiffeoAt_boxMap b.2.1)
    (fun o => by
      rcases o with _ | b
      · exact hinj
      · exact Function.LeftInverse.injective (g := boxInv b.1.1 b.1.2) (boxInv_boxMap b.2.1))
    (fun o => by
      rcases o with _ | b
      · exact hdet
      · exact det_boxMap_pos b.2.1)
    (fun o z => hS _ (hGg o z))
  have hno : ∀ c : MarkedConnection A U w,
      c.form ∉ criticalForms m ([] : Perturbation A U w) c.spin := fun c hc =>
    false_of_chart hg hinj (fun o => (hi o).1) (fun o => (hi o).2.1) (fun z => (hi none).2.2 z)
      (fun b z => (hi (some b)).2.2 z) hN hxN (Or.inl (mem_image_of_mem _ (hfK.ge rfl).2))
      (fun p hp hpS => hcover ⟨hp, fun hpK => hpS (Or.inl (mem_image_of_mem _ hpK))⟩)
      c.isConnection fun o z μ ν => ParallelFrame.curvature_eq_zero m c.spin hc
        (by rw [(hi o).2.1]; exact mem_univ z) μ ν
  let d : FloerData (𝓡 3) (sharpSet K R⁻¹) U w :=
    { atlas := A
      isOriented := hAor
      convex_domain := hAconv
      metric := m
      perturbation := []
      isGood := (Supplements.isGoodUpTo_iff_isGoodOver hAor hAconv).2 fun c h =>
        absurd h (hno c) }
  exact ⟨d, hApos, hAconv, fun p hp => hAcone p (hcone p hp),
    ⟨fun q => Quot.inductionOn q fun c => hno c.1 c.2⟩,
    have : IsEmpty d.CriticalClass := ⟨fun q => Quot.inductionOn q fun c => hno c.1 c.2⟩
    (Submodule.Quotient.mk_surjective d.boundaries).subsingleton⟩

/-- **Data of a web with an embedded bridge with zero homology.**  A web with an embedded bridge has
data for its instanton homology with no generator, so with zero group. -/
theorem exists_sharpData (h : K.IsEmbeddedBridge e) :
    ∃ a : SharpData K, IsEmpty a.data.CriticalClass ∧ Subsingleton a.homology := by
  obtain ⟨r, hr, hd⟩ := exists_floerData h
  obtain ⟨d, hpos, -, hcone, hempty, hsub⟩ := hd (markedBall r) (hopfArc r)
  exact ⟨⟨⟨r, hr⟩, d, hpos, hcone⟩, hempty, hsub⟩

end FurtherProofs.EmbeddedBridge

end
