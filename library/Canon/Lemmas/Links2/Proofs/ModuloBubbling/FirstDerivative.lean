/-
First derivatives of maps that converge smoothly into a manifold, read in a normed space.
-/
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.LimitClass
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# First derivatives of smoothly convergent maps

Maps into a manifold that converge smoothly in charts do so with their first derivatives when they
are read in a normed space, to which the manifold is mapped.

## Main results

* `Published2.Links.ModuloBubbling.tendsto_fderivWithin_comp`: convergence at points that converge.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Published2.Links.ModuloBubbling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {e : X → W}

/-- When maps converge smoothly, the first derivatives of their images under a smooth map into a
normed space converge at points that converge. -/
theorem tendsto_fderivWithin_comp {u : ℕ → V → X} {w : V → X} {Ω : Set V} (hΩ : UniqueDiffOn ℝ Ω)
    (h : Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) u w atTop Ω) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {z₀ : V} (hz₀ : z₀ ∈ Ω) :
    Tendsto (fun p : ℕ × V => fderivWithin ℝ (e ∘ u p.1) Ω p.2) (atTop ×ˢ 𝓝[Ω] z₀)
      (𝓝 (fderivWithin ℝ (e ∘ w) Ω z₀)) := by
  have hlim := h.tendsto_prod hz₀
  obtain ⟨K, hK, hKΩ, hwK, hev, hu⟩ := h.2 z₀ hz₀
  set φ := chartAt E (w z₀) with hφ
  have hφe : (extChartAt 𝓘(ℝ, E) (w z₀) : X → E) = φ := by simp [hφ, extChartAt]
  have hφs : (extChartAt 𝓘(ℝ, E) (w z₀)).source = φ.source := extChartAt_source _ _
  have hF : ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target :=
    (he.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  -- the chain rule in the chart
  have hchain : ∀ f : V → X, ∀ z ∈ Ω, ContMDiffWithinAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f Ω z →
      f z ∈ φ.source → fderivWithin ℝ (e ∘ f) Ω z =
        (fderiv ℝ (e ∘ φ.symm) (φ (f z))).comp (fderivWithin ℝ (φ ∘ f) Ω z) := by
    intro f z hz hf hfz
    have h1 : e ∘ f =ᶠ[𝓝[Ω] z] (e ∘ φ.symm) ∘ φ ∘ f := by
      filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hfz)]
        with x hx
      simp [φ.left_inv hx]
    have h2 : ContDiffWithinAt ℝ ∞ (φ ∘ f) Ω z :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt (φ.open_source.mem_nhds hfz)
          |>.comp_contMDiffWithinAt z hf)
    rw [h1.fderivWithin_eq (by simp [φ.left_inv hfz])]
    exact fderiv_comp_fderivWithin z ((hF.contDiffAt (φ.open_target.mem_nhds
      (φ.map_source hfz))).differentiableAt (by simp)) (h2.differentiableWithinAt (by simp))
        (hΩ z hz)
  have hw₀ : w z₀ ∈ φ.source := mem_chart_source E (w z₀)
  have h1 : Tendsto (fun p : ℕ × V => fderiv ℝ (e ∘ φ.symm) (φ (u p.1 p.2))) (atTop ×ˢ 𝓝[Ω] z₀)
      (𝓝 (fderiv ℝ (e ∘ φ.symm) (φ (w z₀)))) :=
    ((hF.continuousOn_fderiv_of_isOpen φ.open_target (by simp)).continuousAt
      (φ.open_target.mem_nhds (φ.map_source hw₀))).tendsto.comp
        ((φ.continuousAt hw₀).tendsto.comp hlim)
  have hφw : ContDiffWithinAt ℝ ∞ (φ ∘ w) Ω z₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt (φ.open_source.mem_nhds hw₀)
        |>.comp_contMDiffWithinAt z₀ (h.1 z₀ hz₀))
  have hone : ∀ f : V → E, ∀ z ∈ Ω, continuousMultilinearCurryFin1 ℝ V E
      (iteratedFDerivWithin ℝ 1 f Ω z) = fderivWithin ℝ f Ω z := fun f z hz => by
    ext a
    rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hΩ z hz)]
    rfl
  have h2 : Tendsto (fun p : ℕ × V => fderivWithin ℝ (φ ∘ u p.1) Ω p.2) (atTop ×ˢ 𝓝[Ω] z₀)
      (𝓝 (fderivWithin ℝ (φ ∘ w) Ω z₀)) := by
    refine FloerAnalysis.tendsto_prod_nhdsWithin_of_tendstoUniformlyOn
      (F' := fun n => fderivWithin ℝ (φ ∘ u n) Ω) hK
      (hφw.fderivWithin_right (m := 0) hΩ (by simp) hz₀).continuousWithinAt ?_
    have h3 := hu 1
    rw [hφe] at h3
    exact (((continuousMultilinearCurryFin1 ℝ V E).isometry.uniformContinuous
      |>.comp_tendstoUniformlyOn h3).congr (Eventually.of_forall fun n z hz =>
        hone _ z (hKΩ hz))).congr_right fun z hz => hone _ z (hKΩ hz)
  rw [hchain w z₀ hz₀ (h.1 z₀ hz₀) hw₀]
  refine ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := V) (F := E) (G := W)).continuous.tendsto
    (fderiv ℝ (e ∘ φ.symm) (φ (w z₀)), fderivWithin ℝ (φ ∘ w) Ω z₀) |>.comp
      (h1.prodMk_nhds h2)).congr' ?_
  filter_upwards [hev.prod_mk (show ∀ᶠ z in 𝓝[Ω] z₀, z ∈ K from hK)] with p hp
  have h3 := hp.1 p.2 hp.2
  rw [hφs] at h3
  exact (hchain _ p.2 (hKΩ hp.2) h3.2 h3.1).symm

end Published2.Links.ModuloBubbling
