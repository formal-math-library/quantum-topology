/-
Functions of time and place that are smooth in every chart.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness in time and space

## Main statements

* `Published3.contMDiffOn_time_iff`: a function of time and place is smooth on the product of a set
  of times and the manifold if and only if it is smooth in every chart.
-/

namespace Published3

open Set Topology
open scoped Manifold ContDiff

/-- A function of time and place is smooth if and only if it is smooth in every chart. -/
theorem contMDiffOn_time_iff {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : Set ℝ} {u : ℝ → M → F} :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ) ↔
      ∀ φ ∈ atlas E M, ContDiffOn ℝ ∞ (fun p : ℝ × E => u p.1 (φ.symm p.2)) (J ×ˢ φ.target) := by
  constructor
  · intro h φ hφ
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × E => (p.1, φ.symm p.2)) (J ×ˢ φ.target) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hφ)).comp contDiff_snd.contMDiff.contMDiffOn
          fun p hp => hp.2)
    exact contMDiffOn_iff_contDiffOn.1 (h.comp h1 fun p hp => ⟨hp.1, mem_univ _⟩)
  · rintro h ⟨t, x⟩ ⟨ht, -⟩
    have hφ := chart_mem_atlas E x
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × M => (p.1, chartAt E x p.2)) (J ×ˢ (chartAt E x).source) :=
      contMDiffOn_fst.prodMk_space ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hφ)).comp contMDiffOn_snd fun p hp => hp.2)
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun p : ℝ × M => u p.1 p.2)
        (J ×ˢ (chartAt E x).source) :=
      ((h _ hφ).contMDiffOn.comp h2 fun p hp => ⟨hp.1, (chartAt E x).map_source hp.2⟩).congr
        fun p hp => congrArg (u p.1) ((chartAt E x).left_inv hp.2).symm
    refine (h3 (t, x) ⟨ht, mem_chart_source E x⟩).mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod self_mem_nhdsWithin (chart_source_mem_nhds E x)

end Published3
