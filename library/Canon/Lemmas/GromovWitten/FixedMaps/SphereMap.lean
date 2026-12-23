/-
Functions with poles as maps to the sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Unique
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Functions with poles as maps to the sphere

## Main results

* `GromovWitten.FixedMaps.mdifferentiable_of_order_neg`: a function with finitely many poles is a
  holomorphic map to the sphere.
-/

open Filter Function OnePoint Set Topology StableMappingClass.Moduli ComplementaryLemmas.Plumbing
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.FixedMaps

/-- **A function with poles is a map to the sphere**, with the value `∞` at the poles. -/
theorem mdifferentiable_of_order_neg {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {f : X → ℂ} {T : X → OnePoint ℂ} {P : Set X} (hP : P.Finite)
    (hf : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (ho : ∀ x ∈ P, RiemannSurface.order f x < 0)
    (hTP : ∀ x ∈ P, T x = ∞) (hT : ∀ x ∉ P, T x = f x) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T := by
  have hd : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) T x := fun x hx => by
    refine ((mdifferentiableAt_atlas_symm chartZero_mem_atlas
      (show f x ∈ chartZero.target by simp [chartZero_target])).comp x
        (hf x hx)).congr_of_eventuallyEq ?_
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hT y hy
  intro x
  by_cases hx : x ∉ P
  · exact hd x hx
  rw [not_not] at hx
  set φ := chartAt ℂ x
  have hφ : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℂ x)
  have h0 : univ \ P ∈ 𝓝[≠] x := nhdsNE_of_nhdsNE_sdiff_finite univ_mem hP.to_subtype
  have hne : ∀ᶠ w in 𝓝[≠] φ x, φ.symm w ∉ P :=
    ((tendsto_chartAt_symm_punctured x).eventually h0).mono fun _ h => h.2
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (T ∘ φ.symm) (φ x) := by
    refine mdifferentiableAt_of_punctured ?_ ?_
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, comp_apply, hφ, hTP x hx]
      have h2 := tendsto_cobounded_of_meromorphicOrderAt_neg (f := f ∘ φ.symm) (ho x hx)
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
      refine (tendsto_coe_infty.comp h2).congr' ?_
      filter_upwards [hne] with w hw
      exact (hT _ hw).symm
    · filter_upwards [hne, mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt
      exact (hd _ hw).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hwt)
  refine (h1.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ x)
    (mem_chart_source ℂ x))).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  exact congrArg T (φ.left_inv hy).symm

end GromovWitten.FixedMaps
