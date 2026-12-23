/-
Maps with injective differential are injective nearby.
-/
import Canon.Lemmas.Analysis.ImmersionOpen
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Immersions into a vector space are locally injective

A continuously differentiable map of a manifold without boundary into a vector space whose
differential at a point is injective separates the points near that point.

## Main results

* `Knot.AlexanderOne.Chain.eventually_eq_of_injective_mfderiv`
-/

open scoped Manifold Topology
open Set Function Filter

namespace Knot.AlexanderOne.Chain

variable {E H F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two points near a point with injective differential have different images. -/
theorem eventually_eq_of_injective_mfderiv {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f x) (h : Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∀ᶠ p : M × M in 𝓝 (x, x), f p.1 = f p.2 → p.1 = p.2 := by
  obtain ⟨-, hd⟩ := contMDiffAt_iff.1 hf
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, CompTriple.comp_eq,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hd
  have hm : mfderiv I 𝓘(ℝ, F) f x = fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ, chartAt_self_eq]
    rfl
  rw [hm] at h
  have key := ImmersionOpen.eventually_eq_of_injective_fderiv
    (K := fun (_ : ℝ) y => (f ∘ (extChartAt I x).symm) y) (p₀ := 0) (q := extChartAt I x x)
    (hd.comp (f := fun p : ℝ × E => p.2) _ contDiffAt_snd) h
  have hfst : Tendsto (fun p : M × M => p.1) (𝓝 (x, x)) (𝓝 x) := continuous_fst.tendsto' _ _ rfl
  have hsnd : Tendsto (fun p : M × M => p.2) (𝓝 (x, x)) (𝓝 x) := continuous_snd.tendsto' _ _ rfl
  have hc : Tendsto (fun p : M × M => ((0 : ℝ), extChartAt I x p.1, extChartAt I x p.2))
      (𝓝 (x, x)) (𝓝 ((0 : ℝ), extChartAt I x x, extChartAt I x x)) :=
    tendsto_const_nhds.prodMk_nhds (((continuousAt_extChartAt x).tendsto.comp hfst).prodMk_nhds
      ((continuousAt_extChartAt x).tendsto.comp hsnd))
  have hsrc : ∀ᶠ p : M × M in 𝓝 (x, x),
      p.1 ∈ (extChartAt I x).source ∧ p.2 ∈ (extChartAt I x).source :=
    Filter.Eventually.and (hfst.eventually_mem (extChartAt_source_mem_nhds x))
      (hsnd.eventually_mem (extChartAt_source_mem_nhds x))
  filter_upwards [hc.eventually key, hsrc] with p hp ⟨h1, h2⟩ he
  refine (extChartAt I x).injOn h1 h2 (hp ?_)
  simp only [Function.comp_apply, (extChartAt I x).left_inv h1, (extChartAt I x).left_inv h2, he]

end Knot.AlexanderOne.Chain
