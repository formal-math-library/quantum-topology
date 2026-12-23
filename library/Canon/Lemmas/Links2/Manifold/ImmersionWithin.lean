/-
A map within a set is smooth when its composite with an immersion is.
-/
import Mathlib.Geometry.Manifold.Immersion

/-!
# Smoothness within a set, read through an immersion

Mathlib's `ContMDiff.iff_comp_isImmersion` says that a continuous map `f` is smooth as soon as
`φ ∘ f` is smooth for an immersion `φ`.  Here is the same fact for smoothness within a set.

## Main results

* `Published2.contMDiffWithinAt_of_comp_isImmersionAt`
* `Published2.contMDiffOn_of_comp_isImmersion`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace Published2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 E'' H''}
  {M N N' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H' N] [TopologicalSpace N'] [ChartedSpace H'' N'] {n : ℕ∞ω}

/-- A map `f` that is continuous at `x` within a set `s` is of class `Cⁿ` there as soon as its
composite `φ ∘ f` with a map `φ` that is an immersion at `f x` is. -/
theorem contMDiffWithinAt_of_comp_isImmersionAt {f : M → N} {φ : N → N'} {s : Set M} {x : M}
    (hφ : IsImmersionAt J J' n φ (f x)) (hf : ContinuousWithinAt f s x)
    (h : ContMDiffWithinAt I J' n (φ ∘ f) s x) : ContMDiffWithinAt I J n f s x := by
  have hmem : f ⁻¹' hφ.domChart.source ∈ 𝓝[s] x :=
    hf (hφ.domChart.open_source.mem_nhds hφ.mem_domChart_source)
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas hφ.domChart_mem_maximalAtlas
    hφ.mem_domChart_source]
  refine ⟨hf, ?_⟩
  have h1 := ((contMDiffWithinAt_iff_target_of_mem_maximalAtlas (f := φ ∘ f) (x := x)
    hφ.codChart_mem_maximalAtlas hφ.mem_codChart_source).1 h).2
  have h2 : ContMDiff 𝓘(𝕜, E'') 𝓘(𝕜, E') n fun v : E'' => (hφ.equiv.symm v).1 :=
    ((ContinuousLinearMap.fst 𝕜 E' hφ.complement).comp
      (hφ.equiv.symm : E'' →L[𝕜] E' × hφ.complement)).contDiff.contMDiff
  have key : ∀ y ∈ f ⁻¹' hφ.domChart.source,
      (hφ.domChart.extend J ∘ f) y =
        (hφ.equiv.symm ((hφ.codChart.extend J' ∘ φ ∘ f) y)).1 := by
    intro y hy
    have hy' : hφ.domChart.extend J (f y) ∈ (hφ.domChart.extend J).target := by
      rw [hφ.domChart.extend_target_eq_image_source]
      exact ⟨f y, hy, rfl⟩
    have hw := hφ.writtenInCharts hy'
    simp only [Function.comp_apply] at hw ⊢
    rw [hφ.domChart.extend_left_inv hy] at hw
    rw [hw]
    simp
  refine (h2.contMDiffAt.comp_contMDiffWithinAt x h1).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmem] with y hy using key y hy
  · exact key x (by exact hφ.mem_domChart_source)

/-- A map `f` that is continuous on a set `s` is of class `Cⁿ` there as soon as its composite
`φ ∘ f` with an immersion `φ` is. -/
theorem contMDiffOn_of_comp_isImmersion {f : M → N} {φ : N → N'} {s : Set M}
    (hφ : IsImmersion J J' n φ) (hf : ContinuousOn f s) (h : ContMDiffOn I J' n (φ ∘ f) s) :
    ContMDiffOn I J n f s := fun x hx =>
  contMDiffWithinAt_of_comp_isImmersionAt (hφ.isImmersionAt (f x)) (hf x hx) (h x hx)

end Published2
