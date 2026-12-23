/-
Smooth curves of representations.
-/
import Canon.Goldman.RepresentationSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth curves of representations

## Main results

* `Goldman.IsSmoothCurve.contMDiffAt`: every value of a smooth curve is smooth at `0`.
* `Goldman.IsSmoothCurve.of_contMDiff`: a curve with everywhere smooth values is smooth.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {π : Type*} [Group π] {c : 𝕜 → (π →* G)}

/-- Every value of a smooth curve is smooth at the parameter `0`. -/
theorem IsSmoothCurve.contMDiffAt (hc : IsSmoothCurve I c) (γ : π) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => c t γ) 0 := by
  obtain ⟨s, hs, h⟩ := hc
  exact (h γ).contMDiffAt hs

/-- A curve whose values are smooth at every parameter is smooth. -/
theorem IsSmoothCurve.of_contMDiff (h : ∀ γ, ContMDiff 𝓘(𝕜, 𝕜) I ∞ fun t => c t γ) :
    IsSmoothCurve I c :=
  ⟨Set.univ, Filter.univ_mem, fun γ => (h γ).contMDiffOn⟩

end Goldman

end
