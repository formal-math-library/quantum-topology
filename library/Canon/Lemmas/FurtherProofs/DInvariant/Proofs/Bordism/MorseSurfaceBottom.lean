import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The bottom of an embedded Morse surface

Let `W` be a two-dimensional bordism from the empty manifold, `f` a Morse function on `W` with
distinct critical values and `Φ : W → ℝ³` a smooth map such that `x ↦ (Φ x, f x)` is an immersion in
`ℝ³ × ℝ`. The critical point `p₀` with the lowest critical value is the strict global minimum of
`f`. In a Morse chart at `p₀` the function is `f p₀ + x ^ 2 + y ^ 2`, so the levels just above `f
p₀` are round circles of the chart; and since the height is critical at `p₀`, the map `Φ` is itself
an immersion at `p₀`, so that a link in the image of a small neighbourhood of `p₀` has a plane
diagram without crossings
(`FurtherProofs.DInvariant.Knot.exists_forall_isDiagramOf_crossings_eq_empty`).

## Main results

* `FurtherProofs.DInvariant.Manifold.isCriticalPoint_of_isLocalMin`: an interior local minimum is
  a critical point. -/

open Set Filter Topology

open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An interior point at which a differentiable real function on a manifold has a local minimum
is a critical point. -/
theorem isCriticalPoint_of_isLocalMin {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hmin : IsLocalMin f x) : IsCriticalPoint I f x := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hd := (mdifferentiableAt_iff f x).1 hf
  rw [writtenInExtChartAt_real] at hd
  rw [isCriticalPoint_iff_fderivWithin]
  refine ⟨hd.1, hd.2, ?_⟩
  rw [fderivWithin_of_mem_nhds hp]
  apply IsLocalMin.fderiv_eq_zero
  have h1 : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    have h := (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
    rwa [nhdsWithin_eq_nhds.2 hp] at h
  filter_upwards [h1.eventually hmin] with z hz
  rw [Function.comp_apply, Function.comp_apply,
    (extChartAt I x).left_inv (mem_extChartAt_source x)]
  exact hz

end FurtherProofs.DInvariant.Manifold
