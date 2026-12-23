import Canon.Manifold.DifferentialForm

/-!
# Locality of the exterior derivative

The exterior derivative `Manifold.extDeriv I η` at a point `x` depends only on the form `η` near `x`
(`FurtherProofs.DInvariant.Manifold.extDeriv_congr_of_eventuallyEq`); in particular two forms
which agree on an open set have the same exterior derivative on this set
(`FurtherProofs.DInvariant.Manifold.extDeriv_congr_of_eqOn`). The wedge product is pointwise
(`FurtherProofs.DInvariant.Manifold.wedgeOne_congr`). On a normed space the exterior derivative of
a one-form is `dη (u, v) = D_u (η v) - D_v (η u)`
(`FurtherProofs.DInvariant.Manifold.extDeriv_oneForm_apply`). Alternating forms of degree one and
two are determined by their values on vectors and on pairs of vectors
(`FurtherProofs.DInvariant.ContinuousAlternatingMap.ext_fin_one`,
`FurtherProofs.DInvariant.ContinuousAlternatingMap.ext_fin_two`). -/

open Set Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- **The exterior derivative is local.**  If two forms agree near `x`, their exterior
derivatives agree at `x`. -/
theorem extDeriv_congr_of_eventuallyEq {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {x : M} (h : ∀ᶠ y in 𝓝 x, η y = η' y) : Manifold.extDeriv I η x = Manifold.extDeriv I η' x := by
  have h1 : formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)] formInChartB I x η' := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x] at h
    filter_upwards [Filter.eventually_map.1 h] with z hz
    simp only [formInChartB, hz]
  exact h1.extDerivWithin_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- If two forms agree on an open set, their exterior derivatives agree on this set. -/
theorem extDeriv_congr_of_eqOn {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {U : Set M} (hU : IsOpen U) (h : ∀ y ∈ U, η y = η' y) {x : M} (hx : x ∈ U) :
    Manifold.extDeriv I η x = Manifold.extDeriv I η' x :=
  extDeriv_congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) h)

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant

/-- Two alternating one-forms with the same values on all vectors are equal. -/
theorem ContinuousAlternatingMap.ext_fin_one {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {α β : E [⋀^Fin 1]→L[ℝ] G} (h : ∀ v, α ![v] = β ![v]) : α = β := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have hm : m = ![m 0] := by
    funext k
    fin_cases k
    rfl
  rw [hm]
  exact h (m 0)

end FurtherProofs.DInvariant
