/-
Points near a common zero of functions at which they are all positive.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The positive side

Functions with a common zero that grow along one tangent vector are positive together at some points
close to the zero.

## Main result

* `FurtherTheory.Disorientation.frequently_forall_pos`.
-/

open Set Topology Manifold Filter
open scoped Manifold ContDiff

namespace FurtherTheory.Disorientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Close to an interior point that is a common zero of finitely many functions whose differentials
are positive on one vector there are points at which all the functions are positive. -/
theorem frequently_forall_pos {ι : Type*} [Finite ι] {φ : ι → M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (h0 : ∀ i, φ i x = 0)
    (hd : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) x) {v : E}
    (hv : ∀ i, @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) (φ i) x v)) : ∃ᶠ y in 𝓝 x, ∀ i, 0 < φ i y := by
  let a := extChartAt I x x
  have ha : (extChartAt I x).symm a = x := extChartAt_to_inv x
  have hc : ContinuousAt (fun t : ℝ => (extChartAt I x).symm (a + t • v)) 0 := by
    refine ContinuousAt.comp' ?_ (by fun_prop)
    rw [zero_smul, add_zero]
    exact continuousAt_extChartAt_symm x
  have ht : Tendsto (fun t : ℝ => (extChartAt I x).symm (a + t • v)) (𝓝[>] 0) (𝓝 x) := by
    have h := hc.tendsto
    rw [zero_smul, add_zero, ha] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently (eventually_all.2 fun i => ?_))
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (φ i) x
  have h1 : HasFDerivAt (φ i ∘ (extChartAt I x).symm) D (a + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hd i).hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have h2 : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).tendsto_slope
  filter_upwards [(h3.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).eventually
    (lt_mem_nhds (hv i)), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have h4 : ((φ i ∘ (extChartAt I x).symm) ∘ fun t : ℝ => a + t • v) 0 = 0 := by
    show φ i ((extChartAt I x).symm (a + (0 : ℝ) • v)) = 0
    rw [zero_smul, add_zero, ha, h0]
  rw [slope_def_field, h4, sub_zero, sub_zero] at ht
  exact (div_pos_iff_of_pos_right ht0).1 ht

end FurtherTheory.Disorientation
