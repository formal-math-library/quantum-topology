/-
Averages of a function along a compactly supported smooth flow.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averages along a flow

The integral of a smooth function over a fixed piece of each orbit of a smooth flow is smooth when
the flow fixes the points outside a compact set of interior points, and its derivative along the
flow is the difference of the values at the two ends of the piece.

## Main results

* `HQFTExterior.contMDiff_flowIntegral`: smoothness.
* `HQFTExterior.hasDerivAt_flowIntegral`: the derivative along the flow.
-/

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

noncomputable section

namespace HQFTExterior

/-- The integral of a smooth function over a piece of each orbit of a smooth flow with compact
support in the interior is smooth. -/
theorem contMDiff_flowIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {θ : ℝ → M → M} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => θ p.1 p.2)
    {K : Set M} (hK : IsCompact K) (hKint : ∀ x ∈ K, I.IsInteriorPoint x)
    (hfix : ∀ t x, x ∉ K → θ t x = x) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) (a b : ℝ) :
    ContMDiff I 𝓘(ℝ) ∞ fun q => ∫ s in a..b, g (θ s q) := by
  intro q₀
  by_cases hq : q₀ ∈ K
  · set e := extChartAt I q₀
    set U := interior e.target
    have hU : IsOpen U := isOpen_interior
    have hq₀ : e q₀ ∈ U := ModelWithCorners.isInteriorPoint_iff.1 (hKint q₀ hq)
    have hF : ContDiffOn ℝ ∞ (fun p : E × ℝ => g (θ p.2 (e.symm p.1))) (U ×ˢ univ) := by
      have hs : ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun p : E × ℝ => e.symm p.1) (U ×ˢ univ) :=
        ((contMDiffOn_extChartAt_symm q₀).mono interior_subset).comp
          (contDiff_fst.contMDiff.contMDiffOn) fun p hp => hp.1
      exact (hg.comp_contMDiffOn (hθ.comp_contMDiffOn
        ((contDiff_snd.contMDiff.contMDiffOn).prodMk hs))).contDiffOn
    have hint := ParametricInterval.contDiffOn_integral (a := a) (b := b) hU hF
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ ((fun y => ∫ s in a..b, g (θ s (e.symm y))) ∘ e) q₀ :=
      (hint.contMDiffOn.contMDiffAt (hU.mem_nhds hq₀)).comp q₀
        (contMDiffAt_extChartAt' (I := I) (mem_chart_source H q₀))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) q₀] with q hq'
    simp only [Function.comp_apply, e.left_inv hq']
  · refine (((contDiff_const (c := b - a)).mul contDiff_id).contMDiff.contMDiffAt.comp q₀
      (hg q₀)).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with q hq'
    simp [hfix _ q hq']

/-- Along the flow the integral over a piece of orbit changes by the values at the two ends. -/
theorem hasDerivAt_flowIntegral {M : Type*} [TopologicalSpace M] {θ : ℝ → M → M}
    (hθ : Continuous fun p : ℝ × M => θ p.1 p.2) (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x))
    {g : M → ℝ} (hg : Continuous g) (a b : ℝ) (q : M) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in a..b, g (θ s (θ r q)))
      (g (θ (b + t) q) - g (θ (a + t) q)) t := by
  set G : ℝ → ℝ := fun s => g (θ s q)
  have hG : Continuous G := hg.comp (hθ.comp (continuous_id.prodMk continuous_const))
  have hd : ∀ c r, HasDerivAt (fun r => ∫ s in (0 : ℝ)..c + r, G s) (G (c + r)) r := fun c r =>
    ((hG.integral_hasStrictDerivAt 0 (c + r)).hasDerivAt.comp r
      ((hasDerivAt_id r).const_add c)).congr_deriv (mul_one _)
  have heq : (fun r => ∫ s in a..b, g (θ s (θ r q))) =
      fun r => (∫ s in (0 : ℝ)..b + r, G s) - ∫ s in (0 : ℝ)..a + r, G s := by
    funext r
    rw [intervalIntegral.integral_interval_sub_left (hG.intervalIntegrable _ _)
      (hG.intervalIntegrable _ _), ← intervalIntegral.integral_comp_add_right]
    simp [G, hadd]
  rw [heq]
  exact (hd b t).sub (hd a t)

end HQFTExterior
