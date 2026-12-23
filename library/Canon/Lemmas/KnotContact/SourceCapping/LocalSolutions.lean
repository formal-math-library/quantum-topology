/-
Solutions of the inhomogeneous Cauchy-Riemann equation near a point, and division by a zero.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The Cauchy-Riemann equation near a point

The equation `∂u/∂x + i ∂u/∂y = f` has a smooth solution near every point at which `f` is smooth.
So a smooth function that vanishes at `a` and whose image under the operator is a smooth multiple of
`z - a` is itself a smooth multiple of `z - a`.

## Main results

* `KnotContact.exists_dbar_eq_near`: solutions near a point.
* `KnotContact.exists_eq_sub_mul`: division by `z - a`.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

variable {U : Set ℂ} {a : ℂ} {f u h : ℂ → ℂ}

/-- Near a point of an open set on which the right-hand side is smooth the equation has a smooth
solution. -/
theorem exists_dbar_eq_near (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
      ∀ᶠ z in 𝓝 a, fderiv ℝ v z 1 + I * fderiv ℝ v z I = f z := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU a ha
  let χ : ContDiffBump a := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hχ : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show R / 2 < R; linarith)).trans hRU
  have hs : ContDiff ℝ ∞ fun z => (χ z : ℂ) * f z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contDiff.contDiffAt).mul
        (hf.contDiffAt (hU.mem_nhds (hχ hz)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hc : HasCompactSupport fun z => (χ z : ℂ) * f z :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  obtain ⟨v, hv, hvf, -⟩ := FloerAnalysis.exists_dbar_eq hs hc
  refine ⟨v, hv, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with z hz
  rw [hvf, hz]
  simp

/-- **Division** of a smooth function by a simple zero. -/
theorem exists_eq_sub_mul (hU : IsOpen U) (ha : a ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hh : ContDiffOn ℝ ∞ h U)
    (huh : ∀ z ∈ U, fderiv ℝ u z 1 + I * fderiv ℝ u z I = (z - a) * h z) (h0 : u a = 0) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v U ∧ ∀ z ∈ U, u z = (z - a) * v z := by
  obtain ⟨w, hw, hwh⟩ := exists_dbar_eq_near hU ha hh
  obtain ⟨R, hR, hRU⟩ := Metric.eventually_nhds_iff_ball.1 (hwh.and (hU.mem_nhds ha))
  set g : ℂ → ℂ := fun z => u z - (z - a) * w z
  -- the difference from a solution near the point is holomorphic there
  have hg : DifferentiableOn ℂ g (Metric.ball a R) := fun z hz => by
    have hu' := ((hu.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hRU z hz).2)).hasFDerivAt
    have hz' : HasFDerivAt (fun z : ℂ => z - a) (.id ℝ ℂ) z := (hasFDerivAt_id z).sub_const a
    have hw' := (hw.differentiable (by simp) z).hasFDerivAt
    have hd : HasFDerivAt g _ z := hu'.sub (hz'.mul hw')
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, ?_⟩).differentiableWithinAt
    have e1 := huh z (hRU z hz).2
    have e2 := (hRU z hz).1
    rw [hd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination (-I) * (e1 - (z - a) * e2) +
      (fderiv ℝ u z I - (z - a) * fderiv ℝ w z I) * Complex.I_mul_I
  have hds : DifferentiableOn ℂ (dslope g a) (Metric.ball a R) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds a hR)).2 hg
  have hga : g a = 0 := by simp [g, h0]
  refine ⟨fun z => if z = a then w a + dslope g a a else u z / (z - a), fun z hz => ?_,
    fun z hz => ?_⟩
  · rcases eq_or_ne z a with rfl | hza
    · have h2 : ContDiffAt ℂ ∞ (dslope g z) z :=
        (hds.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds z hR)
      have h1 : ContDiffAt ℝ ∞ (fun y => w y + dslope g z y) z :=
        hw.contDiffAt.add (h2.restrict_scalars ℝ)
      refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [Metric.ball_mem_nhds z hR] with y hy
      split_ifs with hyz
      · rw [hyz]
      · rw [dslope_of_ne _ hyz, slope_def_field, hga, sub_zero,
          div_eq_iff (sub_ne_zero.2 hyz), add_mul, div_mul_cancel₀ _ (sub_ne_zero.2 hyz)]
        ring
    · have h1 : ContDiffAt ℝ ∞ (fun y => u y * (y - a)⁻¹) z :=
        (hu.contDiffAt (hU.mem_nhds hz)).mul
          ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hza))
      refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [isOpen_ne.mem_nhds hza] with y hy
      exact if_neg hy
  · rcases eq_or_ne z a with rfl | hza
    · simp [h0]
    · simp only [if_neg hza, mul_div_cancel₀ _ (sub_ne_zero.2 hza)]

end KnotContact

end
