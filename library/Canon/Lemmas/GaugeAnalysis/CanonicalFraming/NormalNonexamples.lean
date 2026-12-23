/-
Sections along the cylinder of the saddle tube that are no admitted normal sections.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.SaddleCylinder
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Non-examples of normal sections

Along the cylinder over the axis of the saddle tube, with height `log ‖w‖ / 2π`, the plane section
`bump w / ‖w‖` grows like `exp (-2π s)` at the lower end and `bump w |Im w|` has a kink.  Both
vanish up the cylinder and neither is an admitted normal section.

## Main statements

* `GaugeAnalysis.growth_notMem_normalSections`, `GaugeAnalysis.kink_notMem_normalSections`.
-/

open scoped Manifold ContDiff Topology
open Set Filter FarFloer.Taubes FarFloer.Taubes.SaddleCylinder EmbeddedContact Manifold3
open Manifold3.RadialForm (Space3)

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- Over the axis the length of a vector of the plane of the tube is the Euclidean one. -/
theorem metricLength_plane (s : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    metricLength (form s) (str s) ((cyl ()).map (w : OnePoint ℂ)).2
      (planeSection f () (w : OnePoint ℂ)) = ‖f w‖ := by
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  rw [hc, Complex.norm_def, Complex.normSq_apply, metricLength]
  congr 1
  let e : Space3 := !₂[(f w).re, (f w).im, 0]
  show metricForm (form s) (str s) (SaddleTube.axis c) (0, e) (0, e) = _
  simp only [metricForm, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul, contactCovector]
  erw [toCovector_apply, toContraction_apply, (pairing_axis s c e e).1, (pairing_axis s c e e).2.2]
  simp [e]

/-- Far down the cylinder the bump is one. -/
theorem bump_exp {a : ℝ} (ha : 1 ≤ a) : bump (Real.exp (-a) : ℂ) = 1 := by
  rw [bump, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg,
    Real.smoothTransition.one_of_one_le ha]
  rfl

/-- Non-example: growth like one exponential at the lower end. -/
theorem growth_notMem_normalSections (s : ℝ) :
    planeSection (fun w => bump w * ((‖w‖⁻¹ : ℝ) : ℂ)) ∉ normalSections (form s) (str s) cyl := by
  intro h
  obtain ⟨-, -, -, -, -, hg⟩ := h ()
  obtain ⟨C, hC⟩ := hg Real.pi Real.pi_pos
  set n : ℝ := |C| + 1
  have hn : 1 ≤ n := by simp [n]
  set w : ℂ := ((Real.exp (-(2 * Real.pi * n)) : ℝ) : ℂ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hnorm : ‖w‖ = Real.exp (-(2 * Real.pi * n)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hh : ((cyl ()).map (w : OnePoint ℂ)).1 = -n := by
    rw [height, hnorm, Real.log_exp]
    field_simp
  have hb : bump w = 1 := bump_exp (by nlinarith [Real.two_le_pi])
  have h1 := hC _ (mem_interior_iff.2 ⟨w, hw, rfl⟩) (hh.le.trans (by linarith))
  erw [hh, metricLength_plane] at h1
  rw [hb, one_mul, Complex.norm_real, hnorm, ← Real.exp_neg, neg_neg,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 : Real.exp (Real.pi * n) ≤ C := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (Real.pi * n))
    rw [← Real.exp_add]
    refine le_trans (le_of_eq (congrArg Real.exp (by ring))) (h1.trans (le_of_eq ?_))
    congr 2
    ring
  nlinarith [Real.add_one_le_exp (Real.pi * n), le_abs_self C, Real.two_le_pi]

/-- Non-example: a kink across the real axis. -/
theorem kink_notMem_normalSections (s : ℝ) :
    planeSection (fun w => bump w * ((|w.im| : ℝ) : ℂ)) ∉ normalSections (form s) (str s) cyl := by
  intro h
  obtain ⟨-, -, hs, -⟩ := h ()
  set r : ℂ := ((Real.exp (-2) : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hmem : ((r : OnePoint ℂ) : cylinder.Domain) ∈ cylinder.interior :=
    mem_interior_iff.2 ⟨r, hr0, rfl⟩
  have hopen : IsOpen (cylinder.interior) := (Finset.finite_toSet (α := OnePoint ℂ) cylinder.punctures).isClosed.isOpen_compl
  have : IsManifold 𝓘(ℂ) ω cylinder.Domain := Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ => (show cylinder.Domain from (w : OnePoint ℂ))) r := by
    have h0 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (x := (show cylinder.Domain from (r : OnePoint ℂ)))).contMDiffAt
        ((chartAt ℂ (show cylinder.Domain from (r : OnePoint ℂ))).open_target.mem_nhds
          (show r ∈ _ from by trivial))
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show _ = Canon.Models.RiemannSphereOnePoint.chartZero.symm w
    rw [Canon.Models.RiemannSphereOnePoint.chartZero_symm_apply]
  have h1 := (hs.contMDiffAt (hopen.mem_nhds hmem)).comp r hc
  rw [Bundle.contMDiffAt_totalSpace] at h1
  have h2 : ContDiffAt ℝ ∞ (fun v : ℂ => (!₂[(bump v * ((|v.im| : ℝ) : ℂ)).re,
      (bump v * ((|v.im| : ℝ) : ℂ)).im, 0] : Space3)) r := by
    refine contMDiffAt_iff_contDiffAt.1 (h1.2.congr_of_eventuallyEq ?_)
    filter_upwards [h1.1.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with v hv
    show _ = tangentCoordChange (𝓡 3) _ _ _
      (!₂[(bump v * ((|v.im| : ℝ) : ℂ)).re, (bump v * ((|v.im| : ℝ) : ℂ)).im, 0] : Space3)
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hv]
    rfl
  have h3 : DifferentiableAt ℝ (fun t : ℝ => (bump (r + t * Complex.I) *
      ((|(r + t * Complex.I).im| : ℝ) : ℂ)).re) 0 := by
    have h4 : DifferentiableAt ℝ (fun v : ℂ => (bump v * ((|v.im| : ℝ) : ℂ)).re) r := by
      exact (((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff.contDiffAt.comp r
        h2).differentiableAt (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun v => by simp)
    exact DifferentiableAt.comp (0 : ℝ) (g := fun v : ℂ => (bump v * ((|v.im| : ℝ) : ℂ)).re)
      (f := fun t : ℝ => r + t * Complex.I) (by simpa using h4) (by fun_prop)
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq ?_)
  have hlim : Tendsto (fun t : ℝ => ‖r + t * Complex.I‖) (𝓝 0) (𝓝 ‖r‖) := by
    have : Continuous fun t : ℝ => ‖r + t * Complex.I‖ := by fun_prop
    simpa using this.tendsto 0
  have hlt : ‖r‖ < Real.exp (-1) := by
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_exp.2 (by norm_num)
  filter_upwards [hlim.eventually (eventually_lt_nhds hlt),
    hlim.eventually (eventually_gt_nhds (norm_pos_iff.2 hr0))] with t ht ht0
  have hlog : 1 ≤ -Real.log ‖r + t * Complex.I‖ := by
    have := Real.log_le_log ht0 ht.le
    rw [Real.log_exp] at this
    linarith
  rw [bump, Real.smoothTransition.one_of_one_le hlog, Complex.ofReal_one, one_mul,
    Complex.ofReal_re]
  simp [hr, Complex.add_im, Complex.mul_im, -Complex.ofReal_exp]

end GaugeAnalysis

end
