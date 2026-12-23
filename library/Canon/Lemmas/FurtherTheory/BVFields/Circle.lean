/-
The invariant measure of the circle as a smooth positive density.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The length measure of the circle

The image of Lebesgue measure on an interval of length `2π` under `t ↦ exp (i t)` is invariant
under rotations and, in every stereographic chart, has the absolute derivative of the angle as
its density, so it is a smooth positive density on a manifold with more than one chart.

## Main results

* `FurtherTheory.BV.isSmoothPositiveDensity_circleLength`
* `FurtherTheory.BV.map_mul_circleLength`
-/

open scoped Manifold ContDiff Topology Real
open MeasureTheory Set

noncomputable section

namespace FurtherTheory.BV

attribute [local instance] finrank_real_complex_fact'

variable [MeasurableSpace Circle]

/-- Arc length on the circle. -/
def circleLength : Measure Circle :=
  Measure.map Circle.exp (volume.restrict (Ioc 0 (2 * π)))

variable [BorelSpace Circle]

/-- Any interval of length `2π` gives the same measure. -/
theorem circleLength_eq_map (c : ℝ) :
    circleLength = Measure.map Circle.exp (volume.restrict (Ioc c (c + 2 * π))) := by
  ext s hs
  have hm : Measurable Circle.exp := Circle.exp.continuous.measurable
  rw [circleLength, Measure.map_apply hm hs, Measure.map_apply hm hs,
    Measure.restrict_apply (hm hs), Measure.restrict_apply (hm hs)]
  have h := (isAddFundamentalDomain_Ioc Real.two_pi_pos 0).measure_set_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos c) (hm hs) fun g => ?_
  · simpa using h
  · obtain ⟨g, k, rfl⟩ := g
    ext t
    have hk : Circle.exp (k • (2 * π)) = 1 := Circle.exp_eq_one.2 ⟨k, zsmul_eq_mul _ _⟩
    show Circle.exp (k • (2 * π) + t) ∈ s ↔ Circle.exp t ∈ s
    rw [Circle.exp_add, hk, one_mul]

/-- Rotations keep arc length. -/
theorem map_mul_circleLength (u : Circle) :
    Measure.map (fun z => u * z) circleLength = circleLength := by
  obtain ⟨c, rfl⟩ := Circle.exp_surjective u
  have hm : Measurable Circle.exp := Circle.exp.continuous.measurable
  conv_rhs => rw [circleLength_eq_map c]
  rw [circleLength, Measure.map_map (continuous_const_mul _).measurable hm,
    show (fun z => Circle.exp c * z) ∘ Circle.exp = Circle.exp ∘ fun t => c + t from
      funext fun t => (Circle.exp_add c t).symm,
    ← Measure.map_map hm (measurable_const_add c)]
  congr 1
  have h := (measurePreserving_add_left (volume : Measure ℝ) c).restrict_preimage
    (measurableSet_Ioc (a := c) (b := c + 2 * π))
  simpa using h.map_eq

/-- The angle of a point of the circle seen from `x₀`, in `(arg x₀ - π, arg x₀ + π)` off the
antipode. -/
def angleFrom (x₀ z : Circle) : ℝ :=
  Complex.arg x₀ + Complex.arg (z / x₀ : Circle)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- The angle inverts the exponential. -/
theorem exp_angleFrom (x₀ z : Circle) : Circle.exp (angleFrom x₀ z) = z := by
  rw [angleFrom, Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
  exact mul_div_cancel x₀ z

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- The angle of an exponential near the angle of `x₀`. -/
theorem angleFrom_exp (x₀ : Circle) {t : ℝ} (h₁ : Complex.arg x₀ - π < t)
    (h₂ : t ≤ Complex.arg x₀ + π) : angleFrom x₀ (Circle.exp t) = t := by
  have e : Circle.exp t / x₀ = Circle.exp (t - Complex.arg x₀) := by
    conv_lhs => rw [← Circle.exp_arg x₀]
    rw [Circle.exp_sub, Circle.exp_arg]
  rw [angleFrom, e, Circle.arg_exp (by linarith) (by linarith)]
  ring

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- The source of the chart at `x₀` is the complement of the antipode. -/
theorem extChartAt_circle_source (x₀ : Circle) :
    (extChartAt (𝓡 1) x₀).source = {z : Circle | (z : ℂ) ≠ -(x₀ : ℂ)} := by
  rw [extChartAt_source]
  have h := stereographic'_source (n := 1) (E := ℂ) (show Metric.sphere (0 : ℂ) 1 from -x₀)
  exact h.trans (Set.ext fun z => not_congr Subtype.ext_iff)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- The chart at `x₀` takes every value. -/
theorem extChartAt_circle_target (x₀ : Circle) : (extChartAt (𝓡 1) x₀).target = univ := by
  rw [extChartAt_target]
  have h : (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).target = univ :=
    stereographic'_target (n := 1) (E := ℂ) (show Metric.sphere (0 : ℂ) 1 from -x₀)
  simp [h]

omit [MeasurableSpace Circle] [BorelSpace Circle] in
/-- Off the antipode the quotient by `x₀` avoids the cut of the argument. -/
theorem div_mem_slitPlane {x₀ z : Circle} (hz : (z : ℂ) ≠ -(x₀ : ℂ)) :
    ((z / x₀ : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hz ?_, (z / x₀).coe_ne_zero⟩
  have h1 := congrArg (fun w : Circle => (w : ℂ)) (Circle.exp_arg (z / x₀))
  simp only [Circle.coe_exp, h, Complex.exp_pi_mul_I] at h1
  rw [Circle.coe_div] at h1
  have := x₀.coe_ne_zero
  field_simp at h1
  exact h1.symm

/-- **Arc length is a smooth positive density on the circle.** -/
theorem isSmoothPositiveDensity_circleLength :
    BVTheory.IsSmoothPositiveDensity 1 circleLength := by
  intro x₀
  set φ := extChartAt (𝓡 1) x₀ with hφ
  set c := Complex.arg (x₀ : ℂ) with hc
  have hT : φ.target = univ := extChartAt_circle_target x₀
  have hS : φ.source = {z : Circle | (z : ℂ) ≠ -(x₀ : ℂ)} := extChartAt_circle_source x₀
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) ∞ φ.symm :=
    contMDiffOn_univ.1 (hT ▸ contMDiffOn_extChartAt_symm x₀)
  have hψS : ∀ z, φ.symm z ∈ φ.source := fun z => φ.map_target (hT ▸ mem_univ z)
  let θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z => EuclideanSpace.single 0 (angleFrom x₀ (φ.symm z))
  have hθ : ContDiff ℝ ∞ θ := by
    refine contDiff_euclidean.2 fun i => ?_
    have hq : ContDiff ℝ ∞ fun z => ((φ.symm z / x₀ : Circle) : ℂ) := by
      simp only [Circle.coe_div]
      exact (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hψ)).div_const _
    have harg : ContDiff ℝ ∞ fun z => Complex.arg ((φ.symm z / x₀ : Circle) : ℂ) := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      have hs := div_mem_slitPlane (hS.subset (hψS z))
      simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
        Complex.imCLM.contDiff.contDiffAt.comp z
          ((((Complex.contDiffAt_log hs).restrict_scalars ℝ)).comp z hq.contDiffAt)
    simpa [θ, angleFrom, Subsingleton.elim i 0] using contDiff_const.add harg
  let J : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ∈ Ioo (c - π) (c + π)}
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w => φ (Circle.exp (w 0))
  have hθψ : ∀ z, Circle.exp (θ z 0) = φ.symm z := fun z => by
    simp [θ, exp_angleFrom]
  have hgθ : ∀ z, g (θ z) = z := fun z => by
    show φ (Circle.exp (θ z 0)) = z
    rw [hθψ, φ.right_inv (hT ▸ mem_univ z)]
  have hexp : ∀ t ∈ Ioo (c - π) (c + π), Circle.exp t ∈ φ.source := fun t ht => by
    rw [hS]
    intro h
    have e : Circle.exp t = Circle.exp (c + π) := Subtype.ext (by
      rw [h, Circle.exp_add, Circle.coe_mul, hc, Circle.exp_arg, Circle.coe_exp,
        Complex.exp_pi_mul_I, mul_neg_one])
    have ht' := angleFrom_exp x₀ ht.1 ht.2.le
    rw [e, angleFrom_exp x₀ (by linarith [Real.pi_pos]) le_rfl] at ht'
    linarith [ht.2]
  have himage : range θ = J := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, rfl⟩
      have hlt : Complex.arg ((φ.symm z / x₀ : Circle) : ℂ) < π :=
        lt_of_le_of_ne (Complex.arg_le_pi _)
          (Complex.mem_slitPlane_iff_arg.1 (div_mem_slitPlane (hS.subset (hψS z)))).1
      have hgt := Complex.neg_pi_lt_arg ((φ.symm z / x₀ : Circle) : ℂ)
      simp only [J, θ, mem_ofPred_eq, mem_Ioo, angleFrom, PiLp.single_apply, if_pos, hc]
      constructor <;> linarith
    · refine ⟨g w, ?_⟩
      show EuclideanSpace.single 0 (angleFrom x₀ (φ.symm (φ (Circle.exp (w 0))))) = w
      rw [φ.left_inv (hexp _ hw), angleFrom_exp x₀ hw.1 hw.2.le]
      ext i
      simp [Subsingleton.elim i 0]
  have hJ : IsOpen J := isOpen_Ioo.preimage (by fun_prop)
  let D : EuclideanSpace ℝ (Fin 1) → ℝ := fun z => (fderiv ℝ θ z).det
  have hD : ∀ z, D z ≠ 0 := fun z => by
    have hgs : ContDiffAt ℝ ∞ g (θ z) := by
      refine contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_extChartAt (x := x₀)).contMDiffAt
        ((chartAt _ x₀).open_source.mem_nhds ?_)).comp (θ z)
          (contMDiff_circleExp.comp (contDiff_euclidean.1 contDiff_id 0).contMDiff).contMDiffAt)
      rw [← extChartAt_source (𝓡 1)]
      exact hexp _ (himage.subset ⟨z, rfl⟩)
    have hid : (fderiv ℝ g (θ z)).comp (fderiv ℝ θ z) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp z (hgs.differentiableAt (by simp)) (hθ.differentiable (by simp) z),
        show g ∘ θ = id from funext hgθ, fderiv_id]
    intro h0
    have := congrArg (fun L => LinearMap.det (L : _ →L[ℝ] _).toLinearMap) hid
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    rw [show LinearMap.det (fderiv ℝ θ z).toLinearMap = 0 from h0, mul_zero] at this
    exact zero_ne_one this
  have hDs : ContDiff ℝ ∞ D := by
    have e : D = fun z => fderiv ℝ θ z (EuclideanSpace.single 0 1) 0 := funext fun z => by
      show LinearMap.det (fderiv ℝ θ z).toLinearMap = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_fin_one]
      simp [LinearMap.toMatrix_apply]
    rw [e]
    exact contDiff_euclidean.1 ((hθ.fderiv_right (by simp)).clm_apply contDiff_const) 0
  refine ⟨fun z => |D z|, ?_, fun z _ => abs_pos.2 (hD z), ?_⟩
  · exact fun z _ => ((contDiffAt_norm (E := ℝ) ℝ (hD z)).comp z hDs.contDiffAt).contDiffWithinAt
  · have hm : Measurable Circle.exp := Circle.exp.continuous.measurable
    have h0m : Measurable fun w : EuclideanSpace ℝ (Fin 1) => w 0 := by fun_prop
    have h1 : Measure.map θ ((volume.restrict univ).withDensity fun z => ENNReal.ofReal |D z|) =
        volume.restrict J := by
      rw [← himage, ← image_univ]
      exact map_withDensity_abs_det_fderiv_eq_addHaar volume nullMeasurableSet_univ
        (fun z _ => (hθ.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
        fun a _ b _ hab => by rw [← hgθ a, hab, hgθ]
    have h2 : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 1) => w 0) volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
    have h3 : φ.symm = Circle.exp ∘ (fun w : EuclideanSpace ℝ (Fin 1) => w 0) ∘ θ :=
      funext fun z => (hθψ z).symm
    rw [hT, h3, ← Measure.map_map hm (h0m.comp hθ.continuous.measurable),
      ← Measure.map_map h0m hθ.continuous.measurable, h1]
    rw [show J = (fun w : EuclideanSpace ℝ (Fin 1) => w 0) ⁻¹' Ioo (c - π) (c + π) from rfl,
      (h2.restrict_preimage measurableSet_Ioo).map_eq, circleLength_eq_map (c - π),
      Measure.restrict_map hm (isOpen_extChartAt_source x₀).measurableSet,
      Measure.restrict_restrict (hm (isOpen_extChartAt_source x₀).measurableSet)]
    congr 1
    refine Measure.restrict_congr_set (Filter.eventuallyEq_set.2 ?_)
    have hne : ∀ᵐ t : ℝ, t ≠ c + π := Measure.ae_ne volume _
    filter_upwards [hne] with t ht
    rw [mem_inter_iff, mem_preimage, show c - π + 2 * π = c + π by ring]
    exact ⟨fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 ht⟩,
      fun h => ⟨hexp t h, h.1, h.2.le⟩⟩

end FurtherTheory.BV
