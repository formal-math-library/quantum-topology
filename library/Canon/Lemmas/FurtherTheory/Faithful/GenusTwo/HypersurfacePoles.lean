/-
Holomorphic functions off a hypersurface that are derivatives of continuous functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.MeanValue
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Functions without poles

A holomorphic function off a hypersurface that is the sum of a continuous function and of first
derivatives of a continuous function has no poles: it is the mean over balls with a smooth weight,
and integration by parts shows that it grows more slowly than the inverse of the distance to the
hypersurface.

## Main results

* `FurtherTheory.Faithful.exists_mul_norm_le_of_fderiv`: the growth near the hypersurface.
* `FurtherTheory.Faithful.exists_squarefree_isHomogeneous`: a squarefree equation.
* `FurtherTheory.Faithful.exists_isHomogeneous_of_fderiv`: a homogeneous function of this kind is a
  polynomial.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

/-- A smooth function with support in the unit ball that is invariant under the circle. -/
def circularBump (w : Fin m → ℂ) : ℝ := Real.smoothTransition (1 - 2 * ∑ i, ‖w i‖ ^ 2)

theorem contDiff_circularBump : ContDiff ℝ ∞ (circularBump (m := m)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i))))

theorem circularBump_smul {a : ℂ} (ha : ‖a‖ = 1) (w : Fin m → ℂ) :
    circularBump (a • w) = circularBump w := by
  simp [circularBump, ha]

/-- The support of the function. -/
theorem tsupport_circularBump_subset : tsupport (circularBump (m := m)) ⊆ ball 0 1 := by
  have hc : IsClosed {w : Fin m → ℂ | ∑ i, ‖w i‖ ^ 2 ≤ 1 / 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine (closure_minimal (fun w hw => ?_) hc).trans fun w hw => ?_
  · by_contra h
    refine hw (Real.smoothTransition.zero_of_nonpos ?_)
    rw [mem_ofPred_eq, not_le] at h
    linarith
  · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro i
    have h : ‖w i‖ ^ 2 ≤ 1 / 2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖w i‖) (Finset.mem_univ i)).trans hw
    nlinarith [norm_nonneg (w i)]

theorem hasCompactSupport_circularBump : HasCompactSupport (circularBump (m := m)) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_circularBump_subset.trans ball_subset_closedBall)

theorem integral_circularBump_pos : 0 < ∫ w : Fin m → ℂ, circularBump w := by
  refine contDiff_circularBump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hasCompactSupport_circularBump (fun w => Real.smoothTransition.nonneg _) (x := 0) ?_
  simp [circularBump]

/-- The product of a continuous function with support in the unit ball and a function that is
continuous on the unit ball is integrable. -/
theorem integrable_mul_of_continuousOn {φ h : (Fin m → ℂ) → ℂ} (hφ : Continuous φ)
    (hs : Function.support φ ⊆ closedBall 0 1) (hh : ContinuousOn h (closedBall 0 1)) :
    Integrable fun w => φ w * h w := by
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => hs fun h0 => hw ?_).1
    ((hφ.continuousOn.mul hh).integrableOn_compact (isCompact_closedBall 0 1))
  simp [h0]

/-- The **mean value property** with a weight that is invariant under the circle. -/
theorem integral_circularBump_mul {h : (Fin m → ℂ) → ℂ}
    (hh : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, DifferentiableAt ℂ h w) :
    ∫ w, (circularBump w : ℂ) * h w = (∫ w : Fin m → ℂ, circularBump w : ℝ) * h 0 := by
  have hs : Function.support (circularBump (m := m)) ⊆ closedBall 0 1 :=
    (subset_tsupport _).trans (tsupport_circularBump_subset.trans ball_subset_closedBall)
  have hb : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ∀ a : ℂ, ‖a‖ ≤ 1 → a • w ∈ closedBall 0 1 := by
    intro w hw a ha
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul]
    exact mul_le_one₀ ha (norm_nonneg w) hw
  -- the mean over the circle through a point
  have h1 : ∀ w : Fin m → ℂ, ∫ θ in (0)..2 * π, (circularBump w : ℂ) * h (circleMap 0 1 θ • w) =
      circularBump w * (2 * π * h 0) := fun w => by
    rw [intervalIntegral.integral_const_mul]
    by_cases hw : circularBump w = 0
    · simp [hw]
    have hw1 := hs hw
    have hd : DifferentiableOn ℂ (fun a : ℂ => h (a • w)) (closedBall 0 1) := fun a ha =>
      ((hh _ (hb w hw1 a (by simpa using ha))).comp a (by fun_prop)).differentiableWithinAt
    have hc : DiffContOnCl ℂ (fun a : ℂ => h (a • w)) (ball 0 |1|) :=
      hd.diffContOnCl_ball (by simp)
    have h2 := hc.circleAverage
    rw [Real.circleAverage_def, zero_smul, inv_smul_eq_iff₀ (by positivity)] at h2
    rw [h2, Complex.real_smul]
    push_cast
    ring
  -- the integral does not change under rotations
  have h2 : ∀ θ : ℝ, ∫ w : Fin m → ℂ, (circularBump w : ℂ) * h (circleMap 0 1 θ • w) =
      ∫ w, (circularBump w : ℂ) * h w := fun θ => by
    have ha : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h3 := (measurePreserving_smul_of_norm_eq_one (volume : Measure (Fin m → ℂ)) ha)
    have hemb : MeasurableEmbedding fun w : Fin m → ℂ => circleMap 0 1 θ • w :=
      (Homeomorph.smulOfNeZero (circleMap 0 1 θ) (norm_ne_zero_iff.1 (by simp))).measurableEmbedding
    have h4 := h3.integral_comp hemb fun w => (circularBump w : ℂ) * h w
    simpa only [circularBump_smul ha] using h4
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (w : Fin m → ℂ) =>
      (circularBump w : ℂ) * h (circleMap 0 1 θ • w))
      ((volume.restrict (uIoc 0 (2 * π))).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (Fin m → ℂ))), Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry fun (θ : ℝ) (w : Fin m → ℂ) =>
        (circularBump w : ℂ) * h (circleMap 0 1 θ • w)) (uIcc 0 (2 * π) ×ˢ closedBall 0 1) := by
      refine ContinuousOn.mul (Continuous.continuousOn ?_) ?_
      · exact Complex.continuous_ofReal.comp (contDiff_circularBump.continuous.comp continuous_snd)
      · refine ContinuousOn.comp (t := closedBall 0 1) (fun w hw =>
          (hh w hw).continuousAt.continuousWithinAt) (Continuous.continuousOn (by fun_prop))
            fun p hp => hb _ hp.2 _ (by simp)
    have hK : IsCompact (uIcc 0 (2 * π) ×ˢ closedBall (0 : Fin m → ℂ) 1) :=
      isCompact_uIcc.prod (isCompact_closedBall 0 1)
    refine IntegrableOn.of_forall_sdiff_eq_zero ((hc.integrableOn_compact hK).mono_set
      (prod_mono_left uIoc_subset_uIcc)) (measurableSet_uIoc.prod MeasurableSet.univ) fun p hp => ?_
    have h0 : circularBump p.2 = 0 := by
      by_contra h0
      exact hp.2 ⟨hp.1.1, hs h0⟩
    simp [Function.uncurry, h0]
  have h3 := intervalIntegral_integral_swap hint
  simp only [h2, h1] at h3
  rw [intervalIntegral.integral_const, integral_mul_const, integral_complex_ofReal, sub_zero,
    Complex.real_smul] at h3
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast at h3
  exact mul_left_cancel₀ hπ (h3.trans (by ring))

/-- The integral of a product over the unit ball. -/
theorem norm_integral_mul_le {φ h : (Fin m → ℂ) → ℂ} (hs : Function.support φ ⊆ closedBall 0 1)
    {A B : ℝ} (hφ : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ‖φ w‖ ≤ A)
    (hh : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ‖h w‖ ≤ B) :
    ‖∫ w, φ w * h w‖ ≤ A * B * volume.real (closedBall (0 : Fin m → ℂ) 1) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 1) fun w hw => by
    rw [Function.notMem_support.1 fun h => hw (hs h), zero_mul]]
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall 0 1).measure_lt_top
    fun w hw => ?_
  rw [norm_mul]
  exact mul_le_mul (hφ w hw) (hh w hw) (norm_nonneg _) ((norm_nonneg _).trans (hφ w hw))

/-- Integration by parts against a smooth function with support in the unit ball. -/
theorem integral_circularBump_mul_fderiv {q U : (Fin m → ℂ) → ℂ} (hq : ContDiff ℝ ∞ q)
    (hU : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 1 U w) (v : Fin m → ℂ) :
    ∫ w, (circularBump w * q w) * fderiv ℝ U w v =
      -∫ w, fderiv ℝ (fun w => circularBump w * q w) w v * U w := by
  have hf : ContDiff ℝ ∞ fun w : Fin m → ℂ => (circularBump w : ℂ) * q w :=
    (Complex.ofRealCLM.contDiff.comp contDiff_circularBump).mul hq
  have hs : tsupport (fun w : Fin m → ℂ => (circularBump w : ℂ) * q w) ⊆ closedBall 0 1 := by
    refine (closure_mono fun w hw => ?_).trans
      (tsupport_circularBump_subset.trans ball_subset_closedBall)
    exact fun h => hw (by simp [h])
  have hc := fun w hw => (hU w hw).continuousAt.continuousWithinAt (s := closedBall 0 1)
  have hf' : Continuous fun w => fderiv ℝ (fun w => (circularBump w : ℂ) * q w) w v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun w => (circularBump w : ℂ) * q w) (g := U) ?_ ?_ ?_
    (fun w _ => hf.differentiable (by simp) w) fun w hw => (hU w (hs hw)).differentiableAt (by simp)
  · refine integrable_mul_of_continuousOn hf' (fun w hw => ?_) hc
    exact hs (support_fderiv_subset ℝ fun h => hw (by simp [h]))
  · refine integrable_mul_of_continuousOn hf.continuous ((subset_tsupport _).trans hs)
      fun w hw => ?_
    exact (((hU w hw).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  · exact integrable_mul_of_continuousOn hf.continuous ((subset_tsupport _).trans hs) hc

section Ball

variable {ι : Type*} [Fintype ι] {v : ι → Fin m → ℂ} {p : ι → (Fin m → ℂ) → ℂ}
  {u : (Fin m → ℂ) → ℝ} {f g : (Fin m → ℂ) → ℂ}

/-- The value of a holomorphic function that is the sum of a function and of derivatives of another
function, at the centre of a ball. -/
theorem integral_circularBump_eq {z : Fin m → ℂ} {r : ℝ} (hr : 0 < r)
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hf : ∀ y ∈ closedBall z r, DifferentiableAt ℂ f y)
    (hu : ∀ y ∈ closedBall z r, ContDiffAt ℝ 1 u y) (hg : ContinuousOn g (closedBall z r))
    (h : ∀ y ∈ closedBall z r, f y = g y + ∑ j, p j y * (fderiv ℝ u y (v j) : ℝ)) :
    r * ((∫ w : Fin m → ℂ, circularBump w : ℝ) * f z) =
      r * (∫ w : Fin m → ℂ, circularBump w * g (z + r • w)) -
        ∑ j, ∫ w : Fin m → ℂ, fderiv ℝ (fun w => circularBump w * p j (z + r • w)) w (v j) *
          ((u (z + r • w) - u z : ℝ) : ℂ) := by
  have hb : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, z + r • w ∈ closedBall z r := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw
  have hs : Function.support (fun w : Fin m → ℂ => (circularBump w : ℂ)) ⊆ closedBall 0 1 :=
    fun w hw => ball_subset_closedBall (tsupport_circularBump_subset (subset_tsupport _ fun h =>
      hw (by simp [h])))
  have hφ : Continuous fun w : Fin m → ℂ => (circularBump w : ℂ) :=
    Complex.continuous_ofReal.comp contDiff_circularBump.continuous
  have hA : ContDiff ℝ ∞ fun w : Fin m → ℂ => z + r • w :=
    contDiff_const.add (contDiff_const_smul r)
  have h1 := integral_circularBump_mul (h := fun w => f (z + r • w)) fun w hw =>
    (hf _ (hb w hw)).comp w (by fun_prop)
  rw [smul_zero, add_zero] at h1
  let U : (Fin m → ℂ) → ℂ := fun w => ((u (z + r • w) - u z : ℝ) : ℂ)
  have hU : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ContDiffAt ℝ 1 U w := fun w hw =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp w
      (((hu _ (hb w hw)).comp w (hA.contDiffAt.of_le (by simp))).sub contDiffAt_const)
  have hU' : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, ∀ v, fderiv ℝ U w v =
      r * (fderiv ℝ u (z + r • w) v : ℝ) := fun w hw v => by
    have h1 : HasFDerivAt (fun w : Fin m → ℂ => z + r • w) (r • ContinuousLinearMap.id ℝ _) w :=
      ((hasFDerivAt_id w).const_smul r).const_add z
    have h2 := (((hu _ (hb w hw)).differentiableAt (by simp)).hasFDerivAt.comp w h1).sub_const (u z)
    have h3 := congrArg (fun L => L v) (Complex.ofRealCLM.hasFDerivAt.comp w h2).fderiv
    refine Eq.trans h3 ?_
    simp
  have h2 := fun j => integral_circularBump_mul_fderiv ((hp j).comp hA) hU (v j)
  have h3 : r * ∫ w : Fin m → ℂ, (circularBump w : ℂ) * f (z + r • w) =
      r * (∫ w : Fin m → ℂ, (circularBump w : ℂ) * g (z + r • w)) +
        ∑ j, ∫ w, (circularBump w * p j (z + r • w)) * fderiv ℝ U w (v j) := by
    have hi : ∀ j, Integrable fun w : Fin m → ℂ => (circularBump w : ℂ) * (p j (z + r • w) *
        fderiv ℝ U w (v j)) := fun j => integrable_mul_of_continuousOn hφ hs fun w hw =>
      (((hp j).continuous.comp hA.continuous).continuousAt.mul (((hU w hw).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply continuousAt_const)).continuousWithinAt
    have hig : Integrable fun w : Fin m → ℂ => (circularBump w : ℂ) * g (z + r • w) :=
      integrable_mul_of_continuousOn hφ hs (hg.comp hA.continuous.continuousOn hb)
    simp only [mul_assoc]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_finsetSum _ fun j _ => hi j,
      ← integral_add (hig.const_mul _) (integrable_finsetSum _ fun j _ => hi j)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : (circularBump w : ℂ) = 0
    · simp [hw]
    · have hw' := hs hw
      simp only [h _ (hb w hw'), hU' w hw', ← Finset.mul_sum]
      have e : ∑ j, p j (z + r • w) * (r * (fderiv ℝ u (z + r • w) (v j) : ℂ)) =
          r * ∑ j, p j (z + r • w) * (fderiv ℝ u (z + r • w) (v j) : ℂ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      ring
  rw [← h1, h3, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => h2 j)

/-- A holomorphic function that is the sum of a continuous function and of derivatives of a
continuous function grows more slowly than the inverse of the distance to the boundary. -/
theorem exists_mul_norm_le_of_fderiv {z₀ : Fin m → ℂ} {O : Set (Fin m → ℂ)}
    (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hf : ∀ y ∈ O, DifferentiableAt ℂ f y)
    (hu : ∀ y ∈ O, ContDiffAt ℝ 1 u y)
    (h : ∀ y ∈ O, f y = g y + ∑ j, p j y * (fderiv ℝ u y (v j) : ℝ)) (hu₀ : ContinuousAt u z₀)
    (hg₀ : ∀ᶠ y in 𝓝 z₀, ContinuousAt g y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z r, ‖z - z₀‖ < δ → 0 < r → r < δ → closedBall z r ⊆ O → r * ‖f z‖ ≤ ε := by
  set c := ∫ w : Fin m → ℂ, circularBump w with hc
  have hc0 : 0 < c := integral_circularBump_pos
  set V := volume.real (closedBall (0 : Fin m → ℂ) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the derivatives of the weights
  let D : ι → ((Fin m → ℂ) × ℝ) × (Fin m → ℂ) → ℂ := fun j x =>
    fderiv ℝ (fun w => (circularBump w : ℂ) * p j (x.1.1 + x.1.2 • w)) x.2 (v j)
  have hD : ∀ j, Continuous (D j) := fun j => by
    have h1 : ContDiff ℝ ∞ fun y : (((Fin m → ℂ) × ℝ) × (Fin m → ℂ)) × (Fin m → ℂ) =>
        (circularBump y.2 : ℂ) * p j (y.1.1.1 + y.1.1.2 • y.2) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_circularBump.comp contDiff_snd)).mul
        ((hp j).comp (by fun_prop))
    exact (ContDiff.fderiv (m := ∞) (n := 0) (f := fun (x : ((Fin m → ℂ) × ℝ) × (Fin m → ℂ)) w =>
      (circularBump w : ℂ) * p j (x.1.1 + x.1.2 • w)) h1 contDiff_snd
        (by simp)).continuous.clm_apply continuous_const
  obtain ⟨B, hB⟩ := (((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod
    (isCompact_closedBall (0 : Fin m → ℂ) 1)).exists_bound_of_continuousOn
      (f := fun x => ∑ j, ‖D j x‖) (continuous_finsetSum _ fun j _ => (hD j).norm).continuousOn
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set M := ‖g z₀‖ + 1
  have hM : 0 < M := by positivity
  set η := c * ε / (4 * (N * |B| * V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hg₀.and
    (hg₀.self_of_nhds.norm.eventually (gt_mem_nhds (lt_add_one ‖g z₀‖)))).and
      (hu₀.eventually (Metric.ball_mem_nhds _ hη0)))
  refine ⟨min (min (ρ / 2) 1) (c * ε / (2 * (M * V + 1))), by positivity,
    fun z r hz hr hrδ hO => ?_⟩
  simp only [lt_min_iff] at hz hrδ
  have hzr : ∀ y ∈ closedBall z r, y ∈ ball z₀ ρ := fun y hy => by
    rw [mem_closedBall_iff_norm] at hy
    rw [mem_ball_iff_norm]
    have := norm_add_le (y - z) (z - z₀)
    rw [sub_add_sub_cancel] at this
    linarith [hz.1.1, hrδ.1.1]
  have key := integral_circularBump_eq (f := f) (g := g) (u := u) (v := v) hr hp
    (fun y hy => hf y (hO hy)) (fun y hy => hu y (hO hy))
    (fun y hy => (hball y (hzr y hy)).1.1.continuousWithinAt) fun y hy => h y (hO hy)
  have hb : ∀ w ∈ closedBall (0 : Fin m → ℂ) 1, z + r • w ∈ closedBall z r := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw
  have hs : Function.support (fun w : Fin m → ℂ => (circularBump w : ℂ)) ⊆ closedBall 0 1 :=
    fun w hw => ball_subset_closedBall (tsupport_circularBump_subset (subset_tsupport _ fun h =>
      hw (by simp [h])))
  have h1 : ‖∫ w : Fin m → ℂ, (circularBump w : ℂ) * g (z + r • w)‖ ≤ 1 * M * V := by
    refine norm_integral_mul_le hs (fun w _ => ?_) fun w hw => (hball _ (hzr _ (hb w hw))).1.2.le
    rw [Complex.norm_real, circularBump, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h2 : ∀ j, ‖∫ w : Fin m → ℂ, fderiv ℝ (fun w => (circularBump w : ℂ) * p j (z + r • w)) w
      (v j) * ((u (z + r • w) - u z : ℝ) : ℂ)‖ ≤ |B| * (2 * η) * V := fun j => by
    refine norm_integral_mul_le (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
    · refine closure_minimal hs isClosed_closedBall ?_
      refine (tsupport_mul_subset_left (f := fun w : Fin m → ℂ => (circularBump w : ℂ))
        (g := fun w => p j (z + r • w))) (support_fderiv_subset ℝ fun h => hw (by simp [h]))
    · have hx := hB ((z, r), w) ⟨⟨mem_closedBall_iff_norm.2 (hz.1.2.le), hr.le, hrδ.1.2.le⟩, hw⟩
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)] at hx
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (D j ((z, r), w)))
        (Finset.mem_univ j)).trans (hx.trans (le_abs_self B))
    · have h4 := (hball _ (hzr _ (hb w hw))).2
      have h5 := (hball _ (hzr z (mem_closedBall_self hr.le))).2
      rw [Complex.norm_real, ← dist_eq_norm, two_mul]
      exact (dist_triangle_right _ _ (u z₀)).trans (add_le_add h4.le h5.le)
  have h3 : r * (c * ‖f z‖) ≤ r * (1 * M * V) + N * (|B| * (2 * η) * V) := by
    have h4 := congrArg norm key
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hc0.le] at h4
    rw [h4]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left h1 hr.le
    · refine (norm_sum_le_of_le _ fun j _ => h2 j).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h4 : N * (|B| * (2 * η) * V) ≤ c * ε / 2 := by
    have h : η * (4 * (N * |B| * V + 1)) = c * ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h5 : r * (1 * M * V) ≤ c * ε / 2 := by
    have h := (lt_div_iff₀ (by positivity)).1 hrδ.2
    nlinarith
  have h6 : c * (r * ‖f z‖) ≤ c * ε := by linarith
  exact le_of_mul_le_mul_left h6 hc0

end Ball

/-- The product of a function that grows more slowly than the inverse of the distance to a closed
set with a smooth function that vanishes on this set is continuous at its points. -/
theorem continuousAt_mul_of_mul_norm_le {z₀ : Fin m → ℂ} {S : Set (Fin m → ℂ)} (hS : IsClosed S)
    (hz₀ : z₀ ∈ S) {f : (Fin m → ℂ) → ℂ} (h : ∀ ε > 0, ∃ δ > 0, ∀ z r, ‖z - z₀‖ < δ → 0 < r →
      r < δ → closedBall z r ⊆ Sᶜ → r * ‖f z‖ ≤ ε) {Q : (Fin m → ℂ) → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (hQS : ∀ y ∈ S, Q y = 0) : ContinuousAt (fun y => Q y * f y) z₀ := by
  obtain ⟨K, t, ht, hK⟩ := 
    ((hQ.contDiffAt (x := z₀)).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hr⟩ := h (ε / (4 * (K + 1))) (by positivity)
  refine ⟨min δ (ρ / 2), by positivity, fun {z} hz => ?_⟩
  rw [hQS z₀ hz₀, zero_mul, dist_zero_right]
  by_cases hzS : z ∈ S
  · rw [hQS z hzS, zero_mul, norm_zero]
    exact hε
  obtain ⟨s, hs, hsz⟩ := hS.exists_infDist_eq_dist ⟨z₀, hz₀⟩ z
  have hD : 0 < infDist z S := (hS.notMem_iff_infDist_pos ⟨z₀, hz₀⟩).1 hzS
  have hD' : infDist z S ≤ dist z z₀ := infDist_le_dist_of_mem hz₀
  have hz' := lt_min_iff.1 hz
  have h1 := hr z (infDist z S / 2) (by rw [← dist_eq_norm]; exact hz'.1) (by positivity)
    (by linarith) fun y hy hyS => by
      have := infDist_le_dist_of_mem (x := z) hyS
      rw [mem_closedBall, dist_comm] at hy
      linarith
  have h2 := hK.dist_le_mul z (hball (by rw [mem_ball]; linarith)) s (hball (by
    have := dist_triangle_left s z₀ z
    rw [mem_ball]
    linarith))
  rw [hQS s hs, dist_zero_right, ← hsz] at h2
  have h3 : infDist z S / 2 * ‖f z‖ * (4 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
  have h4 : 0 ≤ infDist z S * ‖f z‖ := by positivity
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (f z))]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- A homogeneous polynomial has a squarefree homogeneous divisor with the same zeros. -/
theorem exists_squarefree_isHomogeneous {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0) {l : ℕ}
    (hRl : R.IsHomogeneous l) : ∃ (Q : MvPolynomial (Fin m) ℂ) (e : ℕ), Q.IsHomogeneous e ∧
      Squarefree Q ∧ ∀ z, MvPolynomial.eval z Q = 0 ↔ MvPolynomial.eval z R = 0 := by
  obtain ⟨Q, N, hQ, hQR, hRQ⟩ := exists_squarefree_dvd_pow_of_ne_zero hR
  have hQ0 : Q ≠ 0 := fun h => hR (zero_dvd_iff.1 (h ▸ hQR))
  have hrad : (Ideal.span {R}).radical = Ideal.span {Q} := by
    refine le_antisymm ?_ ?_
    · rw [(isRadical_iff_span_singleton.1 hQ.isRadical).radical_le_iff]
      exact Ideal.span_singleton_le_span_singleton.2 hQR
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ⟨N, Ideal.mem_span_singleton.2 hRQ⟩
  have hhom := (Ideal.homogeneous_span (MvPolynomial.homogeneousSubmodule (Fin m) ℂ) {R}
    (by rintro _ rfl; exact ⟨l, hRl⟩)).radical
  rw [hrad] at hhom
  obtain ⟨i, hi⟩ : ∃ i, MvPolynomial.homogeneousComponent i Q ≠ 0 := by
    by_contra! h
    refine hQ0 ?_
    rw [← MvPolynomial.sum_homogeneousComponent Q]
    exact Finset.sum_eq_zero fun i _ => h i
  obtain ⟨T, hT⟩ := Ideal.mem_span_singleton.1 (MvPolynomial.homogeneousComponent_mem_of_mem hhom
    (Ideal.mem_span_singleton_self Q) i)
  have hT0 : T ≠ 0 := fun h => hi (by rw [hT, h, mul_zero])
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hQ0 hT0
  rw [← hT, (MvPolynomial.homogeneousComponent_isHomogeneous i Q).totalDegree hi] at hdeg
  have hle : i ≤ Q.totalDegree := by
    by_contra h
    exact hi (MvPolynomial.homogeneousComponent_eq_zero _ _ (not_le.1 h))
  obtain ⟨c, hc⟩ : ∃ c, T = MvPolynomial.C c :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hc0 : c ≠ 0 := fun h => hT0 (by rw [hc, h, map_zero])
  refine ⟨Q, i, ?_, hQ, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h : Q = MvPolynomial.C c⁻¹ * MvPolynomial.homogeneousComponent i Q := by
      rw [hT, hc, mul_comm, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]
    rw [h]
    exact (MvPolynomial.homogeneousComponent_isHomogeneous i Q).C_mul _
  · obtain ⟨A, hA⟩ := hQR
    rw [hA, map_mul, h, zero_mul]
  · obtain ⟨A, hA⟩ := hRQ
    have := congrArg (MvPolynomial.eval z) hA
    rw [map_pow, map_mul, h, zero_mul] at this
    exact not_not.1 fun h0 => pow_ne_zero N h0 this

/-- A polynomial that vanishes at the zeros of a squarefree polynomial is a multiple of it. -/
theorem dvd_of_squarefree {Q P : MvPolynomial (Fin m) ℂ} (hQ : Squarefree Q)
    (h : ∀ z, MvPolynomial.eval z Q = 0 → MvPolynomial.eval z P = 0) : Q ∣ P := by
  rw [← Ideal.mem_span_singleton, ← (isRadical_iff_span_singleton.1 hQ.isRadical).radical,
    ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro z hz
  exact h z (hz Q (Ideal.mem_span_singleton_self Q))

/-- **Holomorphic functions without poles.**  A homogeneous function that is holomorphic off a
hypersurface and the sum of a continuous function and of derivatives of a continuous function is a
polynomial. -/
theorem exists_isHomogeneous_of_fderiv {k l : ℕ} {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0)
    (hRl : R.IsHomogeneous l) {u : (Fin m → ℂ) → ℝ} (hu : ContinuousOn u {0}ᶜ)
    (hu' : ∀ z, MvPolynomial.eval z R ≠ 0 → ContDiffAt ℝ 1 u z) {ι : Type*} [Fintype ι]
    {v : ι → Fin m → ℂ} {p : ι → MvPolynomial (Fin m) ℂ} {f g : (Fin m → ℂ) → ℂ}
    (hg : ContinuousOn g {0}ᶜ) (hf : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ f z)
    (hfg : ∀ z, MvPolynomial.eval z R ≠ 0 →
      f z = g z + ∑ j, MvPolynomial.eval z (p j) * (fderiv ℝ u z (v j) : ℝ))
    (hfk : ∀ a : ℂ, a ≠ 0 → ∀ z, f (a • z) = a ^ k * f z) :
    ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k ∧
      ∀ z, MvPolynomial.eval z R ≠ 0 → f z = MvPolynomial.eval z P := by
  obtain ⟨Q, e, hQe, hQ, hQR⟩ := exists_squarefree_isHomogeneous hR hRl
  have hd : ∀ P : MvPolynomial (Fin m) ℂ, ContDiff ℂ ∞ fun z => MvPolynomial.eval z P := fun P =>
    contDiff_iff_contDiffAt.2 fun z => (AnalyticOnNhd.eval_mvPolynomial P z trivial).contDiffAt
  have hsm := fun P => (hd P).restrict_scalars ℝ
  let G : (Fin m → ℂ) → ℂ := fun z => MvPolynomial.eval z Q * f z
  have hGa : ∀ a : ℂ, a ≠ 0 → ∀ z, G (a • z) = a ^ (e + k) * G z := fun a ha z => by
    simp only [G, hfk a ha, eval_smul_of_isHomogeneous hQe, pow_add]
    ring
  have h0 : ∀ z : Fin m → ℂ, z ≠ 0 → {0}ᶜ ∈ 𝓝 z := fun z hz => isOpen_compl_singleton.mem_nhds hz
  have hG' : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ G z := fun z hz =>
    ((hd Q).differentiable (by simp) z).mul (hf z hz)
  have hG1 : ∀ z ≠ 0, ContinuousAt G z := fun z hz => by
    by_cases hzR : MvPolynomial.eval z R = 0
    · exact continuousAt_mul_of_mul_norm_le (S := {z | MvPolynomial.eval z R = 0})
        (isClosed_eq (hsm R).continuous continuous_const) hzR
        (fun ε hε => exists_mul_norm_le_of_fderiv (O := {z | MvPolynomial.eval z R = 0}ᶜ)
          (fun j => hsm (p j)) hf hu' hfg (hu.continuousAt (h0 z hz))
          (Filter.mem_of_superset (h0 z hz) fun y hy => hg.continuousAt (h0 y hy)) hε)
        (hsm Q) fun y hy => (hQR y).2 hy
    · exact (hG' z hzR).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).exists_bound_of_continuousOn (f := G)
    fun z hz => (hG1 z fun h => by simp [h] at hz).continuousWithinAt
  have hGC : ∀ z ≠ 0, ‖G z‖ ≤ |C| * ‖z‖ ^ (e + k) := fun z hz => by
    have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have h1 := hGa ‖z‖ hz' ((‖z‖ : ℂ)⁻¹ • z)
    rw [smul_inv_smul₀ hz'] at h1
    rw [h1, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    refine mul_le_mul_of_nonneg_right ((hC _ ?_).trans (le_abs_self C)) (by positivity)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hG : Continuous G := continuous_iff_continuousAt.2 fun z => by
    rcases ne_or_eq z 0 with hz | rfl
    · exact hG1 z hz
    by_cases hR0 : MvPolynomial.eval 0 R = 0
    · have hG0 : G 0 = 0 := mul_eq_zero_of_left ((hQR 0).2 hR0) _
      have he : e ≠ 0 := by
        rintro rfl
        refine hQ.ne_zero (MvPolynomial.funext fun z => ?_)
        have h := eval_smul_of_isHomogeneous hQe 0 z
        rw [zero_smul, (hQR 0).2 hR0, pow_zero, one_mul] at h
        rw [← h, map_zero]
      have hlim : Tendsto (fun z : Fin m → ℂ => |C| * ‖z‖ ^ (e + k)) (𝓝 0) (𝓝 0) := by
        have : Continuous fun z : Fin m → ℂ => |C| * ‖z‖ ^ (e + k) := by fun_prop
        simpa [he] using this.tendsto 0
      rw [ContinuousAt, hG0]
      refine squeeze_zero_norm (fun z => ?_) hlim
      rcases eq_or_ne z 0 with rfl | hz
      · rw [hG0, norm_zero]
        positivity
      · exact hGC z hz
    · exact (hG' 0 hR0).continuousAt
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_growth hG hR hG' (k := e + k) (C := |C| + ‖G 0‖) <| by
    intro z
    have h1 : 1 ≤ (1 + ‖z‖) ^ (e + k) := one_le_pow₀ (by simp)
    rcases eq_or_ne z 0 with rfl | hz
    · nlinarith [norm_nonneg (G 0), abs_nonneg C]
    · have h2 : ‖z‖ ^ (e + k) ≤ (1 + ‖z‖) ^ (e + k) := by gcongr; simp
      nlinarith [norm_nonneg (G 0), abs_nonneg C, hGC z hz]
  obtain ⟨T, hT⟩ := dvd_of_squarefree hQ (P := P) fun z hz => by
    rw [← hP]
    simp [G, hz]
  have hfT : ∀ z, MvPolynomial.eval z R ≠ 0 → f z = MvPolynomial.eval z T := fun z hz => by
    have h := hP z
    rw [hT, map_mul] at h
    exact mul_left_cancel₀ (mt (hQR z).1 hz) h
  obtain ⟨P', hP', h⟩ := exists_isHomogeneous_of_eval (f := fun z => MvPolynomial.eval z T) (k := k)
    (fun a z => by
      have h1 : ∀ a : ℂ, a ≠ 0 → MvPolynomial.eval (a • z) T = a ^ k * MvPolynomial.eval z T :=
        fun a ha => congrFun (Continuous.ext_on (dense_eval_ne_zero hR)
          ((hsm T).continuous.comp (continuous_const_smul a))
          (continuous_const.mul (hsm T).continuous) fun y hy => by
            have hy' : MvPolynomial.eval (a • y) R ≠ 0 := by
              rw [eval_smul_of_isHomogeneous hRl]
              exact mul_ne_zero (pow_ne_zero l ha) hy
            exact (hfT _ hy').symm.trans ((hfk a ha y).trans (congrArg _ (hfT _ hy)))) z
      exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
        ((hsm T).continuous.comp (continuous_id.smul continuous_const))
        ((continuous_pow k).mul continuous_const) h1) a) fun _ => rfl
  exact ⟨P', hP', fun z hz => (hfT z hz).trans (h z)⟩

end FurtherTheory.Faithful
