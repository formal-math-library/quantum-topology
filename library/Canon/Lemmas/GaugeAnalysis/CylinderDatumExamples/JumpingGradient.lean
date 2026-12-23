/-
Two solid tori that agree on the base disc alone give a function without a gradient.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.TorusIntegral
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# A gradient that jumps across the base disc

The solid tori of a cylinder function agree near the base disc.  Here are two that agree on it and
leave it in different directions: the linking torus, and the same torus moved along its axis by
minus the last coordinate.  At a connection with a quarter turn about one axis around the circles of
the first and about another around those of the second, the mean of the trace of the product of the
two rotations has no gradient.  A 1-form that only the first torus sees meets the two rotations in
one order just behind the base disc and in the other order just before it, so the gradient would
have to be `W` on one side of the disc and `-W` on the other, where `W` is positive.

## Main results

* `GaugeAnalysis.CylinderExamples.exists_tori_without_gradient`.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel GradientExamples

/-- The 1-form `ν` is the gradient at `B` of the function `f` of connections: it gives the
derivatives in the directions of all 1-forms with support over a compact set. -/
def IsGradientOf (f : FrameOneForm (smoothAtlas 3) → ℝ) (B ν : FrameOneForm (smoothAtlas 3)) :
    Prop :=
  trivialBundle.IsOneForm ν ∧ ∀ (i : (smoothAtlas 3).Index) (K : Set (Coord 3)), IsCompact K →
    (∀ x ∈ K, (smoothAtlas 3).IsRegularPoint i x) → InjOn ((smoothAtlas 3).chart i) K →
      ∀ b, trivialBundle.IsOneForm b →
        (∀ j y, y ∈ (smoothAtlas 3).domain j →
          (smoothAtlas 3).chart j y ∉ (smoothAtlas 3).chart i '' K → b j y = 0) →
        HasDerivAt (fun s : ℝ => f (B + s • b))
          (∫ x in K, Perturbation.innerDensity flatMetric i ν b x) 0

namespace JumpingGradient

/-! ### The sheared torus -/

/-- The shear of space along the first axis by minus the last coordinate. -/
def shear : Coord 3 →L[ℝ] Coord 3 :=
  ContinuousLinearMap.id ℝ (Coord 3) - (EuclideanSpace.proj 2).smulRight (pt 1 0 0)

/-- The shear in coordinates. -/
theorem shear_pt (a b c : ℝ) : shear (pt a b c) = pt (a - c) b c :=
  coord_ext fun k => by fin_cases k <;> simp [shear, pt]

/-- The shear is injective. -/
theorem injective_shear : Function.Injective shear :=
  (injective_iff_map_eq_zero shear).2 fun x hx => by
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = pt a b c :=
      ⟨x 0, x 1, x 2, coord_ext fun k => by fin_cases k <;> rfl⟩
    rw [shear_pt] at hx
    have h0 := congrArg (fun z : Coord 3 => z 0) hx
    have h1 := congrArg (fun z : Coord 3 => z 1) hx
    have h2 := congrArg (fun z : Coord 3 => z 2) hx
    simp at h0 h1 h2
    refine coord_ext fun k => ?_
    fin_cases k <;> simp <;> linarith

/-! ### Rotations about the other axes -/

/-- The rotation of the axes, the first to the second. -/
def turnAxes : End3 := ofMatrix !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The rotation of the axes, the second to the first. -/
def turnAxesBack : End3 := ofMatrix !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The two are inverse to each other. -/
theorem turnAxesBack_mul_turnAxes : turnAxesBack * turnAxes = 1 ∧ turnAxes * turnAxesBack = 1 := by
  constructor <;> refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_ <;>
    fin_cases k <;> simp [mul_apply_eq_comp, turnAxes, turnAxesBack, ofMatrix_apply,
      Fin.sum_univ_three]

/-- The adjoint is the inverse. -/
theorem star_turnAxes : star turnAxes = turnAxesBack ∧ star turnAxesBack = turnAxes := by
  constructor <;> rw [turnAxes, turnAxesBack, ofMatrix, ofMatrix, ← map_star] <;> congr 1 <;>
    ext a b <;> fin_cases a <;> fin_cases b <;> simp

/-- The rotation about the second axis. -/
def rotation₁ (t : ℝ) : End3 := turnAxes * rotation t * turnAxesBack

/-- The rotation about the third axis. -/
def rotation₂ (t : ℝ) : End3 := turnAxesBack * rotation t * turnAxes

/-- The generator of the rotations about the second axis. -/
def generator₁ : End3 := turnAxes * generator * turnAxesBack

/-- The generator of the rotations about the third axis. -/
def generator₂ : End3 := turnAxesBack * generator * turnAxes

/-- The rotations about the second axis move by their generator. -/
theorem hasDerivAt_rotation₁ (t : ℝ) : HasDerivAt rotation₁ (generator₁ * rotation₁ t) t := by
  refine (((hasDerivAt_rotation t).const_mul turnAxes).mul_const turnAxesBack).congr_deriv ?_
  have h : turnAxesBack * (turnAxes * (rotation t * turnAxesBack)) = rotation t * turnAxesBack := by
    rw [← mul_assoc turnAxesBack, turnAxesBack_mul_turnAxes.1, one_mul]
  simp only [generator₁, rotation₁, mul_assoc, h]

/-- The rotations about the third axis move by their generator. -/
theorem hasDerivAt_rotation₂ (t : ℝ) : HasDerivAt rotation₂ (generator₂ * rotation₂ t) t := by
  refine (((hasDerivAt_rotation t).const_mul turnAxesBack).mul_const turnAxes).congr_deriv ?_
  have h : turnAxes * (turnAxesBack * (rotation t * turnAxes)) = rotation t * turnAxes := by
    rw [← mul_assoc turnAxes, turnAxesBack_mul_turnAxes.2, one_mul]
  simp only [generator₂, rotation₂, mul_assoc, h]

/-- No turn is the identity. -/
theorem rotations_zero : rotation₁ 0 = 1 ∧ rotation₂ 0 = 1 := by
  simp [rotation₁, rotation₂, rotation_zero, turnAxesBack_mul_turnAxes]

/-- The generators are skew. -/
theorem star_generators : star generator₁ = -generator₁ ∧ star generator₂ = -generator₂ := by
  have h (a b : End3) : a * (-generator * b) = -(a * (generator * b)) :=
    ContinuousLinearMap.ext fun v => map_neg a _
  simp [generator₁, generator₂, star_mul, star_turnAxes, star_generator, mul_assoc, h]

/-- **The order of the rotations counts**: between two quarter turns about the other axes a turn
about the first axis changes the trace by the sine of its angle, before both by minus the sine. -/
theorem traceFun_quarter_turns (θ : ℝ) :
    traceFun (rotation₂ (-(Real.pi / 2)) * (rotation θ * rotation₁ (Real.pi / 2))) = Real.sin θ ∧
      traceFun (rotation₂ (-(Real.pi / 2)) * (rotation₁ (Real.pi / 2) * rotation θ)) =
        -Real.sin θ := by
  constructor <;> rw [traceFun_eq] <;> simp [Fin.sum_univ_three, rotation₁, rotation₂, turnAxes,
    turnAxesBack, rotation, ofMatrix_apply, mul_apply_eq_comp]

/-! ### The connection -/

/-- A smooth skew 1-form on space is a 1-form of the trivial bundle. -/
theorem isOneForm_of_contDiff {a : Coord 3 → Fin 3 → End3}
    (ha : ∀ μ, ContDiff ℝ ∞ fun x => a x μ) (hs : ∀ x μ, star (a x μ) = -a x μ) :
    trivialBundle.IsOneForm fun _ => a := by
  refine ⟨fun _ μ => (ha μ).contDiffOn, fun _ x hx => absurd (mem_univ x) hx, fun _ => hs, ?_⟩
  intro i j U ψ hl x hx _ μ
  obtain ⟨e, he⟩ := smoothAtlas_lift hl hx
  have hj : jacobian ψ x = 1 := by
    rw [← jacobian_id x]
    ext k l
    simp [jacobian, e.fderiv_eq]
  fin_cases μ <;> simp [hj, he, trivialBundle, Matrix.one_apply, zero_smul_end]

/-- The step from `0` to `1` between the heights `-1 / 2` and `1 / 2`. -/
def step (s : ℝ) : ℝ := Real.smoothTransition (s + 1 / 2)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

/-- The slope of the step vanishes from height `1 / 2` on, up and down. -/
theorem deriv_step_eq_zero {s : ℝ} (hs : 1 / 2 < |s|) : deriv step s = 0 := by
  rcases lt_abs.1 hs with h | h
  · refine ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hr])
  · refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds (show s < -(1 / 2) by linarith)] with r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hr])

/-- A weight behind the axis: the slope of the step in the last coordinate, where the second is
negative. -/
def farWeight (x : Coord 3) : ℝ := deriv step (x 2) * Real.smoothTransition (-2 * x 1)

/-- The weight is smooth. -/
theorem contDiff_farWeight : ContDiff ℝ ∞ farWeight := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hd : ContDiff ℝ ∞ (deriv step) := (contDiff_infty_iff_deriv.1 contDiff_step).2
  exact (hd.comp (hk 2)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hk 1)))

/-- The connection: the circles of the linking torus see the second axis only, those of the
sheared torus the third. -/
def twoTurns : FrameOneForm (smoothAtlas 3) := fun _ x μ =>
  (Real.pi / 2 * farWeight x) • ![generator₁ + generator₂, 0, generator₁] μ

/-- It is a 1-form. -/
theorem isOneForm_twoTurns : trivialBundle.IsOneForm twoTurns :=
  isOneForm_of_contDiff (fun μ => (contDiff_const.mul contDiff_farWeight).smul contDiff_const)
    fun x μ => by
      have h : star (![generator₁ + generator₂, 0, generator₁] μ) =
          -![generator₁ + generator₂, 0, generator₁] μ := by
        fin_cases μ
        · refine (star_add generator₁ generator₂).trans ?_
          rw [star_generators.1, star_generators.2]
          exact (neg_add _ _).symm
        · show star (0 : End3) = -0
          rw [star_zero_end, neg_zero]
        · exact star_generators.1
      rw [star_smul, star_trivial, h, smul_neg]

/-- The product connection plus a 1-form is a connection. -/
theorem isConnection_of_isOneForm {b : FrameOneForm (smoothAtlas 3)}
    (hb : trivialBundle.IsOneForm b) : trivialBundle.IsConnection b := by
  have h := isConnection_add (isConnection_windingConnection 0) hb
  rwa [windingConnection_zero, show (fun _ _ _ => (0 : End3)) + b = b from zero_add b] at h

/-! ### Transport around the circles -/

/-- A solution of the transport equation around a loop in space gives its holonomy in the trivial
bundle. -/
theorem isHolonomy_of_loop {B : FrameOneForm (smoothAtlas 3)} {c v : ℝ → Coord 3}
    (hc : ∀ t, HasDerivAt c (v t) t) {W : ℝ → End3} (hW0 : W 0 = 1) (hWc : Continuous W)
    (hW : ∀ t ∈ Ioo 0 (2 * Real.pi), HasDerivAt W (-(∑ μ, v t μ • B () (c t) μ) * W t) t) :
    IsHolonomy trivialBundle B c () (c 0) (W (2 * Real.pi)) := by
  refine ⟨fun t _ _ => W t, hW0, rfl, fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm,
    fun a b j γ ha hb _ hγ => ⟨hWc.continuousOn, fun t ht => ?_⟩⟩
  have e : γ =ᶠ[𝓝 t] c := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using (hγ s hs).2
  rw [e.deriv_eq, (hc t).deriv, e.eq_of_nhds]
  exact hW t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩

/-- The integral of a function along a circle of the linking torus against the growth of the last
coordinate. -/
def heightIntegral (F : Coord 3 → ℝ) (y : Disc) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, F (linkingTorus τ y) * linkingTorus τ y 1

variable {F : Coord 3 → ℝ} {y : Disc}

/-- The integrand is continuous. -/
theorem continuous_heightIntegrand (hF : Continuous F) :
    Continuous fun p : Disc × ℝ => F (linkingTorus p.2 p.1) * linkingTorus p.2 p.1 1 := by
  have h : Continuous fun p : Disc × ℝ => linkingTorus p.2 p.1 :=
    contDiff_linkingTorus.continuous.comp (continuous_snd.prodMk continuous_fst)
  exact (hF.comp h).mul ((PiLp.continuous_apply 2 _ 1).comp h)

/-- The integral grows with the integrand. -/
theorem hasDerivAt_heightIntegral (hF : Continuous F) (t : ℝ) :
    HasDerivAt (heightIntegral F y) (F (linkingTorus t y) * linkingTorus t y 1) t := by
  have h : Continuous fun τ => F (linkingTorus τ y) * linkingTorus τ y 1 :=
    (continuous_heightIntegrand hF).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- The integral vanishes as long as the function does. -/
theorem heightIntegral_eq_zero {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ τ ∈ Icc 0 t, F (linkingTorus τ y) * linkingTorus τ y 1 = 0) :
    heightIntegral F y t = 0 :=
  (intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => h τ (by rwa [uIcc_of_le ht] at hτ)
    ).trans intervalIntegral.integral_zero

/-- On the first quarter of the circle the weight behind the axis is not met. -/
theorem heightIntegral_farWeight_eq_zero (hy : -1 ≤ y 0) {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) :
    heightIntegral farWeight y t = 0 := by
  refine heightIntegral_eq_zero ht.1 fun τ hτ => ?_
  have hc : 0 ≤ Real.cos τ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, Real.pi_pos], hτ.2.trans ht.2⟩
  have hx : 0 ≤ linkingTorus τ y 1 := by
    simp only [linkingTorus, pt_one]
    exact mul_nonneg (by linarith) hc
  rw [farWeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]

/-- Around the whole circle the weight behind the axis is met once downwards. -/
theorem heightIntegral_farWeight_two_pi (hy : -1 ≤ y 0) :
    heightIntegral farWeight y (2 * Real.pi) = -1 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun τ => farWeight (linkingTorus τ y) * linkingTorus τ y 1 with hg
  have hgc : Continuous g := (continuous_heightIntegrand contDiff_farWeight.continuous).comp
    (continuous_const.prodMk continuous_id)
  have hr : 1 ≤ 2 + y 0 := by linarith
  have h0 : ∀ τ, 0 ≤ Real.cos τ → g τ = 0 := fun τ hτ => by
    have hx : 0 ≤ linkingTorus τ y 1 := by
      simp only [linkingTorus, pt_one]
      exact mul_nonneg (by linarith) hτ
    rw [hg]
    simp only
    rw [farWeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]
  have h1 : ∫ τ in (0 : ℝ)..Real.pi / 2, g τ = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => h0 τ (by
      rw [uIcc_of_le (by linarith)] at hτ
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1], hτ.2⟩)).trans
      intervalIntegral.integral_zero
  have h3 : ∫ τ in (3 * Real.pi / 2)..2 * Real.pi, g τ = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => 0) fun τ hτ => h0 τ (by
      rw [uIcc_of_le (by linarith)] at hτ
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).trans
      intervalIntegral.integral_zero
  have h2 : ∫ τ in (Real.pi / 2)..3 * Real.pi / 2, g τ = -1 := by
    have hd : ∀ τ ∈ uIcc (Real.pi / 2) (3 * Real.pi / 2),
        HasDerivAt (fun τ => step ((2 + y 0) * Real.sin τ)) (g τ) τ := fun τ hτ => by
      rw [uIcc_of_le (by linarith)] at hτ
      have hc : Real.cos τ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hτ.1 (by linarith [hτ.2])
      have hs : HasDerivAt step (deriv step ((2 + y 0) * Real.sin τ)) ((2 + y 0) * Real.sin τ) :=
        (contDiff_step.differentiable (by simp) _).hasDerivAt
      refine (hs.comp τ ((Real.hasDerivAt_sin τ).const_mul (2 + y 0))).congr_deriv ?_
      simp only [hg, farWeight, linkingTorus, pt_one, pt_two]
      by_cases h : 1 / 2 < |(2 + y 0) * Real.sin τ|
      · rw [deriv_step_eq_zero h]
        ring
      · have hsq : ((2 + y 0) * Real.sin τ) ^ 2 ≤ (1 / 2) ^ 2 :=
          sq_le_sq' (by linarith [neg_abs_le ((2 + y 0) * Real.sin τ)])
            ((le_abs_self _).trans (not_lt.1 h))
        have hx : (2 + y 0) * Real.cos τ ≤ -(1 / 2) := by
          by_contra hn
          have hn0 : (2 + y 0) * Real.cos τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
          have e : ((2 + y 0) * Real.sin τ) ^ 2 + ((2 + y 0) * Real.cos τ) ^ 2 = (2 + y 0) ^ 2 := by
            linear_combination (2 + y 0) ^ 2 * Real.sin_sq_add_cos_sq τ
          nlinarith
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable _ _),
      Real.sin_pi_div_two, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two, step, step, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  rw [heightIntegral, ← intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable 0 (Real.pi / 2)) (hgc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2)) (hgc.intervalIntegrable _ _),
    h1, h2, h3]
  norm_num

/-! ### The holonomies near the connection -/

/-- The 1-form `β (dx₀ + dx₂)` about the first axis: the circles of the sheared torus do not see
it. -/
def sideForm (β : Coord 3 → ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => (β x * ![1, 0, 1] μ) • generator

/-- It is a 1-form. -/
theorem isOneForm_sideForm {β : Coord 3 → ℝ} (hβ : ContDiff ℝ ∞ β) :
    trivialBundle.IsOneForm (sideForm β) :=
  isOneForm_of_contDiff (fun μ => (hβ.mul contDiff_const).smul contDiff_const) fun x μ => by
    rw [star_smul, star_trivial, star_generator, smul_neg]

/-- The components of the connection moved by the 1-form. -/
theorem twoTurns_add_apply (β : Coord 3 → ℝ) (s : ℝ) (x : Coord 3) (μ : Fin 3) :
    (twoTurns + s • sideForm β) () x μ =
      (Real.pi / 2 * farWeight x) • ![generator₁ + generator₂, 0, generator₁] μ +
        s • (β x * ![1, 0, 1] μ) • generator := rfl

/-- The velocity of the circle through `y`. -/
def circleVelocity (y : Disc) (t : ℝ) : Coord 3 :=
  pt 0 (-((2 + y 0) * Real.sin t)) ((2 + y 0) * Real.cos t)

/-- The circles of the linking torus see the second axis and the 1-form. -/
theorem coefficient_linkingTorus (β : Coord 3 → ℝ) (s : ℝ) (y : Disc) (t : ℝ) :
    ∑ μ, circleVelocity y t μ • (twoTurns + s • sideForm β) () (linkingTorus t y) μ =
      (Real.pi / 2 * (farWeight (linkingTorus t y) * linkingTorus t y 1)) • generator₁ +
        (s * (β (linkingTorus t y) * linkingTorus t y 1)) • generator := by
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  simp [Fin.sum_univ_three, twoTurns_add_apply, circleVelocity, linkingTorus]
  ring

/-- The circles of the sheared torus see the third axis only. -/
theorem coefficient_shear (β : Coord 3 → ℝ) (s : ℝ) (y : Disc) (t : ℝ) :
    ∑ μ, shear (circleVelocity y t) μ •
        (twoTurns + s • sideForm β) () (shear (linkingTorus t y)) μ =
      (-(Real.pi / 2 * (farWeight (linkingTorus t y) * linkingTorus t y 1))) • generator₂ := by
  have hw : farWeight (shear (linkingTorus t y)) = farWeight (linkingTorus t y) := by
    simp only [linkingTorus, shear_pt, farWeight, pt_one, pt_two]
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  simp [Fin.sum_univ_three, twoTurns_add_apply, circleVelocity, shear_pt, hw]
  simp only [linkingTorus, pt_one]
  ring

/-- Around the sheared torus the holonomy is a quarter turn about the third axis, whatever the
1-form. -/
theorem isHolonomy_shear (β : Coord 3 → ℝ) (s : ℝ) (hy : -1 ≤ y 0) :
    IsHolonomy trivialBundle (twoTurns + s • sideForm β) (fun t => shear (linkingTorus t y)) ()
      (shear (linkingTorus 0 y)) (rotation₂ (-(Real.pi / 2))) := by
  have hd : ∀ t, HasDerivAt (fun t => rotation₂ (Real.pi / 2 * heightIntegral farWeight y t))
      ((Real.pi / 2 * (farWeight (linkingTorus t y) * linkingTorus t y 1)) •
        (generator₂ * rotation₂ (Real.pi / 2 * heightIntegral farWeight y t))) t := fun t =>
    (hasDerivAt_rotation₂ _).scomp t
      ((hasDerivAt_heightIntegral contDiff_farWeight.continuous t).const_mul _)
  have h := isHolonomy_of_loop (B := twoTurns + s • sideForm β)
    (c := fun t => shear (linkingTorus t y)) (v := fun t => shear (circleVelocity y t))
    (fun t => shear.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_linkingCircle y t))
    (W := fun t => rotation₂ (Real.pi / 2 * heightIntegral farWeight y t))
    (by simp [heightIntegral, rotations_zero])
    (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) fun t _ => by
      refine (hd t).congr_deriv ?_
      rw [coefficient_shear]
      refine ContinuousLinearMap.ext fun v => ?_
      simp
  rwa [heightIntegral_farWeight_two_pi hy, mul_neg_one] at h

/-- The angles of the two turns along a circle of the linking torus. -/
theorem hasDerivAt_turns {β : Coord 3 → ℝ} (hβ : Continuous β) (s t : ℝ) :
    HasDerivAt (fun t => rotation₁ (-(Real.pi / 2 * heightIntegral farWeight y t)))
        ((-(Real.pi / 2 * (farWeight (linkingTorus t y) * linkingTorus t y 1))) •
          (generator₁ * rotation₁ (-(Real.pi / 2 * heightIntegral farWeight y t)))) t ∧
      HasDerivAt (fun t => rotation (-(s * heightIntegral β y t)))
        ((-(s * (β (linkingTorus t y) * linkingTorus t y 1))) •
          (generator * rotation (-(s * heightIntegral β y t)))) t :=
  ⟨(hasDerivAt_rotation₁ _).scomp t
      ((hasDerivAt_heightIntegral contDiff_farWeight.continuous t).const_mul _).neg,
    (hasDerivAt_rotation _).scomp t ((hasDerivAt_heightIntegral hβ t).const_mul _).neg⟩

/-- A 1-form just behind the base disc turns first: it acts before the quarter turn. -/
theorem isHolonomy_behind {β : Coord 3 → ℝ} (hβ : Continuous β)
    (h : ∀ x, β x ≠ 0 → 0 < x 1 ∧ 0 < x 2) (s : ℝ) (hy : -1 ≤ y 0) :
    IsHolonomy trivialBundle (twoTurns + s • sideForm β) (fun t => linkingTorus t y) ()
      (linkingTorus 0 y)
      (rotation₁ (Real.pi / 2) * rotation (-(s * heightIntegral β y (2 * Real.pi)))) := by
  have hr : 0 < 2 + y 0 := by linarith
  have hd := hasDerivAt_turns (y := y) hβ s
  have key := isHolonomy_of_loop (B := twoTurns + s • sideForm β)
    (c := fun t => linkingTorus t y) (v := circleVelocity y) (hasDerivAt_linkingCircle y)
    (W := fun t => rotation₁ (-(Real.pi / 2 * heightIntegral farWeight y t)) *
      rotation (-(s * heightIntegral β y t)))
    (by simp [heightIntegral, rotations_zero, rotation_zero])
    (continuous_iff_continuousAt.2 fun t => ((hd t).1.mul (hd t).2).continuousAt) fun t ht => by
      refine ((hd t).1.mul (hd t).2).congr_deriv ?_
      rw [coefficient_linkingTorus]
      by_cases hb : β (linkingTorus t y) = 0
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [hb]
      · obtain ⟨h1, h2⟩ := h _ hb
        simp only [linkingTorus, pt_one, pt_two] at h1 h2
        have hc : 0 < Real.cos t := pos_of_mul_pos_right h1 hr.le
        have hs : 0 < Real.sin t := pos_of_mul_pos_right h2 hr.le
        have ht2 : t ≤ Real.pi / 2 := by
          by_contra hn
          rcases le_total t (Real.pi + Real.pi / 2) with hl | hl
          · exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.1 hn).le hl))
          · have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := t - 2 * Real.pi)
              (by linarith [ht.2]) (by linarith [Real.pi_pos])
            rw [Real.sin_sub_two_pi] at this
            linarith
        rw [heightIntegral_farWeight_eq_zero hy ⟨ht.1.le, ht2⟩]
        refine ContinuousLinearMap.ext fun v => ?_
        simp [rotations_zero]
        exact add_comm _ _
  rwa [heightIntegral_farWeight_two_pi hy, mul_neg_one, neg_neg] at key

/-- A 1-form just before the base disc turns last: it acts after the quarter turn. -/
theorem isHolonomy_before {β : Coord 3 → ℝ} (hβ : Continuous β)
    (h : ∀ x, β x ≠ 0 → 0 < x 1 ∧ x 2 < 0) (s : ℝ) (hy : -1 ≤ y 0) :
    IsHolonomy trivialBundle (twoTurns + s • sideForm β) (fun t => linkingTorus t y) ()
      (linkingTorus 0 y)
      (rotation (-(s * heightIntegral β y (2 * Real.pi))) * rotation₁ (Real.pi / 2)) := by
  have hr : 0 < 2 + y 0 := by linarith
  have hd := hasDerivAt_turns (y := y) hβ s
  have key := isHolonomy_of_loop (B := twoTurns + s • sideForm β)
    (c := fun t => linkingTorus t y) (v := circleVelocity y) (hasDerivAt_linkingCircle y)
    (W := fun t => rotation (-(s * heightIntegral β y t)) *
      rotation₁ (-(Real.pi / 2 * heightIntegral farWeight y t)))
    (by simp [heightIntegral, rotations_zero, rotation_zero])
    (continuous_iff_continuousAt.2 fun t => ((hd t).2.mul (hd t).1).continuousAt) fun t ht => by
      refine ((hd t).2.mul (hd t).1).congr_deriv ?_
      rw [coefficient_linkingTorus]
      by_cases hb : farWeight (linkingTorus t y) = 0
      · refine ContinuousLinearMap.ext fun v => ?_
        simp [hb]
      · have hx : linkingTorus t y 1 < 0 := by
          by_contra hn
          exact hb (by rw [farWeight, Real.smoothTransition.zero_of_nonpos
            (by linarith [not_lt.1 hn]), mul_zero])
        simp only [linkingTorus, pt_one] at hx
        have hc : Real.cos t < 0 := neg_of_mul_neg_right hx hr.le
        have ht2 : t ≤ Real.pi + Real.pi / 2 := by
          by_contra hn
          have := Real.cos_nonneg_of_mem_Icc (x := t - 2 * Real.pi)
            ⟨by linarith [not_le.1 hn], by linarith [ht.2, Real.pi_pos]⟩
          rw [Real.cos_sub_two_pi] at this
          linarith
        have h0 : heightIntegral β y t = 0 := by
          refine heightIntegral_eq_zero ht.1.le fun τ hτ => ?_
          by_cases hb : β (linkingTorus τ y) = 0
          · rw [hb, zero_mul]
          · obtain ⟨h1, h2⟩ := h _ hb
            simp only [linkingTorus, pt_one, pt_two] at h1 h2
            have hc : 0 < Real.cos τ := pos_of_mul_pos_right h1 hr.le
            have hs : Real.sin τ < 0 := neg_of_mul_neg_right h2 hr.le
            rcases le_total τ Real.pi with hl | hl
            · exact absurd hs (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 hl))
            · exact absurd hc (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le
                (by linarith [Real.pi_pos]) (hτ.2.trans ht2)))
        rw [h0]
        refine ContinuousLinearMap.ext fun v => ?_
        simp [rotation_zero]
  rwa [heightIntegral_farWeight_two_pi hy, mul_neg_one, neg_neg] at key

/-! ### The function near the connection -/

/-- The mean over the disc of the sines of the turns by a 1-form moves, at the connection, by the
integral of the 1-form over the torus. -/
theorem hasDerivAt_mean_sin {β : Coord 3 → ℝ} (hβ : Continuous β) :
    HasDerivAt (fun s : ℝ => ∫ y, Real.sin (s * heightIntegral β y (2 * Real.pi)) *
      densityBump.normed volume y) (∫ x, tubeWeight x * (β x * x 1)) 0 := by
  set a : Disc → ℝ := fun y => heightIntegral β y (2 * Real.pi)
  set m : Disc → ℝ := densityBump.normed volume
  have hm : Continuous m := (densityBump.contDiff_normed (n := 0)).continuous
  have ha : Continuous a :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_heightIntegrand hβ) 0 (2 * Real.pi)
  have hi : ∀ {g : Disc → ℝ}, Continuous g → Integrable fun y => g y * m y := fun hg =>
    (hg.mul hm).integrable_of_hasCompactSupport densityBump.hasCompactSupport_normed.mul_left
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Disc))
    (F := fun (s : ℝ) y => Real.sin (s * a y) * m y)
    (F' := fun s y => Real.cos (s * a y) * a y * m y) (x₀ := 0) (s := univ)
    (bound := fun y => |a y| * m y) univ_mem
    (Eventually.of_forall fun s => (hi (by fun_prop)).aestronglyMeasurable)
    (hi (by fun_prop)) (hi (g := fun y => Real.cos (0 * a y) * a y) (by fun_prop)
      ).aestronglyMeasurable
    (Eventually.of_forall fun y s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (densityBump.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (densityBump.nonneg_normed y))
    (hi ha.abs)
    (Eventually.of_forall fun y s _ => by
      have h := ((Real.hasDerivAt_sin (s * a y)).comp s
        ((hasDerivAt_id s).mul_const (a y))).mul_const (m y)
      simpa [Function.comp_def] using h)).2
  refine h.congr_deriv ?_
  rw [← integral_linkingTorus (F := fun x => β x * x 1) (hβ.mul (PiLp.continuous_apply 2 _ 1))]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [zero_mul, Real.cos_zero, one_mul]
  exact mul_comm _ _

/-- The flat inner product with the 1-form. -/
theorem innerDensity_sideForm (ν : FrameOneForm (smoothAtlas 3)) (β : Coord 3 → ℝ) (x : Coord 3) :
    Perturbation.innerDensity flatMetric () ν (sideForm β) x =
      β x * (innerEnd (ν () x 0) generator + innerEnd (ν () x 2) generator) := by
  have hd : Real.sqrt (flatMetric.gram () x).det = 1 := by simp [flatMetric]
  have hi : (flatMetric.gram () x)⁻¹ = 1 := by simp [flatMetric]
  show Real.sqrt (flatMetric.gram () x).det * ∑ μ, ∑ κ, (flatMetric.gram () x)⁻¹ μ κ *
    innerEnd (ν () x μ) ((β x * ![1, 0, 1] κ) • generator) = _
  rw [hd, hi]
  simp [Fin.sum_univ_three, Matrix.one_apply, innerEnd_smul_right]
  ring

/-- The component of a 1-form that the inner product with these sees is continuous. -/
theorem continuous_sideComponent {ν : FrameOneForm (smoothAtlas 3)}
    (hν : trivialBundle.IsOneForm ν) :
    Continuous fun x => innerEnd (ν () x 0) generator + innerEnd (ν () x 2) generator := by
  have h : ∀ μ, Continuous fun x => innerEnd (ν () x μ) generator := fun μ => by
    have hb : Continuous fun x => ν () x μ := (contDiffOn_univ.1 (hν.1 () μ)).continuous
    have h := continuous_innerEnd.comp (hb.prodMk (continuous_const (y := generator)))
    exact h
  exact (h 0).add (h 2)

/-- On an open set where the function is known for all these 1-forms, so is that component of a
gradient. -/
theorem eqOn_of_gradient {f : FrameOneForm (smoothAtlas 3) → ℝ} {ν : FrameOneForm (smoothAtlas 3)}
    (hν : trivialBundle.IsOneForm ν)
    (hg : ∀ β : Coord 3 → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      HasDerivAt (fun s : ℝ => f (twoTurns + s • sideForm β))
        (∫ x in tsupport β, Perturbation.innerDensity flatMetric () ν (sideForm β) x) 0)
    (ε : ℝ) {O : Set (Coord 3)} (hO : IsOpen O)
    (hf : ∀ β : Coord 3 → ℝ, ContDiff ℝ ∞ β → (∀ x, β x ≠ 0 → x ∈ O) → ∀ s : ℝ,
      f (twoTurns + s • sideForm β) = ε * ∫ y,
        Real.sin (s * heightIntegral β y (2 * Real.pi)) * densityBump.normed volume y) :
    EqOn (fun x => innerEnd (ν () x 0) generator + innerEnd (ν () x 2) generator)
      (fun x => ε * (tubeWeight x * x 1)) O := by
  set N : Coord 3 → ℝ := fun x => innerEnd (ν () x 0) generator + innerEnd (ν () x 2) generator
    with hNdef
  have hN : Continuous N := continuous_sideComponent hν
  have h1 : Continuous fun x : Coord 3 => x 1 := PiLp.continuous_apply 2 _ 1
  have hw : Continuous fun x : Coord 3 => ε * (tubeWeight x * x 1) :=
    (contDiff_tubeWeight.continuous.mul h1).const_mul ε
  have h0 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure (Coord 3)))
    ((hN.sub hw).locallyIntegrable.locallyIntegrableOn O) fun β hβ hβc hβO => by
      have e := (hg β hβ hβc).unique (((hasDerivAt_mean_sin hβ.continuous).const_mul ε
        ).congr_of_eventuallyEq (Eventually.of_forall (hf β hβ fun x hx =>
          hβO (subset_tsupport β hx))))
      simp only [innerDensity_sideForm] at e
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]] at e
      have i1 : Integrable fun x => β x * N x :=
        (hβ.continuous.mul hN).integrable_of_hasCompactSupport hβc.mul_right
      have i2 : Integrable fun x => tubeWeight x * (β x * x 1) :=
        (contDiff_tubeWeight.continuous.mul (hβ.continuous.mul h1)
          ).integrable_of_hasCompactSupport hasCompactSupport_tubeWeight.mul_right
      show ∫ x, β x • (N x - ε * (tubeWeight x * x 1)) = 0
      rw [show (fun x => β x • (N x - ε * (tubeWeight x * x 1))) =
        fun x => β x * N x - ε * (tubeWeight x * (β x * x 1)) from funext fun x => by
          rw [smul_eq_mul]
          ring, integral_sub i1 (i2.const_mul ε), integral_const_mul]
      exact sub_eq_zero.2 e
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Coord 3))) ?_ hO hN.continuousOn
    hw.continuousOn
  rw [EventuallyEq, ae_restrict_iff' hO.measurableSet]
  filter_upwards [h0] with x hx hxO using sub_eq_zero.1 (hx hxO)

/-- The two solid tori: the sheared one and the linking torus. -/
def tori (k : Bool) (t : ℝ) (y : Disc) : Coord 3 :=
  if k then shear (linkingTorus t y) else linkingTorus t y

/-- The tori are smooth, periodic, and immersed over the disc. -/
theorem tori_isImmersed (k : Bool) : ContDiff ℝ ∞ (fun p : ℝ × Disc => tori k p.1 p.2) ∧
    (∀ y, Function.Periodic (fun t => tori k t y) (2 * Real.pi)) ∧
    ∀ t y, ‖y‖ ≤ 1 → Function.Injective
      (fderiv ℝ (fun p : ℝ × Disc => tori k p.1 p.2) (t, y)) := by
  have hper : ∀ y, Function.Periodic (fun t => linkingTorus t y) (2 * Real.pi) := fun y t => by
    simp [linkingTorus]
  have him : ∀ t (y : Disc), ‖y‖ ≤ 1 → Function.Injective
      (fderiv ℝ (fun p : ℝ × Disc => linkingTorus p.1 p.2) (t, y)) := fun t y hy => by
    have h := injective_mfderiv_linkingTorus t (neg_one_le hy)
    rwa [mfderiv_eq_fderiv] at h
  cases k
  · exact ⟨contDiff_linkingTorus, hper, him⟩
  · refine ⟨shear.contDiff.comp contDiff_linkingTorus, fun y t => congrArg shear (hper y t),
      fun t y hy => ?_⟩
    have hd := ((contDiff_linkingTorus.differentiable (by simp)) (t, y)).hasFDerivAt
    have h := (shear.hasFDerivAt.comp (t, y) hd).fderiv
    rw [show (fun p : ℝ × Disc => tori true p.1 p.2) =
      shear ∘ fun p : ℝ × Disc => linkingTorus p.1 p.2 from rfl, h]
    exact injective_shear.comp (him t y hy)

/-- The rotations `R` are the holonomies of `B` around the circles of the two tori. -/
def AreHolonomies (B : FrameOneForm (smoothAtlas 3)) (R : Bool → Disc → End3) : Prop :=
  ∀ k y, ‖y‖ ≤ 1 → IsHolonomy trivialBundle B (fun t => tori k t y) () (tori k 0 y) (R k y)

/-- There is a function of connections that is the mean of the trace of the product of the two
holonomies. -/
theorem exists_mean : ∃ f : FrameOneForm (smoothAtlas 3) → ℝ,
    ∀ B R, trivialBundle.IsConnection B → AreHolonomies B R →
      f B = ∫ y, traceFun (R true y * R false y) * densityBump.normed volume y := by
  classical
  refine ⟨fun B => if h : ∃ R, AreHolonomies B R then
    ∫ y, traceFun (h.choose true y * h.choose false y) * densityBump.normed volume y else 0,
    fun B R hB hR => ?_⟩
  have h : ∃ R, AreHolonomies B R := ⟨R, hR⟩
  have e : ∀ k y, ‖y‖ ≤ 1 → h.choose k y = R k y := fun k y hy =>
    FrameSystem.IsEndpoint.unique (F := rotationFrames trivialBundle)
      (isHolonomy_iff.1 (h.choose_spec k y hy)) (isHolonomy_iff.1 (hR k y hy))
      (isPotential_formPotential hB)
      ((tori_isImmersed k).1.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      Real.two_pi_pos.le (by simpa using (tori_isImmersed k).2.1 y 0)
      (fun t _ => ⟨(), tori k t y, ⟨mem_univ _, isFree_empty _⟩, rfl⟩)
      ⟨mem_univ _, isFree_empty _⟩ rfl
  simp only [dif_pos h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1
  · simp only [e _ y hy]
  · simp only [density_eq_zero (show 1 / 2 ≤ ‖y‖ by linarith [not_le.1 hy]), mul_zero]

/-- No 1-form gives the derivatives of that function at the connection with two quarter turns. -/
theorem not_exists_gradient {f : FrameOneForm (smoothAtlas 3) → ℝ}
    (hf : ∀ B R, trivialBundle.IsConnection B → AreHolonomies B R →
      f B = ∫ y, traceFun (R true y * R false y) * densityBump.normed volume y) :
    ¬ ∃ ν, IsGradientOf f twoTurns ν := by
  rintro ⟨ν, hν, hg⟩
  have hg' : ∀ β : Coord 3 → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      HasDerivAt (fun s : ℝ => f (twoTurns + s • sideForm β))
        (∫ x in tsupport β, Perturbation.innerDensity flatMetric () ν (sideForm β) x) 0 :=
    fun β hβ hβc => hg () (tsupport β) hβc (fun x _ => ⟨mem_univ x, isFree_empty x⟩)
      (fun _ _ _ _ h => h) (sideForm β) (isOneForm_sideForm hβ) fun j x _ hx => by
        have h : β x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨x, h, rfl⟩
        funext μ
        simp only [sideForm, h, zero_mul]
        exact zero_smul_end generator
  have hB : ∀ {β : Coord 3 → ℝ}, ContDiff ℝ ∞ β → ∀ s : ℝ,
      trivialBundle.IsConnection (twoTurns + s • sideForm β) := fun hβ s =>
    isConnection_add (isConnection_of_isOneForm isOneForm_twoTurns)
      (isOneForm_smul s (isOneForm_sideForm hβ))
  have hx : ∀ k, Continuous fun x : Coord 3 => x k := fun k => PiLp.continuous_apply 2 _ k
  have behind := eqOn_of_gradient hν hg' 1 (O := {x | 0 < x 1 ∧ 0 < x 2})
    ((isOpen_lt continuous_const (hx 1)).inter (isOpen_lt continuous_const (hx 2)))
    fun β hβ h s => by
      rw [hf _ (fun k y => if k then rotation₂ (-(Real.pi / 2)) else rotation₁ (Real.pi / 2) *
        rotation (-(s * heightIntegral β y (2 * Real.pi)))) (hB hβ s) fun k y hy => by
          cases k
          · exact isHolonomy_behind hβ.continuous h s (neg_one_le hy)
          · exact isHolonomy_shear β s (neg_one_le hy)]
      simp [(traceFun_quarter_turns _).2]
  have before := eqOn_of_gradient hν hg' (-1) (O := {x | 0 < x 1 ∧ x 2 < 0})
    ((isOpen_lt continuous_const (hx 1)).inter (isOpen_lt (hx 2) continuous_const))
    fun β hβ h s => by
      rw [hf _ (fun k y => if k then rotation₂ (-(Real.pi / 2)) else
        rotation (-(s * heightIntegral β y (2 * Real.pi))) * rotation₁ (Real.pi / 2)) (hB hβ s)
          fun k y hy => by
            cases k
            · exact isHolonomy_before hβ.continuous h s (neg_one_le hy)
            · exact isHolonomy_shear β s (neg_one_le hy)]
      simp [(traceFun_quarter_turns _).1, integral_neg]
  -- both hold at the base disc
  set N : Coord 3 → ℝ := fun x => innerEnd (ν () x 0) generator + innerEnd (ν () x 2) generator
  have hp : Continuous fun r : ℝ => pt 0 2 r := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)
  have hN : Continuous fun r : ℝ => N (pt 0 2 r) := (continuous_sideComponent hν).comp hp
  have hw : ∀ ε : ℝ, Continuous fun r : ℝ => ε * (tubeWeight (pt 0 2 r) * pt 0 2 r 1) := fun ε =>
    ((contDiff_tubeWeight.continuous.comp hp).mul ((hx 1).comp hp)).const_mul ε
  have e1 : N (pt 0 2 0) = 1 * (tubeWeight (pt 0 2 0) * pt 0 2 0 1) :=
    (show EqOn (fun r : ℝ => N (pt 0 2 r)) _ (Ioi 0) from fun r hr =>
      behind ⟨by simp, by simpa using hr⟩).closure hN (hw 1) (by simp)
  have e2 : N (pt 0 2 0) = -1 * (tubeWeight (pt 0 2 0) * pt 0 2 0 1) :=
    (show EqOn (fun r : ℝ => N (pt 0 2 r)) _ (Iio 0) from fun r hr =>
      before ⟨by simp, by simpa using hr⟩).closure hN (hw (-1)) (by simp)
  have h0 : (0 : Disc) ∈ Function.support (densityBump.normed volume) := by
    rw [densityBump.support_normed_eq]
    exact Metric.mem_ball_self (by norm_num [densityBump])
  have hd : discPoint 0 0 = 0 := by ext k; fin_cases k <;> rfl
  refine h0 ?_
  have : tubeWeight (pt 0 2 0) = densityBump.normed volume (0 : Disc) / 2 := by
    simp [tubeWeight, hd]
  rw [this, pt_one] at e1 e2
  linarith

end JumpingGradient

open JumpingGradient

/-- **Tori that agree on the base disc alone have no gradient.**  There are two solid tori in space,
smooth, periodic and immersed over the disc, that agree on the base disc, and a connection at which
the mean of the trace of the product of the two holonomies has no gradient: no smooth 1-form gives
its derivatives in the directions of all 1-forms with compact support. -/
theorem exists_tori_without_gradient :
    ∃ (q : Bool → ℝ → Disc → Coord 3) (f : FrameOneForm (smoothAtlas 3) → ℝ)
      (B : FrameOneForm (smoothAtlas 3)),
      (∀ k, ContDiff ℝ ∞ (fun p : ℝ × Disc => q k p.1 p.2) ∧
        (∀ y, Function.Periodic (fun t => q k t y) (2 * Real.pi)) ∧
        ∀ t y, ‖y‖ ≤ 1 → Function.Injective
          (fderiv ℝ (fun p : ℝ × Disc => q k p.1 p.2) (t, y))) ∧
      (∀ y, q true 0 y = q false 0 y) ∧
      (∀ (B' : FrameOneForm (smoothAtlas 3)) (R : Bool → Disc → End3),
        trivialBundle.IsConnection B' →
        (∀ k y, ‖y‖ ≤ 1 → IsHolonomy trivialBundle B' (fun t => q k t y) () (q k 0 y) (R k y)) →
        f B' = ∫ y, traceFun (R true y * R false y) * densityBump.normed volume y) ∧
      trivialBundle.IsConnection B ∧ ¬ ∃ ν, IsGradientOf f B ν :=
  let ⟨f, hf⟩ := exists_mean
  ⟨tori, f, twoTurns, tori_isImmersed, fun y => by simp [tori, linkingTorus, shear_pt], hf,
    isConnection_of_isOneForm isOneForm_twoTurns, not_exists_gradient hf⟩

end GaugeAnalysis.CylinderExamples

end
