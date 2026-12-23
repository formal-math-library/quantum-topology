/-
A trajectory with two different ends.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# A trajectory that is not stationary

Space has a chart on the open unit ball.  With the flat metric of that chart and coordinates
`x`, an abelian connection `u J dx₀ + v J dx₁` that depends on the time `t` and on `x₂` alone
satisfies the equation of a trajectory exactly if `u + i v` is holomorphic in `t + i x₂`.  The
logistic function `1 / (1 + exp ζ)` is holomorphic where `|Im ζ| < π / 2`, tends exponentially to
`1` to the left and to `0` to the right, and so gives a trajectory from `J dx₀` to `0`.

## Main results

* `GaugeAnalysis.FlowEnds.isFlowLine_logisticPath`: the trajectory from `J dx₀` to `0`.
* `GaugeAnalysis.FlowEnds.not_isFlowLine_logisticPath_swap`: it is none from `0` to `J dx₀`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel OpenPartialHomeomorph

noncomputable section

namespace GaugeAnalysis.FlowEnds

/-- The atlas of space with the one chart on the open unit ball. -/
def ballAtlas : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := Unit
  axes _ := ∅
  card_axes _ := by simp
  domain _ := ball 0 1
  isOpen_domain _ := isOpen_ball
  stable_domain _ s hs x hx := by simpa [mem_signGroup_empty.1 hs] using hx
  chart _ := univUnitBall.symm
  continuousOn_chart _ := univUnitBall.continuousOn_symm
  isOpen_image _ _ hU hUb := univUnitBall.symm.isOpen_image_of_subset_source hU hUb
  chart_eq_iff _ x hx y hy := by
    refine ⟨fun h => ⟨1, one_mem_signGroup _, ?_⟩, fun ⟨s, hs, h⟩ => ?_⟩
    · simpa using (univUnitBall.symm.injOn hx hy h).symm
    · rw [h, mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨(), univUnitBall p, univUnitBall.map_source (mem_univ p),
    univUnitBall.left_inv (mem_univ p)⟩
  contMDiffAt_chart _ x hx _ := contMDiffAt_iff_contDiffAt.2
    ((contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt (isOpen_ball.mem_nhds hx))
  bijective_mfderiv _ x hx _ := by
    rw [mfderiv_eq_fderiv]
    have hs : DifferentiableAt ℝ (univUnitBall.symm : Coord 3 → Coord 3) x :=
      (contDiffOn_univUnitBall_symm (n := 1)).contDiffAt (isOpen_ball.mem_nhds hx)
        |>.differentiableAt
        (by simp)
    have hd : DifferentiableAt ℝ (univUnitBall : Coord 3 → Coord 3) (univUnitBall.symm x) :=
      (contDiff_univUnitBall (n := 1)).differentiable (by simp) _
    have e : (fderiv ℝ univUnitBall (univUnitBall.symm x)).comp (fderiv ℝ univUnitBall.symm x) =
        ContinuousLinearMap.id ℝ (Coord 3) := by
      have h : (univUnitBall ∘ univUnitBall.symm : Coord 3 → Coord 3) =ᶠ[𝓝 x] id :=
        eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => univUnitBall.right_inv hy
      rw [← fderiv_comp x hd hs, h.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (univUnitBall.symm : Coord 3 → Coord 3) x) :=
      Function.LeftInverse.injective (g := fderiv ℝ univUnitBall (univUnitBall.symm x))
        fun v => congrArg (fun f : Coord 3 →L[ℝ] Coord 3 => f v) e
    exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
      (f := (fderiv ℝ (univUnitBall.symm : Coord 3 → Coord 3) x).toLinearMap)).1 hinj⟩
  exists_lift _ _ x hx y hy h := ⟨ball 0 1, id, isOpen_ball, hx, subset_rfl,
    univUnitBall.symm.injOn hx hy h, fun _ hz => hz, contDiffOn_id, fun _ _ => rfl⟩

/-- A change of charts of that atlas is the identity. -/
theorem eventuallyEq_id_of_lift {V : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : ballAtlas.IsLift () () V ψ) {r : Coord 3} (hr : r ∈ V) : ψ =ᶠ[𝓝 r] id := by
  filter_upwards [h.1.mem_nhds hr] with q hq
  exact univUnitBall.symm.injOn (h.2.2.1 hq) (h.2.1 hq) (h.2.2.2.2 q hq)

/-- The flat metric of the chart. -/
def ballMetric : BifoldMetric ballAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j V ψ hl r hr := by
    have e := eventuallyEq_id_of_lift hl hr
    have : jacobian ψ r = 1 := by
      rw [← jacobian_id r]; ext a b; simp [jacobian, e.fderiv_eq]
    simp [this]

/-- The trivial bundle. -/
def ballBundle : BifoldBundle ballAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- Its lift over all of space. -/
def ballLift : SpinLift ballBundle ((univ : Set (Coord 3)) \ (∅ ∪ ∅)) where
  pieces := {((), ball 0 1)}
  isOpen_piece := by
    rintro p rfl
    exact ⟨isOpen_ball, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := ⟨_, rfl, univUnitBall m, univUnitBall.map_source (mem_univ m),
    univUnitBall.left_inv (mem_univ m)⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The components `Re z J dx₀ + Im z J dx₁` at the complex number `z`. -/
def planeValue (μ : Fin 3) : ℂ →L[ℝ] End3 :=
  (![Complex.reCLM, Complex.imCLM, 0] μ).smulRight generator

/-- A complex function as an abelian form on the ball. -/
def planeForm (f : Coord 3 → ℂ) : FrameOneForm ballAtlas :=
  fun _ x μ => (ball 0 1).indicator (fun y => planeValue μ (f y)) x

theorem planeForm_apply (f : Coord 3 → ℂ) {x : Coord 3} (hx : x ∈ ball (0 : Coord 3) 1)
    (μ : Fin 3) : planeForm f () x μ = planeValue μ (f x) :=
  indicator_of_mem hx _

/-- Smooth abelian forms are connections of the trivial bundle. -/
theorem isConnection_planeForm {f : Coord 3 → ℂ} (hf : ContDiffOn ℝ ∞ f (ball 0 1)) :
    ballBundle.IsConnection (planeForm f) := by
  refine ⟨fun i μ => ((planeValue μ).contDiff.comp_contDiffOn hf).congr fun x hx =>
    indicator_of_mem hx _, fun i x hx => funext fun μ => indicator_of_notMem hx _,
    fun i x μ => ?_, fun i j V ψ hl r hr hfree μ => ?_⟩
  · obtain ⟨⟩ := i
    by_cases hx : x ∈ ball (0 : Coord 3) 1
    · rw [planeForm_apply f hx, planeValue, ContinuousLinearMap.smulRight_apply, star_smul,
        star_generator, smul_neg, star_trivial]
    · simp [planeForm, indicator_of_notMem hx, star_zero_end]
  · obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    have e := eventuallyEq_id_of_lift hl hr
    simp [ballBundle, jacobian, e.fderiv_eq, e.eq_of_nhds, pderiv, Fin.sum_univ_three]
    fin_cases μ <;> simp [zero_smul_end]

/-- The argument `t + i x₂`. -/
def stripMap : ℝ × Coord 3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (Coord 3)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Coord 3))).smulRight Complex.I

theorem stripMap_re (p : ℝ × Coord 3) : (stripMap p).re = p.1 := by
  simp [stripMap]

theorem stripMap_im (p : ℝ × Coord 3) : (stripMap p).im = p.2 2 := by
  simp [stripMap]

/-- The logistic function. -/
def logistic (ζ : ℂ) : ℂ := (1 + Complex.exp ζ)⁻¹

/-- The strip where the estimates hold. -/
def strip : Set ℂ := {ζ | |ζ.im| < Real.pi / 2}

theorem isOpen_strip : IsOpen strip :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem one_le_re_one_add_exp {ζ : ℂ} (h : ζ ∈ strip) : 1 ≤ (1 + Complex.exp ζ).re := by
  simp [Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_mem_Icc ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)

theorem one_add_exp_ne_zero {ζ : ℂ} (h : ζ ∈ strip) : 1 + Complex.exp ζ ≠ 0 := fun e => by
  have := one_le_re_one_add_exp h
  rw [e] at this
  simp at this
  linarith

theorem differentiableOn_logistic : DifferentiableOn ℂ logistic strip := fun _ h =>
  ((differentiableAt_const _).add Complex.differentiableAt_exp).inv (one_add_exp_ne_zero h)
    |>.differentiableWithinAt

/-- To the right the logistic function is small. -/
theorem norm_logistic_le {ζ : ℂ} (h : ζ ∈ strip) : ‖logistic ζ‖ ≤ Real.exp (-ζ.re) := by
  rw [logistic, norm_inv, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  rw [← Complex.norm_exp]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h1 := one_le_re_one_add_exp h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im] at h1 ⊢
  nlinarith

/-- To the left it is close to one. -/
theorem norm_logistic_sub_one_le {ζ : ℂ} (h : ζ ∈ strip) :
    ‖logistic ζ - 1‖ ≤ Real.exp ζ.re := by
  have e : logistic ζ - 1 = -Complex.exp ζ / (1 + Complex.exp ζ) := by
    have := one_add_exp_ne_zero h
    rw [logistic]
    field_simp
    ring
  rw [e, norm_div, norm_neg, Complex.norm_exp]
  exact div_le_self (Real.exp_pos _).le
    ((one_le_re_one_add_exp h).trans (Complex.re_le_norm _))

/-- Cauchy's estimate for the derivatives of an abelian form given by a function that is bounded
by an exponential on the strip. -/
theorem norm_iteratedFDeriv_planeValue_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip) {s : ℝ}
    (hb : ∀ ζ ∈ strip, ‖f ζ‖ ≤ Real.exp (s * ζ.re)) (μ : Fin 3) (k : ℕ) :
    ∃ c : ℝ, ∀ t, ∀ x ∈ ball (0 : Coord 3) 1,
      ‖iteratedFDeriv ℝ k (fun p => planeValue μ (f (stripMap p))) (t, x)‖ ≤
        c * Real.exp (s * t) := by
  refine ⟨‖planeValue μ‖ * (k.factorial * Real.exp (|s| / 4) / (1 / 4) ^ k) * ‖stripMap‖ ^ k,
    fun t x hx => ?_⟩
  set ζ := stripMap (t, x)
  have hx2 : |x 2| < 1 :=
    lt_of_le_of_lt (PiLp.norm_apply_le x 2) (mem_ball_zero_iff.1 hx)
  have hin : ∀ z, z ∈ closedBall ζ (1 / 4) → z ∈ strip := fun z hz => by
    have h1 := (Complex.abs_im_le_norm (z - ζ)).trans (mem_closedBall_iff_norm.1 hz)
    rw [Complex.sub_im, stripMap_im] at h1
    have := Real.pi_gt_three
    show |z.im| < _
    calc |z.im| = |(z.im - x 2) + x 2| := by ring_nf
      _ ≤ |z.im - x 2| + |x 2| := abs_add_le _ _
      _ < _ := by linarith
  have hζ : ζ ∈ strip := hin ζ (mem_closedBall_self (by norm_num))
  have hC : ∀ z ∈ sphere ζ (1 / 4), ‖f z‖ ≤ Real.exp (|s| / 4) * Real.exp (s * t) := fun z hz => by
    refine (hb z (hin z (sphere_subset_closedBall hz))).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := (Complex.abs_re_le_norm (z - ζ)).trans (le_of_eq (mem_sphere_iff_norm.1 hz))
    rw [Complex.sub_re, stripMap_re] at h1
    have h2 : s * (z.re - t) ≤ |s| * (1 / 4) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
    linarith
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    ((hf.mono hin).diffContOnCl_ball subset_rfl) hC
  have ha : ContDiffAt ℂ k f ζ :=
    (hf.analyticAt (isOpen_strip.mem_nhds hζ)).contDiffAt
  have hR : ‖iteratedFDeriv ℝ k f ζ‖ ≤
      k.factorial * (Real.exp (|s| / 4) * Real.exp (s * t)) / (1 / 4) ^ k := by
    rw [← ha.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
      ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hd
  have hfR : ContDiffOn ℝ ∞ f strip := (hf.contDiffOn isOpen_strip).restrict_scalars ℝ
  have hpre : IsOpen (stripMap ⁻¹' strip) := isOpen_strip.preimage stripMap.continuous
  have hcomp : iteratedFDeriv ℝ k (fun p => planeValue μ (f (stripMap p))) (t, x) =
      (iteratedFDeriv ℝ k (fun z => planeValue μ (f z)) ζ).compContinuousLinearMap
        fun _ => stripMap := by
    have h := stripMap.iteratedFDerivWithin_comp_right
      ((planeValue μ).contDiff.comp_contDiffOn hfR) isOpen_strip.uniqueDiffOn hpre.uniqueDiffOn
      (x := (t, x)) hζ (i := k) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen k hpre hζ,
      iteratedFDerivWithin_of_isOpen k isOpen_strip hζ] at h
    exact h
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left
    (planeValue μ)
    (ha.restrict_scalars ℝ) le_rfl).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
    (by positivity)).trans_eq ?_
  ring

/-- The trajectory. -/
def logisticPath (t : ℝ) : FrameOneForm ballAtlas :=
  planeForm fun x => logistic (stripMap (t, x))

/-- The constant abelian form with the value `z`. -/
def constPlane (z : ℂ) : FrameOneForm ballAtlas :=
  planeForm fun _ => z

theorem stripMap_mem_strip {t : ℝ} {x : Coord 3} (hx : x ∈ ball (0 : Coord 3) 1) :
    stripMap (t, x) ∈ strip := by
  show |(stripMap (t, x)).im| < _
  rw [stripMap_im]
  have := lt_of_le_of_lt (PiLp.norm_apply_le x 2) (mem_ball_zero_iff.1 hx)
  rw [Real.norm_eq_abs] at this
  linarith [Real.pi_gt_three]

theorem contDiffOn_logistic_stripMap :
    ContDiffOn ℝ ∞ (fun p => logistic (stripMap p)) (univ ×ˢ ball (0 : Coord 3) 1) :=
  ((differentiableOn_logistic.contDiffOn isOpen_strip).restrict_scalars ℝ).comp
    stripMap.contDiff.contDiffOn fun _ hp => stripMap_mem_strip hp.2

/-- The curvature of an abelian form. -/
theorem vectorField_planeForm {f : Coord 3 → ℂ} {D : Coord 3 →L[ℝ] ℂ} {x : Coord 3}
    (hx : x ∈ ball (0 : Coord 3) 1) (hf : HasFDerivAt f D x) (μ : Fin 3) :
    vectorField ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift (planeForm f) () x μ =
      ![planeValue 2 (D (EuclideanSpace.single 1 1)) - planeValue 1 (D (EuclideanSpace.single 2 1)),
        planeValue 0 (D (EuclideanSpace.single 2 1)) - planeValue 2 (D (EuclideanSpace.single 0 1)),
        planeValue 1 (D (EuclideanSpace.single 0 1)) -
          planeValue 0 (D (EuclideanSpace.single 1 1))] μ := by
  have hp : ∀ a b, pderiv a (fun y => planeForm f () y b) x =
      planeValue b (D (EuclideanSpace.single a 1)) := fun a b => by
    rw [pderiv, Filter.EventuallyEq.fderiv_eq (f := fun y => planeValue b (f y))
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => planeForm_apply f hy b),
      (show HasFDerivAt (fun y => planeValue b (f y)) _ x from
        (planeValue b).hasFDerivAt.comp x hf).fderiv]
    rfl
  have hF : ∀ a b, curvature (planeForm f) () x a b =
      planeValue b (D (EuclideanSpace.single a 1)) - planeValue a (D (EuclideanSpace.single b 1)) :=
    fun a b => by
      have hc : planeForm f () x a * planeForm f () x b =
          planeForm f () x b * planeForm f () x a := by
        simp only [planeForm_apply f hx, planeValue, ContinuousLinearMap.smulRight_apply]
        refine ContinuousLinearMap.ext fun v => ?_
        simp [mul_apply_eq_comp, smul_smul, mul_comm]
      simp [curvature, hp, hc]
  show starTwo ballMetric (curvature (planeForm f)) () x μ + _ = _
  rw [gradient_nil_eq]
  fin_cases μ <;> simp [starTwo, ballMetric, hF, Matrix.one_apply, zero_smul_end] <;> rfl

/-- The constant abelian forms are critical. -/
theorem constPlane_mem_criticalSet (z : ℂ) :
    constPlane z ∈ criticalForms ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift :=
  ⟨isConnection_planeForm contDiffOn_const, fun i x hx => funext fun μ => by
    obtain ⟨⟩ := i
    rw [constPlane, vectorField_planeForm hx (hasFDerivAt_const z x)]
    fin_cases μ <;> simp⟩

/-- The logistic path is a trajectory from `J dx₀` to `0`: it leaves its first end as time tends to
minus infinity. -/
theorem isFlowLine_logisticPath :
    IsFlowLine ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift (constPlane 1)
      (constPlane 0) logisticPath := by
  have hs : ∀ t, ContDiffOn ℝ ∞ (fun x => logistic (stripMap (t, x))) (ball (0 : Coord 3) 1) :=
    fun t => contDiffOn_logistic_stripMap.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x hx => ⟨mem_univ t, hx⟩
  refine ⟨fun t => isConnection_planeForm (hs t), fun i μ => ?_, fun t i μ x hx => ?_, ?_, ?_⟩
  · exact ((planeValue μ).contDiff.comp_contDiffOn contDiffOn_logistic_stripMap).congr
      fun p hp => planeForm_apply _ hp.2 μ
  · obtain ⟨⟩ := i
    set ζ := stripMap (t, x) with hζ
    obtain ⟨c, hc⟩ : ∃ c, HasDerivAt logistic c ζ :=
      ⟨_, (differentiableOn_logistic.differentiableAt
        (isOpen_strip.mem_nhds (stripMap_mem_strip hx))).hasDerivAt⟩
    have hp := hc.hasFDerivAt.restrictScalars ℝ
    have hX := hp.comp x (stripMap.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
    have hT := ((planeValue μ).hasFDerivAt.comp t (hp.comp t
      (stripMap.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)))).hasDerivAt
    have e : (fun s => logisticPath s () x μ) =
        fun s => planeValue μ (logistic (stripMap (s, x))) :=
      funext fun s => planeForm_apply _ hx μ
    rw [e, show deriv (fun s => planeValue μ (logistic (stripMap (s, x)))) t = _ from hT.deriv]
    erw [vectorField_planeForm hx hX]
    fin_cases μ <;> simp [planeValue, stripMap]
  · refine ⟨1, one_pos, fun i C _ hC k => ?_⟩
    have hb : ∀ ζ ∈ strip, ‖logistic ζ - 1‖ ≤ Real.exp (1 * ζ.re) := fun ζ h => by
      simpa using norm_logistic_sub_one_le h
    choose c hc using fun μ =>
      norm_iteratedFDeriv_planeValue_le (differentiableOn_logistic.sub_const 1) hb μ k
    refine ⟨∑ μ, |c μ|, fun t ht x hx => ⟨by simp; positivity, fun μ => ?_⟩⟩
    obtain ⟨⟩ := i
    have hev : (fun p : ℝ × Coord 3 => (logisticPath p.1 - constPlane 1) () p.2 μ) =ᶠ[𝓝 (t, x)]
        fun p => planeValue μ (logistic (stripMap p) - 1) :=
      eventually_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ t, hC hx⟩)
        fun p hp => by
          show planeForm _ () p.2 μ - planeForm _ () p.2 μ = _
          rw [planeForm_apply _ hp.2, planeForm_apply _ hp.2]
          exact ((planeValue μ).map_sub _ _).symm
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
    refine (hc μ t x (hC hx)).trans ?_
    rw [show (-1 : ℝ) * |t| = 1 * t by rw [abs_of_nonpos ht]; ring]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun ν _ => abs_nonneg (c ν)) (Finset.mem_univ μ))) (Real.exp_pos _).le
  · refine ⟨1, one_pos, fun i C _ hC k => ?_⟩
    have hb : ∀ ζ ∈ strip, ‖logistic ζ‖ ≤ Real.exp (-1 * ζ.re) := fun ζ h => by
      simpa using norm_logistic_le h
    choose c hc using fun μ =>
      norm_iteratedFDeriv_planeValue_le differentiableOn_logistic hb μ k
    refine ⟨∑ μ, |c μ|, fun t ht x hx => ⟨by simp; positivity, fun μ => ?_⟩⟩
    obtain ⟨⟩ := i
    have hev : (fun p : ℝ × Coord 3 => (logisticPath p.1 - constPlane 0) () p.2 μ) =ᶠ[𝓝 (t, x)]
        fun p => planeValue μ (logistic (stripMap p)) :=
      eventually_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ t, hC hx⟩)
        fun p hp => by
          show planeForm _ () p.2 μ - planeForm _ () p.2 μ = _
          rw [planeForm_apply _ hp.2, planeForm_apply _ hp.2, map_zero, sub_zero]
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
    refine (hc μ t x (hC hx)).trans ?_
    rw [show |t| = t from abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun ν _ => abs_nonneg (c ν)) (Finset.mem_univ μ))) (Real.exp_pos _).le

/-- The two ends differ. -/
theorem constPlane_one_ne_zero : constPlane 1 ≠ constPlane 0 := fun h => by
  have e := congrFun (congrFun (congrFun h ()) 0) 0
  rw [constPlane, constPlane, planeForm_apply _ (mem_ball_self one_pos),
    planeForm_apply _ (mem_ball_self one_pos)] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [planeValue, generator, ofMatrix_apply] at this

/-- It is no trajectory from `0` to `J dx₀`: the two ends of a trajectory are not
interchangeable. -/
theorem not_isFlowLine_logisticPath_swap :
    ¬ IsFlowLine ballMetric ([] : Perturbation ballAtlas univ ∅) ballLift (constPlane 0)
      (constPlane 1) logisticPath := fun h =>
  constPlane_one_ne_zero (ends_unique_of_isFlowLine (isConnection_planeForm contDiffOn_const)
    (isConnection_planeForm contDiffOn_const) (isConnection_planeForm contDiffOn_const)
    (isConnection_planeForm contDiffOn_const) isFlowLine_logisticPath h).1

end GaugeAnalysis.FlowEnds

end
