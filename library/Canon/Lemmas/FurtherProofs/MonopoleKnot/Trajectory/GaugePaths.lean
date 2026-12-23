/-
Paths of infinitesimal gauge transformations along a flow line of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Orthogonal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families

/-!
# Gauge directions along a flow line

The linearised flow equation along a flow line takes a path of gauge directions to the gauge
directions of its velocity, and the adjoint of the infinitesimal action commutes with the adjoint
equation.

## Main results

* `FurtherProofs.MonopoleKnot.pairFlow_orbitDirection`: the linearised equation.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A convex function which tends to zero at both ends is not positive. -/
theorem nonpos_of_deriv2_nonneg {m m' m'' : ℝ → ℝ} (hm : ∀ t, HasDerivAt m (m' t) t)
    (hm' : ∀ t, HasDerivAt m' (m'' t) t) (h : ∀ t, 0 ≤ m'' t) (hl : Tendsto m atBot (𝓝 0))
    (hr : Tendsto m atTop (𝓝 0)) (t : ℝ) : m t ≤ 0 := by
  have h1 : ConvexOn ℝ univ m := convexOn_univ_of_deriv2_nonneg (fun t => (hm t).differentiableAt)
    (by
      rw [funext fun t => (hm t).deriv]
      exact fun t => (hm' t).differentiableAt) fun t => by
        rw [Function.iterate_succ_apply, Function.iterate_one, funext fun t => (hm t).deriv,
          (hm' t).deriv]
        exact h t
  have h2 : Tendsto (fun s => 1 / 2 * m (t + -s) + 1 / 2 * m (t + s)) atTop (𝓝 0) := by
    have h3 := ((hl.comp (tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot)).const_mul
      (1 / 2)).add ((hr.comp (tendsto_atTop_add_const_left _ t tendsto_id)).const_mul (1 / 2))
    rwa [mul_zero, add_zero] at h3
  refine ge_of_tendsto' h2 fun s => ?_
  have h3 : (1 / 2 : ℝ) • (t + -s) + (1 / 2 : ℝ) • (t + s) = t := by
    simp only [smul_eq_mul]
    ring
  have h4 := h1.2
  nth_rw 1 [← h3]
  exact h4 (mem_univ _) (mem_univ _) (by norm_num) (by norm_num) (by norm_num)

/-- The velocity of a multiple of a path of spinors. -/
theorem hasDerivAt_spinorSMul (n : Fin 3 → ℝ) (c : ℂ) {ψ : ℝ → ℍ[ℝ]} {ψ' : ℍ[ℝ]} {t : ℝ}
    (h : HasDerivAt ψ ψ' t) : HasDerivAt (fun s => spinorSMul n c (ψ s)) (spinorSMul n c ψ') t :=
  (h.mul_const _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The gauge directions of pairs and functions that converge smoothly. -/
theorem tendsToField_orbitDirection
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {l : Filter ℝ}
    {x : MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x)
    (h : TendsToField e.toFun l z x) {F : ℝ → Y → ℝ} {f : Y → ℝ}
    (hF : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F t)) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hFf : TendsSmoothly e.toFun l F f) :
    TendsToField e.toFun l (fun t => orbitDirection e.isFrame u (z t) (F t))
      (orbitDirection e.isFrame u x f) := by
  have hS := fun t => isSmoothField_orbitDirection (he := e.isFrame) (hF t) hn (hz t)
  have hS' := isSmoothField_orbitDirection (he := e.isFrame) hf hn hx
  have h1 := (tendsSmoothly_iff_isSupClose e.isFrame hF hf).1 hFf
  have hi := contMDiff_totalSpace_of_isLocalFrameOn e.isFrame
  refine ⟨(tendsSmoothly_iff_isSupClose e.isFrame (fun t => (hS t).1) hS'.1).2 fun k =>
    isSupClose_pi e.isFrame (fun t => (hS t).1) (fun _ => hS'.1) fun i =>
      ((h1 (k + 1)).frameDeriv e.isFrame hF (fun _ => hf) i).clm e.isFrame
        (fun t => contMDiff_frameDeriv (hi i) (hF t)) (fun _ => contMDiff_frameDeriv (hi i) hf)
          ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ),
    (tendsSmoothly_iff_isSupClose e.isFrame (fun t => (hS t).2) hS'.2).2 fun k => ?_⟩
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I 1 :=
    contMDiff_spinorSMul hn contMDiff_const contMDiff_const
  have h2 := tendsSmoothly_clm_apply e.isFrame (fun t => (hz t).2) hx.2
    (A := fun y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
      (spinorSMul (direction e.isFrame u y) Complex.I 1))
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hc) h.2
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', spinorSMul,
    one_mul] at h2
  have hs : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I (x.2 y) := fun hx =>
    contMDiff_spinorSMul hn contMDiff_const hx.2
  have h3 := (tendsSmoothly_iff_isSupClose e.isFrame (fun t => hs (hz t)) (hs hx)).1 h2 k
  obtain ⟨C, hC⟩ := h3.eventually_le_limit e.isFrame (fun t => hs (hz t)) (hs hx) isCompact_univ
  exact (h1 k).bilin e.isFrame hF (fun _ => hf) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun t => hs (hz t)) (fun _ => hs hx) h3 (.of_forall fun _ =>
      (ENNReal.coe_toNNReal (supSize_lt_top e.isFrame isCompact_univ hf).ne).ge) hC

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The gauge directions of a smooth path of functions along a smooth path of pairs. -/
theorem isSmoothFamily_orbitDirection
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hz : IsSmoothFamily z)
    {F : ℝ → Y → ℝ} (hF : FarTopology.InstantonClosed.IsSmoothFamily F) :
    IsSmoothFamily fun t => orbitDirection e.isFrame u (z t) (F t) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I 1 :=
    contMDiff_spinorSMul hn contMDiff_const contMDiff_const
  refine ⟨contMDiff_pi_space.2 fun k => contMDiff_const.mul
    (FarTopology.InstantonClosed.contMDiff_deriv_family e hF k), hF.smul ?_⟩
  refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff
    (hz.2.prodMk_space (hc.comp contMDiff_snd))).congr fun p => ?_
  simp [spinorSMul]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The linearised equation is additive. -/
theorem pairFlow_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hq : IsSmoothMap q) (hz : ∀ t, IsSmoothField (z t)) {h k : ℝ → MonopoleFloer.Field Y}
    (hh : IsSmoothFamily h) (hk : IsSmoothFamily k) (t : ℝ) :
    pairFlow e.isFrame u q z (fun t => h t + k t) t =
      pairFlow e.isFrame u q z h t + pairFlow e.isFrame u q z k t := by
  have h1 := timeDeriv_add_smul 1 hh hk 1 t
  rw [one_smul, one_smul] at h1
  rw [pairFlow, pairFlow, pairFlow, (isSmoothMap_gradient hn hq).fieldDerivative_add (hz t)
    (isSmoothField_slice hh t) (isSmoothField_slice hk t)]
  refine (congrArg (· + _) h1).trans ?_
  abel

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The velocity of a path of gauge directions. -/
theorem timeDeriv_orbitDirection (hz : IsSmoothFamily z) {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F) (t : ℝ) :
    timeDeriv 1 (fun t => orbitDirection e.isFrame u (z t) (F t)) t =
      orbitDirection e.isFrame u (z t) (fun y => deriv (fun s => F s y) t) +
        (0, fun y => F t y • spinorSMul (direction e.isFrame u y) Complex.I
          ((timeDeriv 1 z t).2 y)) := by
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => HasDerivAt.deriv (hasDerivAt_pi.2 fun k => ?_))
    (funext fun y => HasDerivAt.deriv ?_)
  · refine ((FarTopology.InstantonClosed.hasDerivAt_deriv_family e hF k t y).const_mul
      (-2)).congr_deriv ?_
    simp [orbitDirection]
  · refine ((FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y).smul
      (hasDerivAt_spinorSMul (direction e.isFrame u y) Complex.I
        (hasDerivAt_timeDeriv hz t y).2)).congr_deriv ?_
    exact add_comm _ _

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The velocity of the adjoint of the infinitesimal action along a path. -/
theorem hasDerivAt_orbitAdjoint {h : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hh : IsSmoothFamily h) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => orbitAdjoint e.isFrame u (z s) (h s) y)
      (orbitAdjoint e.isFrame u (z t) (timeDeriv 1 h t) y + ⟪spinorSMul (direction e.isFrame u y)
        Complex.I ((timeDeriv 1 z t).2 y), (h t).2 y⟫) t := by
  have h1 : ∀ i, FarTopology.InstantonClosed.IsSmoothFamily fun s y => (h s).1 y i := fun i =>
    contMDiff_pi_space.1 hh.1 i
  have h2 : ∀ i, HasDerivAt (fun s => frameDeriv e.toFun i (fun z => (h s).1 z i) y)
      (frameDeriv e.toFun i (fun z => (timeDeriv 1 h t).1 z i) y) t := fun i => by
    refine (FarTopology.InstantonClosed.hasDerivAt_deriv_family e (h1 i) i t y).congr_deriv ?_
    exact congrArg (frameDeriv e.toFun i · y) (funext fun z =>
      (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hh t z).1 i).deriv)
  have h3 := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h2 i).add
    ((hasDerivAt_pi.1 (hasDerivAt_timeDeriv hh t y).1 i).const_mul
      (frameDivergence e.isFrame i y))).const_mul (1 / 2 : ℝ)).add
    ((hasDerivAt_spinorSMul (direction e.isFrame u y) Complex.I
      (hasDerivAt_timeDeriv hz t y).2).inner ℝ (hasDerivAt_timeDeriv hh t y).2)
  refine h3.congr_deriv ?_
  simp only [orbitAdjoint]
  ring

/-- **Uniqueness for equations of second order**: a path `F` of functions with `∫ F F'' ≥ 0` is zero
if its norm tends to zero at both ends. -/
theorem eq_zero_of_integral_mul_nonneg {F F' F'' : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (hd : ∀ t y, HasDerivAt (fun s => F s y) (F' t y) t)
    (hd' : ∀ t y, HasDerivAt (fun s => F' s y) (F'' t y) t)
    (h0 : ∀ t, 0 ≤ ∫ y, F t y * F'' t y ∂frameVolume e.toFun)
    (hl : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) atBot (𝓝 0))
    (hr : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) atTop (𝓝 0)) : F = 0 := by
  have hs : ∀ {F F' : ℝ → Y → ℝ}, FarTopology.InstantonClosed.IsSmoothFamily F →
      (∀ t y, HasDerivAt (fun s => F s y) (F' t y) t) →
        FarTopology.InstantonClosed.IsSmoothFamily F' := fun {F F'} hF hd => by
    rw [show F' = fun t y => deriv (fun s => F s y) t from
      funext fun t => funext fun y => (hd t y).deriv.symm]
    exact FarTopology.InstantonClosed.contMDiff_timeDeriv hF
  have hF' := hs hF hd
  have hF'' := hs hF' hd'
  have hc : ∀ {F : ℝ → Y → ℝ}, FarTopology.InstantonClosed.IsSmoothFamily F → ∀ t,
      Continuous (F t) := fun hF t => (FarTopology.InstantonClosed.contMDiff_slice hF t).continuous
  have h1 := FarTopology.InstantonClosed.hasDerivAt_integral_family e (f := fun t y => F t y ^ 2)
    (f' := fun t y => 2 * (F t y * F' t y)) (fun t => (hc hF t).pow 2)
    (continuous_const.mul (hF.continuous.mul hF'.continuous)) fun t y =>
      ((hd t y).pow 2).congr_deriv (by simp; ring)
  have h2 := FarTopology.InstantonClosed.hasDerivAt_integral_family e
    (f := fun t y => 2 * (F t y * F' t y))
    (f' := fun t y => 2 * (F' t y * F' t y + F t y * F'' t y))
    (fun t => continuous_const.mul ((hc hF t).mul (hc hF' t)))
    (continuous_const.mul ((hF'.continuous.mul hF'.continuous).add
      (hF.continuous.mul hF''.continuous))) fun t y => ((hd t y).mul (hd' t y)).const_mul 2
  have hi : ∀ {F G : ℝ → Y → ℝ}, FarTopology.InstantonClosed.IsSmoothFamily F →
      FarTopology.InstantonClosed.IsSmoothFamily G → ∀ t,
        Integrable (fun y => F t y * G t y) (frameVolume e.toFun) := fun hF hG t =>
    integrable_frameVolume e.isFrame ((hc hF t).mul (hc hG t))
  have h3 := nonpos_of_deriv2_nonneg h1 h2 (fun t => by
    rw [integral_const_mul, integral_add (hi hF' hF' t) (hi hF hF'' t)]
    have h3 := h0 t
    have h4 : 0 ≤ ∫ y, F' t y * F' t y ∂frameVolume e.toFun :=
      integral_nonneg fun y => mul_self_nonneg _
    positivity) hl hr
  funext t
  have h4 : FarTopology.InstantonClosed.FrameFields.mk e.isFrame _
      (FarTopology.InstantonClosed.contMDiff_slice hF t) = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 (le_antisymm ((integral_congr_ae (ae_of_all _
      fun y => ?_)).trans_le (h3 t)) real_inner_self_nonneg)
    exact (sq (F t y)).symm
  exact congrArg DFunLike.coe h4

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The adjoint of the infinitesimal action is additive. -/
theorem orbitAdjoint_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {x h k : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h)
    (hk : IsSmoothField k) (y : Y) : orbitAdjoint e.isFrame u x (h + k) y =
      orbitAdjoint e.isFrame u x h y + orbitAdjoint e.isFrame u x k y :=
  congrFun (congrArg Prod.fst (pairHessian_add hn isSmoothMap_zero hx (w := (0, h)) (w' := (0, k))
    ⟨contMDiff_const, hh⟩ ⟨contMDiff_const, hk⟩)) y

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q)

include hu hu0 hq

/-- **The linearised equation on gauge directions** along a path of the flow. -/
theorem pairFlow_orbitDirection (hz : IsSmoothFamily z)
    (hflow : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u q (z t)) {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F) (t : ℝ) :
    pairFlow e.isFrame u q z (fun t => orbitDirection e.isFrame u (z t) (F t)) t =
      orbitDirection e.isFrame u (z t) fun y => deriv (fun s => F s y) t := by
  rw [pairFlow, timeDeriv_orbitDirection hz hF, fieldDerivative_gradient_orbitDirection
    (FarTopology.InstantonClosed.contMDiff_slice hF t) hu hu0 hq (isSmoothField_slice hz t), hflow,
    add_assoc]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  refine Prod.ext (add_zero _) (funext fun y => ?_)
  simp [spinorSMul]

/-- The adjoint of the infinitesimal action on the image of the derivative of the gradient. -/
theorem orbitAdjoint_fieldDerivative {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (y : Y) :
    orbitAdjoint e.isFrame u x (fieldDerivative (gradient e.isFrame u q) ![h] x) y =
      ⟪spinorSMul (direction e.isFrame u y) Complex.I ((gradient e.isFrame u q x).2 y), h.2 y⟫ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  have hD := isSmoothField_fieldDerivative hg hx hh
  set a : Y → ℝ := orbitAdjoint e.isFrame u x (fieldDerivative (gradient e.isFrame u q) ![h] x)
  set b : Y → ℝ := fun y => ⟪spinorSMul (direction e.isFrame u y) Complex.I
    ((gradient e.isFrame u q x).2 y), h.2 y⟫ with hb
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a :=
    (isSmoothExtended_pairHessian hn hq.smooth hx (w := (0, _)) ⟨contMDiff_const, hD⟩).1
  have hb' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b :=
    (contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
      ((contMDiff_spinorSMul hn contMDiff_const (isSmoothField_apply hg hx).2).prodMk_space hh.2)
  have hf := ha.sub hb'
  -- both sides have the same integral with their difference
  have h1 := fieldInner_orbitDirection (he := e.isFrame) hn hx hD hf
  rw [fieldInner_comm, fieldInner_fieldDerivative_gradient hu hu0 hq hx hh
    (isSmoothField_orbitDirection hf hn hx),
    fieldDerivative_gradient_orbitDirection hf hu hu0 hq hx, fieldInner_comm] at h1
  have h2 : ∫ y, (a y - b y) * b y ∂frameVolume e.toFun =
      ∫ y, (a y - b y) * a y ∂frameVolume e.toFun := by
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hb, real_inner_smul_left]
  have h3 : FarTopology.InstantonClosed.FrameFields.mk e.isFrame _ hf = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 ((integral_congr_ae (ae_of_all _ fun y => ?_)).trans
      ((integral_sub (integrable_frameVolume e.isFrame (hf.continuous.mul ha.continuous))
        (integrable_frameVolume e.isFrame (hf.continuous.mul hb'.continuous))).trans
          (sub_eq_zero.2 h2.symm)))
    exact (mul_sub (a y - b y) (a y) (b y)).symm ▸ rfl
  exact sub_eq_zero.1 (congrFun (congrArg DFunLike.coe h3) y)

omit hu hu0 hq in
/-- The equation `F'' = S* S F` along a path has no solutions that tend to zero at both ends. -/
theorem eq_zero_of_deriv2_eq_orbitAdjoint
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hz : ∀ t, IsSmoothField (z t))
    {F F' : ℝ → Y → ℝ} (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (hd : ∀ t y, HasDerivAt (fun s => F s y) (F' t y) t)
    (hd' : ∀ t y, HasDerivAt (fun s => F' s y)
      (orbitAdjoint e.isFrame u (z t) (orbitDirection e.isFrame u (z t) (F t)) y) t)
    (hl : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) atBot (𝓝 0))
    (hr : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) atTop (𝓝 0)) : F = 0 := by
  refine eq_zero_of_integral_mul_nonneg hF hd hd' (fun t => ?_) hl hr
  have hFt := FarTopology.InstantonClosed.contMDiff_slice hF t
  have hS := isSmoothField_orbitDirection hFt hn (hz t)
  rw [← fieldInner_orbitDirection hn (hz t) hS hFt]
  exact integral_nonneg fun y => add_nonneg real_inner_self_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun k _ => mul_self_nonneg _))

/-- **Solutions of the adjoint equation** `η' = S* κ`, `κ' = D κ + S η` along a path of the flow:
the function `η` is zero if it tends to zero at both ends. -/
theorem eq_zero_of_adjoint (hz : IsSmoothFamily z)
    (hflow : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u q (z t)) {η : ℝ → Y → ℝ}
    {κ : ℝ → MonopoleFloer.Field Y} (hη : FarTopology.InstantonClosed.IsSmoothFamily η)
    (hκ : IsSmoothFamily κ)
    (h1 : ∀ t y, HasDerivAt (fun s => η s y) (orbitAdjoint e.isFrame u (z t) (κ t) y) t)
    (h2 : ∀ t, timeDeriv 1 κ t = fieldDerivative (gradient e.isFrame u q) ![κ t] (z t) +
      orbitDirection e.isFrame u (z t) (η t))
    (hl : Tendsto (fun t => ∫ y, η t y ^ 2 ∂frameVolume e.toFun) atBot (𝓝 0))
    (hr : Tendsto (fun t => ∫ y, η t y ^ 2 ∂frameVolume e.toFun) atTop (𝓝 0)) : η = 0 := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  refine eq_zero_of_deriv2_eq_orbitAdjoint hn (isSmoothField_slice hz) hη h1 (fun t y => ?_) hl hr
  have hzt := isSmoothField_slice hz t
  have hκt := isSmoothField_slice hκ t
  have hD := isSmoothField_fieldDerivative hg hzt hκt
  have hS := isSmoothField_orbitDirection (FarTopology.InstantonClosed.contMDiff_slice hη t) hn hzt
  refine (hasDerivAt_orbitAdjoint hz hκ t y).congr_deriv ?_
  rw [h2, hflow, orbitAdjoint_add hn hzt hD hS, orbitAdjoint_fieldDerivative hu hu0 hq hzt hκt]
  simp only [spinorSMul, Prod.snd_neg, Pi.neg_apply, neg_mul, inner_neg_left]
  ring

end FurtherProofs.MonopoleKnot
