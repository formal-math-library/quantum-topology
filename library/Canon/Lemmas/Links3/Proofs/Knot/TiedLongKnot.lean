import Canon.Bridge.Proofs.Knot.LongKnot.WindowReparam
import Canon.Lemmas.Links3.Proofs.Knot.LongKnotIsotopy
import Canon.Lemmas.Links3.Proofs.Knot.PrimeKnot
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Skein.RelKauffman.Frame
import Canon.Other.Proofs.Lemmas.Knot.Tie.CircleWindow
import Canon.Published3.Knot.TiedLongKnot

/-!
# Tying a long knot into a knot

The proof ties a long knot into the end of an ambient isotopy that straightens a short arc of the
knot, and shrinks the long knot first.  Officially the long knot is put, as it is, into any chart
that meets the knot in the first axis.  A knot that arises in the first way also arises in the
second one, and every knot that arises in the second way is isotopic to one that arises in the
first.

## Main results

* `isTiedInto_of_isTie`: tying in the sense of the proof is tying officially.
* `exists_isTie_iff`: up to isotopy both notions give the same knots.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.TiedLongKnot

open Canon.Tie (IsTie IsClear axis norm_axis smul_axis axis_injective contDiff_axis)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Space squeezed into a ball, with the factor `r` on the ball of radius `R`. -/
private theorem exists_squeeze {R W r : ℝ} (hR : 0 < R) (hr : 0 < r) (h : r * R < W) :
    ∃ (φ : E → E) (p : ℝ → ℝ), Injective φ ∧ ContDiff ℝ ∞ φ ∧ range φ = ball 0 W ∧
      (∀ x, 0 < (fderiv ℝ φ x).det) ∧ StrictMono p ∧ range p = Ioo (-W) W ∧
      (∀ v, φ (axis v) = axis (p v)) ∧ ∀ x, ‖x‖ ≤ R → φ x = r • x := by
  obtain ⟨ψ, σ, hψ, hσ, hb, hσψ, hψσ, hfix, hray⟩ :=
    Manifold.exists_radialSqueeze (E := E) (mul_nonneg hr.le hR.le) h
  have hφ : ContDiff ℝ ∞ fun x : E => ψ (r • x) := hψ.comp (contDiff_id.const_smul r)
  have hlin : ∀ x : E, ‖x‖ ≤ R → ψ (r • x) = r • x := fun x hx => hfix _ <| by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hx hr.le
  have hinj : Injective fun x : E => ψ (r • x) := fun x y e =>
    smul_right_injective E hr.ne' ((hσψ _).symm.trans ((congrArg σ e).trans (hσψ _)))
  have hp (v : ℝ) : ∃ s, ψ (r • axis v) = axis s ∧ (0 < v → 0 < s) ∧ (v < 0 → s < 0) := by
    obtain ⟨k, hk, e⟩ := hray (r • axis v)
    refine ⟨k * (r * v), by rw [e, smul_axis, smul_axis], fun hv => by positivity, fun hv => ?_⟩
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hr hv)
  choose p hp hpos hneg using hp
  refine ⟨_, p, hinj, hφ, ?_, ?_, ?_, ?_, hp, hlin⟩
  · ext y
    rw [mem_ball_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hb _, fun hy => ⟨r⁻¹ • σ y, by simp [smul_smul, hr.ne', hψσ y hy]⟩⟩
  · have hd' (x : E) : HasFDerivAt (fun y : E => r • y) (r • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul r
    have hne : ∀ x, (fderiv ℝ (fun x : E => ψ (r • x)) x).det ≠ 0 := fun x h0 => by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (bot_lt_iff_ne_bot.1 (LinearMap.bot_lt_ker_of_det_eq_zero h0))
      have hd : DifferentiableAt ℝ σ (ψ (r • x)) := (hσ.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hb _)))
      have hc := hd.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt
      rw [show σ ∘ (fun x : E => ψ (r • x)) = fun y => r • y from funext fun y => hσψ _] at hc
      have h2 := DFunLike.congr_fun (hc.unique (hd' x)) v
      have h3 : fderiv ℝ (fun x : E => ψ (r • x)) x v = 0 := hv
      rw [ContinuousLinearMap.comp_apply, h3, map_zero] at h2
      exact smul_ne_zero hr.ne' hv0 h2.symm
    have h0 : 0 < (fderiv ℝ (fun x : E => ψ (r • x)) 0).det := by
      have h1 : (fun x : E => ψ (r • x)) =ᶠ[𝓝 0] fun x => r • x := by
        filter_upwards [closedBall_mem_nhds (0 : E) hR] with x hx
        exact hlin x (mem_closedBall_zero_iff.1 hx)
      rw [h1.fderiv_eq, (hd' 0).fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_id, mul_one]
      exact pow_pos hr _
    have hc : Continuous fun x => (fderiv ℝ (fun x : E => ψ (r • x)) x).det :=
      ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv (by simp))
    intro x
    by_contra! hle
    obtain ⟨y, -, hy⟩ := (isPreconnected_univ (α := E)).intermediate_value (mem_univ x)
      (mem_univ 0) hc.continuousOn ⟨hle, h0.le⟩
    exact hne y hy
  · have hc : Continuous p := by
      have h1 : p = fun v => ψ (r • axis v) 0 := funext fun v => by rw [hp]; simp [axis]
      rw [h1]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (hφ.continuous.comp (contDiff_axis (n := 0)).continuous)
    refine (hc.strictMono_of_inj fun v w e => axis_injective (hinj ?_)).resolve_right fun ha => ?_
    · simp only [hp, e]
    · have := ha (show (-1 : ℝ) < 1 by norm_num)
      linarith [hpos 1 one_pos, hneg (-1) (by norm_num)]
  · ext s
    rw [mem_Ioo, ← abs_lt]
    constructor
    · rintro ⟨v, rfl⟩
      rw [← norm_axis, ← hp]
      exact hb _
    · intro hs
      obtain ⟨k, hk, e⟩ := hray (σ (axis s))
      rw [hψσ _ (by rwa [norm_axis])] at e
      refine ⟨r⁻¹ * (k⁻¹ * s), axis_injective ?_⟩
      rw [← hp, smul_axis, mul_inv_cancel_left₀ hr.ne', ← smul_axis, e, inv_smul_smul₀ hk.ne',
        hψσ _ (by rwa [norm_axis])]
      exact e

/-- A map of space with positive Jacobian preserves the standard orientation. -/
private theorem preserves_of_det_pos {f : E → E} (h : ∀ x, 0 < (fderiv ℝ f x).det) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f := fun x => by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Manifold.basisFun_det_apply_single]
  exact h x

/-- An injective map of space with positive Jacobian is an open embedding. -/
private theorem isOpenEmbedding_of_det_pos {f : E → E} (hf : ContDiff ℝ ∞ f) (hi : Injective f)
    (h : ∀ x, 0 < (fderiv ℝ f x).det) : Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.continuous hi <|
    isOpenMap_of_hasStrictFDerivAt_equiv
      (f' := fun x => (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (h x).ne')
      fun x => hf.contDiffAt.hasStrictFDerivAt (by simp)

/-- Tying in the sense of the proof is tying officially. -/
theorem isTiedInto_of_isTie {K M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {J : Knot.LongKnot} {χ : Canon.AmbientIsotopy} {t₀ : ℝ}
    (h : IsTie K.toPeriodOneKnot χ t₀ J M.toPeriodOneKnot) :
    LongKnot.IsTiedInto (.euclidean 3) K J M := by
  obtain ⟨W, r, R, hc, hJ, hr, hW, hM⟩ := h
  have hW0 := hc.pos
  have hW2 := hc.le_half
  obtain ⟨φ, p, hφ, hφs, hφr, hφo, hp, hpr, hφp, hφR⟩ := exists_squeeze hJ.radius_pos hr hW
  have hπ := Real.two_pi_pos
  have hK (t : ℝ) : K 0 t = K.toPeriodOneKnot.curve (t / (2 * Real.pi)) := by
    rw [Knot.Link.toPeriodOneKnot_curve, mul_div_cancel₀ _ hπ.ne']
  have hM' (t : ℝ) : M 0 t = Canon.Tie.tieFun K.toPeriodOneKnot χ t₀ W r J (t / (2 * Real.pi)) := by
    rw [← hM, Knot.Link.toPeriodOneKnot_curve, mul_div_cancel₀ _ hπ.ne']
  have hpi (v : ℝ) : invFun p (p v) = v := leftInverse_invFun hp.injective v
  have hpR (v : ℝ) (hv : |v| ≤ R) : p v = r * v := axis_injective <| by
    rw [← hφp, hφR _ (by rwa [norm_axis]), smul_axis]
  have hs : ContDiff ℝ ∞ fun x => χ.toFun 1 (φ x) := (χ.smooth_at 1).comp hφs
  have hd (x : E) : 0 < (fderiv ℝ (fun x => χ.toFun 1 (φ x)) x).det := by
    have h1 := ((χ.smooth_at 1).differentiable (by simp) (φ x)).hasFDerivAt.comp x
      (hφs.differentiable (by simp) x).hasFDerivAt
    rw [show (fun x => χ.toFun 1 (φ x)) = χ.toFun 1 ∘ φ from rfl, h1.fderiv]
    exact (mul_pos (χ.det_fderiv_pos 1 _) (hφo x)).trans_eq (LinearMap.det_comp _ _).symm
  have hm {t : ℝ} (ht : t ∈ Ioo (2 * Real.pi * (t₀ - W)) (2 * Real.pi * (t₀ + W))) :
      t / (2 * Real.pi) - t₀ ∈ Ioo (-W) W := by
    constructor
    · have := (lt_div_iff₀' hπ).2 ht.1
      linarith
    · have := (div_lt_iff₀' hπ).2 ht.2
      linarith
  refine ⟨fun x => χ.toFun 1 (φ x), 2 * Real.pi * (t₀ - W), 2 * Real.pi * (t₀ + W),
    fun t => invFun p (t / (2 * Real.pi) - t₀), isOpenEmbedding_of_det_pos hs
      ((χ.injective_at 1).comp hφ) hd, hs.contMDiff, preserves_of_det_pos hd,
      fun t ht t' ht' htt => ?_, fun v _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v, hv⟩ := hpr.symm ▸ hm ht
    obtain ⟨v', hv'⟩ := hpr.symm ▸ hm ht'
    show invFun p _ < invFun p _
    rw [← hv, ← hv', hpi, hpi, ← hp.lt_iff_lt, hv, hv']
    exact sub_lt_sub_right (div_lt_div_of_pos_right htt hπ) _
  · have hv : p v ∈ Ioo (-W) W := hpr ▸ mem_range_self v
    refine ⟨2 * Real.pi * (t₀ + p v), ⟨?_, ?_⟩, ?_⟩
    · exact mul_lt_mul_of_pos_left (by linarith [hv.1]) hπ
    · exact mul_lt_mul_of_pos_left (by linarith [hv.2]) hπ
    · show invFun p _ = _
      rw [mul_div_cancel_left₀ _ hπ.ne', add_sub_cancel_left, hpi]
  · obtain ⟨v, hv⟩ := hpr.symm ▸ hm ht
    show K 0 t = χ.toFun 1 (φ (Knot.LongKnot.line (invFun p _))) ∧
      M 0 t = χ.toFun 1 (φ (J (invFun p _)))
    have ht' : t / (2 * Real.pi) = t₀ + p v := by linarith
    have hpW : |p v| < W := abs_lt.2 (hv ▸ hm ht)
    rw [← hv, hpi, LongKnotIsotopy.line_eq_axis, hφp, hc.eq_curve _ hpW.le, hK, hM', ht',
      Canon.Tie.tieFun, Canon.Knot.replaceFun_of_mem hW2 0 (by simpa using hpW)]
    refine ⟨rfl, congrArg _ ?_⟩
    rw [add_sub_cancel_left, Int.cast_zero, sub_zero]
    rcases lt_or_ge |v| R with hvR | hvR
    · rw [hφR _ (hJ.norm_lt v hvR).le, hpR v hvR.le, mul_div_cancel_left₀ _ hr.ne']
    · have h1 : R ≤ |p v / r| := by
        rw [abs_div, abs_of_pos hr, le_div_iff₀ hr, mul_comm]
        rcases le_abs.1 hvR with h | h
        · refine le_abs.2 (.inl ?_)
          rw [← hpR R (abs_of_pos hJ.radius_pos).le]
          exact hp.monotone h
        · refine le_abs.2 (.inr ?_)
          have := hp.monotone (show v ≤ -R by linarith)
          rw [hpR (-R) (by rw [abs_neg, abs_of_pos hJ.radius_pos])] at this
          linarith
      rw [hJ.eq_axis v hvR, hJ.eq_axis _ h1, hφp, smul_axis, mul_div_cancel₀ _ hr.ne']
  · have h1 : W ≤ |Canon.Knot.offset t₀ (t / (2 * Real.pi))| := by
      have hl := (le_div_iff₀' hπ).2 ht.1
      have hu : t / (2 * Real.pi) ≤ t₀ - W + 1 := (div_le_iff₀' hπ).2 (by linarith [ht.2])
      rw [Canon.Knot.offset]
      set n := round (t / (2 * Real.pi) - t₀)
      by_contra! hn
      obtain ⟨hn1, hn2⟩ := abs_lt.1 hn
      have h0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) < 1 := by linarith
      norm_cast at h0 h1
      omega
    rw [hK, hM', Canon.Tie.tieFun, Canon.Knot.replaceFun, if_neg h1.not_gt]
    refine ⟨?_, rfl⟩
    rintro ⟨y, hy⟩
    have h2 : ‖φ y‖ < W := mem_ball_zero_iff.1 (hφr ▸ mem_range_self y)
    exact h1.not_gt ((hc.abs_offset h2.le hy.symm).trans_lt h2)

/-- If a curve runs along another one with an increasing parameter, then this parameter is a
diffeomorphism. -/
private theorem exists_smooth_inverse {k g : ℝ → E} (hk : ContDiff ℝ ∞ k) (hk' : ∀ t, deriv k t ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, deriv g t ≠ 0) (hgi : Injective g) {a b : ℝ} {u : ℝ → ℝ}
    (hu : StrictMonoOn u (Ioo a b)) (hus : SurjOn u (Ioo a b) univ)
    (h : ∀ t ∈ Ioo a b, k t = g (u t)) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 < deriv w x) ∧ ∀ x, w x ∈ Ioo a b ∧ u (w x) = x := by
  choose w hw hwu using fun x : ℝ => hus (mem_univ x)
  have hwm : StrictMono w := fun x y hxy => by
    rwa [← hu.lt_iff_lt (hw x) (hw y), hwu, hwu]
  have hwc : Continuous w := by
    have hs : Surjective fun x => (⟨w x, hw x⟩ : Ioo a b) := fun t =>
      ⟨u t, Subtype.ext (hu.injOn (hw _) t.2 (hwu _))⟩
    exact continuous_subtype_val.comp (StrictMono.orderIsoOfSurjective
      (fun x => (⟨w x, hw x⟩ : Ioo a b)) (fun _ _ h => hwm h) hs).continuous
  have key (x : ℝ) : ContDiffAt ℝ ∞ w x ∧ deriv w x ≠ 0 := by
    have hx : g x = k (w x) := by rw [h _ (hw x), hwu]
    obtain ⟨ψ, hψ, hψx, hψd, hψk⟩ := MonotoneInterpolation.exists_local_reparam
      (.of_forall fun t => hg.contDiffAt) (.of_forall fun t => hk.contDiffAt) hx (hg' x) (hk' _)
      (J := univ) uniqueDiffWithinAt_univ fun U hU => by
        rw [nhdsWithin_univ]
        filter_upwards [hwc.continuousAt hU] with y hy
        exact ⟨w y, hy, by rw [h _ (hw y), hwu]⟩
    rw [nhdsWithin_univ] at hψk
    have he : w =ᶠ[𝓝 x] ψ := by
      filter_upwards [hψk, hψ.self_of_nhds.continuousAt (isOpen_Ioo.mem_nhds (hψx ▸ hw x))]
        with y hy hyI
      rw [h _ hyI] at hy
      exact hu.injOn (hw y) hyI ((hwu y).trans (hgi hy).symm)
    exact ⟨hψ.self_of_nhds.congr_of_eventuallyEq he, he.deriv_eq ▸ hψd⟩
  exact ⟨w, contDiff_iff_contDiffAt.2 fun x => (key x).1,
    fun x => hwm.monotone.deriv_nonneg.lt_of_ne' (key x).2, fun x => ⟨hw x, hwu x⟩⟩

/-- A chart of space agrees on a ball with the end of an ambient isotopy. -/
private theorem exists_ambientIsotopy_eq {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (hi : Injective φ)
    (hd : ∀ x, 0 < (fderiv ℝ φ x).det) {S c : ℝ} (hS : 0 < S) (hc : 0 < c) :
    ∃ χ : Canon.AmbientIsotopy, ∀ x, c * ‖x‖ ≤ S → χ.toFun 1 x = φ (c • x) := by
  have hs : ContDiff ℝ ∞ fun x => φ (S • x) := hφ.comp (contDiff_id.const_smul S)
  have hD (x : E) : fderiv ℝ (fun x => φ (S • x)) x = S • fderiv ℝ φ (S • x) := by
    have h1 : HasFDerivAt (fun x : E => S • x) (S • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul S
    have h2 := (hφ.differentiable (by simp) (S • x)).hasFDerivAt.comp x h1
    rw [show (fun x => φ (S • x)) = φ ∘ fun x => S • x from rfl, h2.fderiv]
    ext v
    simp
  have hD' (x : E) : 0 < (fderiv ℝ (fun x => φ (S • x)) x).det := by
    rw [hD, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos hS _) (hd _)
  obtain ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', hinv⟩, -⟩, he⟩ := Manifold.exists_supportedFamily_eqOn_ball
    isOpen_univ (subset_univ _) hs.contDiffOn
    (hi.comp (smul_right_injective E hS.ne')).injOn
    (fun x _ => ((fderiv ℝ _ x).toContinuousLinearEquivOfDetNeZero (hD' x).ne').bijective) (hD' 0)
  obtain ⟨A, hA, -⟩ := Canon.Tie.exists_dilation (div_pos hc hS)
  refine ⟨A.trans ⟨Θ, Θ', hΘ, hΘ', fun t x => (hinv t x).1, fun t x => (hinv t x).2, hΘ0⟩,
    fun x hx => ?_⟩
  show Θ 1 (A.toFun 1 x) = _
  rw [hA, (eventually_nhdsSet_iff_forall.1 he _ ?_).self_of_nhds, smul_smul,
    mul_div_cancel₀ _ hS.ne']
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_one hS]
  exact hx

/-- What comes from tying a long knot into a knot officially is isotopic to a knot that comes from
tying it in the sense of the proof. -/
theorem exists_isTie_of_isTiedInto {K M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {J : Knot.LongKnot} (h : LongKnot.IsTiedInto (.euclidean 3) K J M) :
    ∃ χ t₀ M', IsTie K.toPeriodOneKnot χ t₀ J M' ∧ M'.type = M.toPeriodOneKnot.type := by
  obtain ⟨φ, a, b, u, hφ, hφs, hφo, hu, hus, hin, hout⟩ := h
  have hπ := Real.two_pi_pos
  have hφs' : ContDiff ℝ ∞ φ := hφs.contDiff
  have hφd (x : E) : 0 < (fderiv ℝ φ x).det :=
    Manifold.Orientation.det_pos_of_preservesAt_euclidean (hφo x)
  -- the arc is shorter than a period
  have hab : b ≤ a + 2 * Real.pi := by
    by_contra! hb
    have h1 : (a + (b - 2 * Real.pi)) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h2 : (a + (b - 2 * Real.pi)) / 2 + 2 * Real.pi ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h3 := (hin _ h2).1
    rw [K.periodic, (hin _ h1).1, LongKnotIsotopy.line_eq_axis] at h3
    linarith [hu.injOn h1 h2 (axis_injective (hφ.injective h3))]
  set K₁ := K.toPeriodOneKnot with hK₁
  set M₁ := M.toPeriodOneKnot with hM₁
  -- the parameters of the axis along the knot
  have hI {t : ℝ} :
      t ∈ Ioo (a / (2 * Real.pi)) (b / (2 * Real.pi)) ↔ 2 * Real.pi * t ∈ Ioo a b := by
    rw [mem_Ioo, mem_Ioo, div_lt_iff₀' hπ, lt_div_iff₀' hπ]
  have hφ0 (t : ℝ) : deriv (fun x => φ (axis x)) t ≠ 0 := by
    have h1 := (hφs'.differentiable (by simp) (axis t)).hasFDerivAt.comp_hasDerivAt t
      (Canon.Tie.hasDerivAt_axis t)
    rw [show (fun x => φ (axis x)) = φ ∘ axis from rfl, h1.deriv]
    intro h0
    have h2 := ((fderiv ℝ φ (axis t)).toContinuousLinearEquivOfDetNeZero (hφd _).ne').injective
      (h0.trans (map_zero _).symm)
    exact one_ne_zero (axis_injective (h2.trans Canon.Tie.axis_zero.symm))
  obtain ⟨w, hw, hwd, hwu⟩ := exists_smooth_inverse (k := K₁.curve) (g := fun x => φ (axis x))
    (u := fun t => u (2 * Real.pi * t)) K₁.contDiff_curve K₁.deriv_curve_ne_zero
    (hφs'.comp contDiff_axis) hφ0 (hφ.injective.comp axis_injective)
    (fun s hs t ht hst => hu (hI.1 hs) (hI.1 ht) (mul_lt_mul_of_pos_left hst hπ))
    (fun x _ => by
      obtain ⟨t, ht, e⟩ := hus (mem_univ x)
      have h1 : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ _ hπ.ne'
      exact ⟨t / (2 * Real.pi), hI.2 (by rwa [h1]), by simp only [h1, e]⟩)
    fun t ht => by
      rw [hK₁, Knot.Link.toPeriodOneKnot_curve, (hin _ (hI.1 ht)).1, LongKnotIsotopy.line_eq_axis]
  have hKw (x : ℝ) : K₁.curve (w x) = φ (axis x) := by
    rw [hK₁, Knot.Link.toPeriodOneKnot_curve, (hin _ (hI.1 (hwu x).1)).1, (hwu x).2,
      LongKnotIsotopy.line_eq_axis]
  have hMw (x : ℝ) : M₁.curve (w x) = φ (J x) := by
    rw [hM₁, Knot.Link.toPeriodOneKnot_curve, (hin _ (hI.1 (hwu x).1)).2, (hwu x).2]
  have hcases (s : ℝ) : (∃ (n : ℤ) (x : ℝ), s = w x + n) ∨
      K₁.curve s ∉ range φ ∧ M₁.curve s = K₁.curve s := by
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ioc hπ (2 * Real.pi * s) a
    simp only [zsmul_eq_mul] at hn
    rcases lt_or_ge (2 * Real.pi * s - n * (2 * Real.pi)) b with hb | hb
    · refine .inl ⟨n, u (2 * Real.pi * s - n * (2 * Real.pi)), ?_⟩
      have h1 := hu.injOn (hI.1 (hwu (u (2 * Real.pi * s - n * (2 * Real.pi)))).1) ⟨hn.1, hb⟩
        (hwu _).2
      refine mul_left_cancel₀ hπ.ne' ?_
      rw [mul_add, h1]
      ring
    · refine .inr ?_
      have h1 := hout _ ⟨hb, hn.2⟩
      rwa [(K.periodic 0).sub_int_mul_eq, (M.periodic 0).sub_int_mul_eq] at h1
  -- the radius of the long knot
  obtain ⟨R, -, hJ⟩ := Canon.Tie.exists_radius (L := fun _ => J) (R₀ := J.eq_line'.choose)
    (J.contDiff'.comp contDiff_snd) (fun _ s hs => by
      rw [J.eq_line'.choose_spec s hs, LongKnotIsotopy.line_eq_axis]) (fun _ _ => J.deriv_ne_zero')
    (fun _ _ => J.injective')
  replace hJ := hJ 0 (left_mem_Icc.2 zero_le_one)
  have hR := hJ.radius_pos
  -- the knots with the parameters of the axis
  set c := 4 * (R + 1) with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨h, hh⟩ := Canon.CircleReparam.exists_eq_on (φ := fun s => w (c * s))
    (hw.comp (contDiff_const.mul contDiff_id)) (fun t => by
      have h1 : HasDerivAt (fun s => w (c * s)) (deriv w (c * t) * (c * 1)) t :=
        (hw.differentiable (by simp) (c * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)
      rw [h1.deriv]
      exact mul_pos (hwd _) (by linarith)) (a := -(1 / 4)) (b := 1 / 4) (by norm_num)
    (by norm_num) (by
      have h1 := (hwu (c * (1 / 4))).1.2
      have h2 := (hwu (c * -(1 / 4))).1.1
      have h3 : b / (2 * Real.pi) ≤ a / (2 * Real.pi) + 1 := by
        rw [div_add_one hπ.ne']
        exact div_le_div_of_nonneg_right hab hπ.le
      linarith)
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_eq hφs' hφ.injective hφd (S := R + 1) (by linarith) hc0
  have hχ' (x : E) (hx : ‖x‖ ≤ 1 / 4) : χ.toFun 1 x = φ (c • x) := hχ x (by rw [hc]; nlinarith)
  have hh' (s : ℝ) (hs : |s| ≤ 1 / 4) : h.toFun s = w (c * s) := hh s (abs_le.1 hs)
  have ho {t x : ℝ} {n : ℤ} (ht : h.toFun t = w x + n) (hx : |x| ≤ R + 1) :
      Canon.Knot.offset 0 t = x / c := by
    have h1 : |x / c| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0, hc]
      linarith
    have h2 : t = x / c + n := h.strictMono.injective <| by
      rw [ht, h.map_add_int, hh' _ h1, mul_div_cancel₀ _ hc0.ne']
    rw [Canon.Knot.offset_eq n] <;> rw [h2, sub_zero, add_sub_cancel_right]
    linarith
  have hclear : IsClear (K₁.reparam h) χ 0 (1 / 4) := by
    refine ⟨by norm_num, by norm_num, fun s hs => ?_, fun x t hx he => ?_⟩
    · rw [zero_add, Canon.Knot.reparam_curve, hh' s hs, hKw, hχ' _ (by rwa [norm_axis]), smul_axis]
    · rw [Canon.Knot.reparam_curve, hχ' x hx] at he
      rcases hcases (h.toFun t) with ⟨n, y, hy⟩ | hn
      · have h1 : axis y = c • x := hφ.injective <| by
          rw [← he, hy, ← hKw]
          simpa using (K₁.periodic_curve.int_mul n (w y)).symm
        have h2 : |y| ≤ R + 1 := by
          rw [← norm_axis, h1, norm_smul, Real.norm_of_nonneg hc0.le, hc]
          nlinarith
        rw [ho hy h2, div_eq_inv_mul, ← smul_axis, h1, inv_smul_smul₀ hc0.ne']
      · exact absurd ⟨_, he.symm⟩ hn.1
  have htie : IsTie (K₁.reparam h) χ 0 J (M₁.reparam h) := by
    have hRc : c⁻¹ * R < 1 / 4 := by
      rw [inv_mul_lt_iff₀ hc0, hc]
      linarith
    refine ⟨1 / 4, c⁻¹, R, hclear, hJ, inv_pos.2 hc0, hRc, funext fun t => ?_⟩
    rw [Canon.Tie.tieFun, Canon.Knot.replaceFun]
    split_ifs with h1
    · rw [← (M₁.reparam h).curve_add_offset 0 t, zero_add, Canon.Knot.reparam_curve, hh' _ h1.le,
        hMw, hχ' _ (hJ.norm_smul_lt (inv_pos.2 hc0) hRc h1).le, smul_inv_smul₀ hc0.ne',
        div_inv_eq_mul, mul_comm]
    · rw [Canon.Knot.reparam_curve, Canon.Knot.reparam_curve]
      rcases hcases (h.toFun t) with ⟨n, y, hy⟩ | hn
      · have hy' : R ≤ |y| := by
          by_contra! h2
          rw [ho hy (by linarith), abs_div, abs_of_pos hc0, div_lt_iff₀ hc0, hc] at h1
          linarith
        have h3 := M₁.periodic_curve.int_mul n (w y)
        have h4 := K₁.periodic_curve.int_mul n (w y)
        rw [mul_one] at h3 h4
        rw [hy, h3, h4, hMw, hKw, hJ.eq_axis y hy']
      · exact hn.2
  obtain ⟨ψ, hψ⟩ := Canon.Tie.exists_isotopy_curve (K₁.isIsotopic_reparam h).symm 0
  obtain ⟨M', hM', he⟩ := htie.transport hψ
  exact ⟨_, _, M', hM', he.symm.trans (Canon.Knot.type_eq_iff.2 (M₁.isIsotopic_reparam h)).symm⟩

/-- **Tying agrees up to isotopy**: a knot is isotopic to one got by tying the long knot `J` into a
chart of `K` in the sense of the proof exactly when it is isotopic to one got by tying `J` into `K`
officially. -/
theorem exists_isTie_iff {K M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {J : Knot.LongKnot} :
    (∃ (χ : _) (t₀ : ℝ) (M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      IsTie K.toPeriodOneKnot χ t₀ J M'.toPeriodOneKnot ∧ M'.IsotopicB M) ↔
        ∃ M', LongKnot.IsTiedInto (.euclidean 3) K J M' ∧ M'.IsotopicB M := by
  constructor
  · rintro ⟨χ, t₀, M', h, hM⟩
    exact ⟨M', isTiedInto_of_isTie h, hM⟩
  · rintro ⟨M', h, hM⟩
    obtain ⟨χ, t₀, M₁, h₁, he⟩ := exists_isTie_of_isTiedInto h
    obtain ⟨M₂, rfl⟩ := exists_toPeriodOneKnot_eq M₁
    exact ⟨χ, t₀, M₂, h₁, (Knot.Link.type_toPeriodOneKnot_eq_iff.1 he).trans hM⟩

end Published3.Links.TiedLongKnot
