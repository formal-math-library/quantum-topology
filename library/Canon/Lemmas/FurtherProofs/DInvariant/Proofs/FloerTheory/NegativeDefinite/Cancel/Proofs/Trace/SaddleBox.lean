import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Box
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.SaddleField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Crossing.OrbitMap

/-!
# The box and the lines of the flow of a trace

The coordinates at the critical point, scaled down, are a narrow box of the flow on the interior,
and below the critical level the backward orbits run along the lines.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsSaddleField.exists_box`: the box.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsSaddleField.exists_flow_eq_of_line`:
  the orbit of a line. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Topology Manifold

open Canon (differential IsFlowOf)

open Canon.FlowHandle (boxDomain boxFlow boxFlow_apply IsFlowBox isOpen_boxDomain)

open HandleCalculus (IsNarrowBox)
open FurtherProofs.DInvariant.HandleCalculus (orbitMap)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {N N' : BordismB.ClosedOrientedManifold 3} {τ : Circle × ℂ → N.carrier}
  {ψ : N.carrier → N'.carrier} {V : BordismB N N'} {F : BordismB.AdaptedMorseFunction V} {δ : ℝ}
  {Z : V.carrier → EuclideanSpace ℝ (Fin 4)} {L : ℝ × N.carrier → V.carrier}
  {e : ℂ × ℂ → V.carrier} {r : ℝ} (h : IsTraceFlow τ ψ V F δ Z L e r)
  {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U] {ι : U → V.carrier} {oU : Manifold.Orientation (𝓡 4) U}
  {X : U → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → U → U}

/-- The times at which a point of the box stays in it form an interval. -/
theorem ordConnected_boxTimes (q : ℂ × ℂ) :
    {s : ℝ | boxFlow s q ∈ boxDomain}.OrdConnected := by
  refine ⟨fun a ha b hb s hs => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt ?_ ha.1
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hs.1)) (norm_nonneg _)
  · refine lt_of_le_of_lt ?_ hb.2
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg _)

include h

/-- **The box**: the coordinates scaled down are a narrow box at the centre. -/
theorem IsSaddleField.exists_box (hU : IsSaddleField V F.toFun Z ι oU X φ) :
    ∃ (b : ℂ × ℂ → U) (p : U) (η : ℝ), 0 < η ∧ ι p = e 0 ∧ IsNarrowBox φ b p ∧
      ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), η • q ∈ Metric.ball (0 : ℂ × ℂ) r ∧
        ι (b q) = e (η • q) := by
  set ρ := min r (1 / 2)
  have hρ : 0 < ρ := lt_min h.radius_pos (by norm_num)
  have hρr : ∀ {q}, q ∈ Metric.ball (0 : ℂ × ℂ) ρ → q ∈ Metric.ball (0 : ℂ × ℂ) r := fun hq =>
    Metric.ball_subset_ball (min_le_left _ _) hq
  set η₀ := ρ / 2
  have hη₀ : 0 < η₀ := half_pos hρ
  have hmem : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), η₀ • q ∈ Metric.ball (0 : ℂ × ℂ) ρ := fun q hq => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hη₀.le, Prod.norm_def]
    calc η₀ * max ‖q.1‖ ‖q.2‖ < η₀ * 2 := mul_lt_mul_of_pos_left (max_lt hq.1 hq.2) hη₀
      _ = ρ := by simp [η₀]
  have hheight : ∀ q ∈ Metric.ball (0 : ℂ × ℂ) ρ,
      F.toFun (e q) ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun q hq => by
    rw [h.height_coord q (hρr hq)]
    have hq' : max ‖q.1‖ ‖q.2‖ < 1 / 2 := by
      rw [← Prod.norm_def]
      exact (mem_ball_zero_iff.1 hq).trans_le (min_le_right _ _)
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hq'
    constructor <;> nlinarith [norm_nonneg q.1, norm_nonneg q.2]
  have hrange : ∀ q ∈ Metric.ball (0 : ℂ × ℂ) ρ, e q ∈ range ι := fun q hq => by
    rw [hU.range_incl]
    exact ((h.isLocalDiffeomorphAt_coord q (hρr hq)).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have : Nonempty U := ⟨(hrange 0 (Metric.mem_ball_self hρ)).choose⟩
  set b : ℂ × ℂ → U := fun q => invFun ι (e (η₀ • q))
  have hιb : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), ι (b q) = e (η₀ • q) := fun q hq =>
    invFun_eq (hrange _ (hmem q hq))
  let A : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ × ℂ) (Units.mk0 η₀ hη₀.ne')
  have hbd : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ b q := fun q hq => by
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (e ∘ A) q :=
      (A.toDiffeomorph.isLocalDiffeomorph q).comp (g := e) _ _
        (h.isLocalDiffeomorphAt_coord _ (hρr (hmem q hq)))
    set hi := hU.isLocalDiffeomorph_incl (b q)
    have hli := hi.localInverse_isLocalDiffeomorphAt
    have hsrc := hi.localInverse_mem_source
    rw [hιb q hq] at hli hsrc
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hd.comp (g := hi.localInverse) _ _ hli) ?_
    filter_upwards [hd.contMDiffAt.continuousAt.eventually
      (hi.localInverse.open_source.mem_nhds hsrc), isOpen_boxDomain.mem_nhds hq] with s hs hsb
    exact hU.isOpenEmbedding_incl.injective ((hi.localInverse_right_inv hs).trans (hιb s hsb).symm)
  have hbX : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)),
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) b q (-q.1, q.2) = X (b q) := fun q hq => by
    apply ((hU.isLocalDiffeomorph_incl (b q)).mfderivToContinuousLinearEquiv (by simp)).injective
    refine Eq.trans ?_ (hU.differential_field (b q)).symm
    rw [hιb q hq, saddleSpeed_middle (hheight _ (hmem q hq)), one_smul,
      h.field_coord _ (hρr (hmem q hq))]
    have hl := ((hU.isLocalDiffeomorph_incl (b q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((hbd q hq).mdifferentiableAt (by simp)).hasMFDerivAt
    have hr' := ((h.isLocalDiffeomorphAt_coord _ (hρr (hmem q hq))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp q
        (A : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt.hasMFDerivAt
    have hev : e ∘ (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) =ᶠ[𝓝 q] ι ∘ b := by
      filter_upwards [isOpen_boxDomain.mem_nhds hq] with s hs using (hιb s hs).symm
    refine (DFunLike.congr_fun (hasMFDerivAt_unique (hl.congr_of_eventuallyEq hev) hr')
      ((-q.1, q.2) : ℂ × ℂ)).trans ?_
    show differential 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e (η₀ • q) (η₀ • ((-q.1, q.2) : ℂ × ℂ)) = _
    simp
  have hflow : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), ∀ t, boxFlow t q ∈ boxDomain →
      φ t (b q) = b (boxFlow t q) := fun q hq t ht => by
    set J := {s : ℝ | boxFlow s q ∈ boxDomain}
    have hJo : IsOpen J := isOpen_boxDomain.preimage (by simp only [boxFlow_apply]; fun_prop)
    have h0 : (0 : ℝ) ∈ J := by
      show boxFlow 0 q ∈ boxDomain
      simpa using hq
    obtain ⟨ε₁, hε₁, hb1⟩ := Metric.isOpen_iff.1 hJo _ (show min 0 t ∈ J by
      rcases min_choice 0 t with h' | h' <;> rw [h'] <;> assumption)
    obtain ⟨ε₂, hε₂, hb2⟩ := Metric.isOpen_iff.1 hJo _ (show max 0 t ∈ J by
      rcases max_choice 0 t with h' | h' <;> rw [h'] <;> assumption)
    set ε := min ε₁ ε₂ / 2
    have hε : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have hsub : Ioo (min 0 t - ε) (max 0 t + ε) ⊆ J := by
      refine Ioo_subset_Icc_self.trans ((ordConnected_boxTimes q).out (hb1 ?_) (hb2 ?_)) <;>
        rw [Metric.mem_ball, Real.dist_eq] <;> simp only [sub_sub_cancel_left, add_sub_cancel_left]
      · rw [abs_neg, abs_of_pos hε]
        linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂, show ε = min ε₁ ε₂ / 2 from rfl]
      · rw [abs_of_pos hε]
        linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂, show ε = min ε₁ ε₂ / 2 from rfl]
    have hcurve : IsMIntegralCurveOn (I := 𝓡 4) (fun s => b (boxFlow s q)) (fun y => X y)
        (Ioo (min 0 t - ε) (max 0 t + ε)) := fun s hs => by
      have hd : HasDerivAt (fun s => (boxFlow s q : ℂ × ℂ))
          ((-(boxFlow s q).1, (boxFlow s q).2) : ℂ × ℂ) s := by
        simp only [boxFlow_apply]
        refine HasDerivAt.prodMk ?_ ((Real.hasDerivAt_exp s).smul_const q.2)
        exact ((hasDerivAt_neg' s).exp.smul_const q.1).congr_deriv (by simp)
      have h2 := ((hbd _ (hsub hs)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        hd.hasFDerivAt.hasMFDerivAt
      refine h2.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      show differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) b (boxFlow s q)
        ((1 : ℝ) • ((-(boxFlow s q).1, (boxFlow s q).2) : ℂ × ℂ)) = (1 : ℝ) • X (b (boxFlow s q))
      rw [one_smul, one_smul]
      exact hbX _ (hsub hs)
    have h0' : (0 : ℝ) ∈ Ioo (min 0 t - ε) (max 0 t + ε) :=
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 4) h0'
      (hU.contMDiff_field.of_le (by simp)) ((hU.isFlow.isIntegralCurve (b q)).isMIntegralCurveOn _)
      hcurve (by simp [hU.isFlow.map_zero])
      ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  have hbox : IsFlowBox φ b :=
    ⟨hbd, fun q hq q' hq' e' => A.injective (h.injOn_coord (hρr (hmem q hq)) (hρr (hmem q' hq'))
      ((hιb q hq).symm.trans ((congrArg ι e').trans (hιb q' hq')))), hflow⟩
  obtain ⟨s, hs, hn⟩ := HandleCalculus.exists_narrowBox (hU.isPseudoGradient h)
    hU.contMDiff_height hU.isFlow hbox (p := b 0) rfl
  refine ⟨_, _, η₀ * s, mul_pos hη₀ hs.1, ?_, hn, fun q hq => ?_⟩
  · rw [hιb 0 HandleCalculus.zero_mem_boxDomain, smul_zero]
  · have hsq := HandleCalculus.smul_mem_boxDomain (Ioc_subset_Icc_self hs) hq
    rw [mul_smul]
    exact ⟨hρr (hmem _ hsq), hιb _ hsq⟩

/-- **The orbit of a line.**  Below the critical level a point of the line over `y` is on the
orbit of the foot of `y`. -/
theorem IsSaddleField.exists_flow_eq_of_line (hU : IsSaddleField V F.toFun Z ι oU X φ) {p : U}
    (hp : ι p = e 0) {κ : N.carrier → U}
    (hlow : ∀ t y, t < Real.log δ →
      ι (orbitMap φ κ (t, y)) = V.inCollar (halfLineMk (Real.exp t), y))
    (hrange : ∀ u, u ∈ range (orbitMap φ κ) ↔ ∃ t, F.toFun (ι (φ t u)) < δ)
    {x : U} {s : ℝ} {y : N.carrier} (hs : s < 1 / 2) (hx : ι x = L (s, y))
    (hsy : (s, y) ∈ lineDomain τ) : ∃ t, x = orbitMap φ κ (t, y) := by
  have hf := hU.contMDiff_height.continuous
  have hmono := (hU.isPseudoGradient h).monotone_height hU.isFlow hU.contMDiff_height x
  have hfx : F.toFun (ι x) = s := by rw [hx, h.height_line _ hsy]
  obtain ⟨⟨t₀, y₀⟩, hq⟩ : x ∈ range (orbitMap φ κ) := (hrange x).2 <| by_contra fun hno => by
    have hlim := (hf.tendsto p).comp (hU.tendsto_atBot h hp fun t => le_of_not_gt fun ht =>
      hno ⟨t, ht⟩)
    have hle : F.toFun (ι p) ≤ s := le_of_tendsto hlim <| by
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hmono ht
      simpa [hU.isFlow.map_zero, hfx] using this
    rw [hp, h.height_center] at hle
    exact hle.not_gt hs
  refine ⟨t₀, ?_⟩
  suffices hy : y = y₀ by rw [hy, hq]
  -- the foot along the lines
  have : Nonempty N.carrier := ⟨y⟩
  set Pr : U → N.carrier := fun u => (invFunOn L (lineDomain τ) (ι u)).2
  have hPr : ∀ {u q}, q ∈ lineDomain τ → L q = ι u → Pr u = q.2 := fun {u q} hq hqu => by
    show (invFunOn L (lineDomain τ) (ι u)).2 = q.2
    rw [h.injOn_line (invFunOn_mem ⟨q, hq, hqu⟩) hq ((invFunOn_eq ⟨q, hq, hqu⟩).trans hqu.symm)]
  -- it is stationary below the critical level
  have hder : ∀ u, F.toFun (ι u) < 1 / 2 → ContMDiffAt (𝓡 4) (𝓡 3) ∞ Pr u ∧
      differential (𝓡 4) (𝓡 3) Pr u (X u) = 0 := fun u hu => by
    obtain ⟨q, hq, hqu⟩ : ι u ∈ L '' lineDomain τ :=
      by_contra fun hn => (h.half_le _ hn).not_gt hu
    have hq1 : q.1 ∈ Ioo (0 : ℝ) (1 / 2) := by
      rw [← h.height_line q hq, hqu]
      exact ⟨(apply_mem_Ioo_of_isInteriorPoint (hU.range_incl.le (mem_range_self u))).1, hu⟩
    have hq' : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq1.1, by linarith [hq1.2]⟩
    set hd := h.isLocalDiffeomorphAt_line q hq hq'
    have hsrc := hd.localInverse_mem_source
    have hleft : hd.localInverse (L q) = q := hd.localInverse_left_inv hd.localInverse_mem_target
    have hli := hd.localInverse_isLocalDiffeomorphAt
    rw [hqu] at hsrc hleft hli
    have hι := hU.isLocalDiffeomorph_incl u
    have hev : Pr =ᶠ[𝓝 u] Prod.snd ∘ hd.localInverse ∘ ι := by
      have h1 : ∀ᶠ v in 𝓝 u, (hd.localInverse (ι v)).1 ∈ Ioo (0 : ℝ) (1 / 2) :=
        ((hli.contMDiffAt.comp u hι.contMDiffAt).continuousAt.fst).eventually
          (isOpen_Ioo.mem_nhds (show (hd.localInverse (ι u)).1 ∈ _ by rw [hleft]; exact hq1))
      filter_upwards [h1, hι.contMDiffAt.continuousAt.eventually
        (hd.localInverse.open_source.mem_nhds hsrc)] with v hv hvs
      exact hPr ⟨⟨hv.1.le, (hv.2.trans (by norm_num)).le⟩, .inl hv.2⟩ (hd.localInverse_right_inv hvs)
    refine ⟨(contMDiffAt_snd.comp u (hli.contMDiffAt.comp u hι.contMDiffAt)).congr_of_eventuallyEq
      hev, ?_⟩
    have hc := ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (hd.localInverse (ι u))).comp u
      ((hli.mdifferentiableAt (by simp)).hasMFDerivAt.comp u
        (hι.mdifferentiableAt (by simp)).hasMFDerivAt)).congr_of_eventuallyEq hev
    refine (DFunLike.congr_fun hc.mfderiv (X u)).trans ?_
    show (differential (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) hd.localInverse (ι u)
      (differential (𝓡 4) (𝓡∂ 4) ι u (X u))).2 = (0 : EuclideanSpace ℝ (Fin 3))
    obtain ⟨σ, -, hσ⟩ := h.field_line q hq hq'
    rw [hqu] at hσ
    rw [hU.differential_field u, hσ, map_smul, map_smul]
    have hid : hd.localInverse ∘ L =ᶠ[𝓝 q] id := hd.localInverse_eventuallyEq_left
    rw [← hqu] at hli ⊢
    have hcc := hasMFDerivAt_unique ((hasMFDerivAt_id q).congr_of_eventuallyEq hid)
      ((hli.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hd.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h10 : differential (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) hd.localInverse (L q)
        (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) L q ((1 : ℝ), 0)) = ((1 : ℝ), 0) :=
      (DFunLike.congr_fun hcc ((1 : ℝ), 0)).symm
    rw [h10]
    simp
  -- so it does not move along the orbit
  set f : ℝ → ℝ := fun t => F.toFun (ι (φ t x))
  obtain ⟨ε, hε, hlt⟩ := Metric.eventually_nhds_iff.1
    (((hf.comp (hU.isFlow.continuous.comp
      (continuous_id.prodMk continuous_const))).tendsto 0).eventually
      (eventually_lt_nhds (show F.toFun (ι (φ 0 x)) < 1 / 2 by
        rw [hU.isFlow.map_zero, hfx]; exact hs)))
  have hbelow : ∀ t < ε, f t < 1 / 2 := fun t ht => by
    rcases le_or_gt t 0 with ht0 | ht0
    · exact (hmono ht0).trans_lt (show F.toFun (ι (φ 0 x)) < 1 / 2 by
        rw [hU.isFlow.map_zero, hfx]; exact hs)
    · exact hlt (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht)
  set t₁ := min 0 (Real.log δ - 1 - t₀)
  have hcurve : IsMIntegralCurveOn (I := 𝓡 3) (fun t => Pr (φ t x))
      (fun _ : N.carrier => (0 : EuclideanSpace ℝ (Fin 3))) (Ioo (t₁ - 1) ε) := fun t ht => by
    obtain ⟨hc, h0⟩ := hder (φ t x) (hbelow t ht.2)
    have h2 := (hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hU.isFlow.isIntegralCurve x t)
    refine h2.hasMFDerivWithinAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show differential (𝓡 4) (𝓡 3) Pr (φ t x) ((1 : ℝ) • X (φ t x)) =
      (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))
    rw [one_smul, h0, smul_zero]
  have key := Manifold.eq_of_isMIntegralCurveOn_Ioo_of_eq_zero hcurve
    (t₀ := t₁) ⟨sub_one_lt t₁, (min_le_left _ _).trans_lt hε⟩ isOpen_univ (fun _ _ => rfl)
    (mem_univ _) (t := 0) ⟨by linarith [min_le_left 0 (Real.log δ - 1 - t₀)], hε⟩
  have h0 : Pr (φ 0 x) = y := by rw [hU.isFlow.map_zero]; exact hPr hsy hx.symm
  have h1 : Pr (φ t₁ x) = y₀ := by
    have hlt' : t₁ + t₀ < Real.log δ := by linarith [min_le_right 0 (Real.log δ - 1 - t₀)]
    have hexp : Real.exp (t₁ + t₀) < δ := (Real.lt_log_iff_exp_lt h.height.pos).1 hlt'
    have hx' : φ t₁ x = orbitMap φ κ (t₁ + t₀, y₀) := by
      rw [← hq]
      exact (hU.isFlow.map_add t₁ t₀ (κ y₀)).symm
    have hco : (halfLineMk (Real.exp (t₁ + t₀))).1 0 = Real.exp (t₁ + t₀) :=
      halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
    have hL := h.line_inCollar (halfLineMk (Real.exp (t₁ + t₀)), y₀) (hco.trans_lt hexp)
    rw [hco] at hL
    refine hPr (q := (Real.exp (t₁ + t₀), y₀)) ⟨⟨(Real.exp_pos _).le, ?_⟩, .inl ?_⟩ ?_
    · linarith [h.height.le_eighth]
    · linarith [h.height.le_eighth]
    · rw [hL, hx', hlow _ _ hlt']
  rw [← h0, key, h1]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
