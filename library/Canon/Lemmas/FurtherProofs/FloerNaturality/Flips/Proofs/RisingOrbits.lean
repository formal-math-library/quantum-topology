/-
High cores along orbits from a point of the surface into a new maximum.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AnchorOrbit
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Cores
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Escape
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling

/-!
# Rising orbits

Above a point of its level zero an ordered function is changed, by one birth, so that the orbit of
the point leads into a new maximum near it. An orbit which leads from the level zero into a sink has
a high core in each of its neighbourhoods.

## Main results

* `FurtherProofs.FloerNaturality.exists_rising_orbit`: the orbit into a new maximum;
* `FurtherProofs.FloerNaturality.exists_isHighCore_of_sink`: high cores along orbits.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.BirthModel FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {f : M → ℝ} {X : M → E3} {w m : M}

/-- **A rising orbit.** In a chart in which an ordered function is the first coordinate a maximum is
born above a point of the level zero, and the orbit of the point leads to it. -/
theorem exists_rising_orbit [CompactSpace M] (h : IsOrdered f X) {χ : OpenPartialHomeomorph M E3}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw : w ∈ χ.source) (hw0 : χ w = 0)
    (hfχ : ∀ x ∈ χ.source, f x = χ x 0) :
    ∃ (g : M → ℝ) (Y : M → E3) (φ : ℝ → M → M) (m : M) (K : Set M), IsOrdered g Y ∧
      (∀ p, IsCriticalPoint (𝓡 3) g p → ∃ i, IsLinearZero Y p i) ∧ IsFlowOf φ Y ∧
      (∀ x, g x < 0 ↔ f x < 0) ∧ IsClosed K ∧ K ⊆ χ.source ∧ w ∉ K ∧ (∀ x ∉ K, g x = f x) ∧
      IsLinearZero Y m 3 ∧ Tendsto (fun t => φ t w) atTop (𝓝 m) ∧ m ∈ χ.source ∧
      ∀ t, 0 ≤ t → φ t w ∈ χ.source := by
  set b₀ : E3 := EuclideanSpace.single 0 1
  have hax : ∀ t, axisPoint t = t • b₀ := fun t => by
    ext l
    fin_cases l <;> simp [axisPoint, b₀]
  have hnorm : ∀ t, ‖axisPoint t‖ = |t| := fun t => by simp [hax, b₀, norm_smul]
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (χ.open_target.mem_nhds (hw0 ▸ χ.map_source hw))
  obtain ⟨δ, rfl⟩ : ∃ δ, ε = 2 * δ := ⟨ε / 2, by ring⟩
  have hδ : 0 < δ := by linarith
  have htar : ∀ t, |t| ≤ 2 * δ → axisPoint t ∈ χ.target := fun t ht =>
    hball (mem_closedBall_zero_iff.2 ((hnorm t).trans_le ht))
  -- the birth
  obtain ⟨r, ⟨g, ψ, hb, hg, hψ, hu, hd⟩, hr⟩ := ((exists_isBirth_line (c := δ) (s := -1)
    h.morse hχ (half_pos hδ) (htar _ (by rw [abs_of_pos hδ]; linarith))
    (fun z hz _ => hfχ z hz) (by norm_num)).and
      (Ioo_mem_nhdsGT (by positivity : 0 < δ / 200))).exists
  have hψχ : ψ.source ⊆ χ.source := hψ.subset.trans inter_subset_left
  have hpos : ∀ x ∈ ψ.source, δ / 2 < f x := fun x hx => by
    have h1 : |χ x 0 - δ| < δ / 2 := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 (hψ.subset hx).2)
      simpa [axisPoint] using PiLp.norm_apply_le (χ x - axisPoint δ) 0
    rw [hfχ x (hψχ hx)]
    linarith [(abs_lt.1 h1).1]
  have hout : ∀ x ∉ ψ.source, g =ᶠ[𝓝 x] f := fun x hx => hb.eventuallyEq fun ⟨y, hy, hyx⟩ =>
    hx (hyx ▸ ψ.map_target (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
  -- the field along the line
  let b : ContDiffBump (0 : E3) := ⟨δ, 2 * δ, hδ, by linarith⟩
  set V : M → E3 := MorseDynamics.chartPush χ fun y => b y • b₀
  have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M) :=
    MorseDynamics.contMDiff_chartPush hχ (b.contDiff.smul contDiff_const)
      (K := closedBall 0 (2 * δ)) hball (isCompact_closedBall _ _) fun y hy => by
        rw [b.zero_of_le_dist (le_of_lt (by simpa using hy)), zero_smul]
  obtain ⟨s, hs'⟩ : ∃ s, s = δ - r * (3 / 2) := ⟨_, rfl⟩
  have hs : ∀ t ∈ Icc (-δ) s, |t| ≤ δ := fun t ht => abs_le.2 ⟨ht.1, by linarith [ht.2, hr.1]⟩
  have hVl : ∀ t ∈ Icc (-δ) s, differential (𝓡 3) (𝓡 3) χ (χ.symm (axisPoint t))
      (V (χ.symm (axisPoint t))) = b₀ := fun t ht => by
    have h1 := htar t (by linarith [hs t ht])
    rw [MorseDynamics.differential_chartPush hχ _ (χ.map_target h1), χ.right_inv h1,
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((hnorm t).trans_le (hs t ht))), one_smul]
  have haxc : Continuous axisPoint := by
    rw [show axisPoint = fun t => t • b₀ from funext hax]
    fun_prop
  have hL : IsClosed ((fun t => χ.symm (axisPoint t)) '' Icc (-δ) s) :=
    (isCompact_Icc.image_of_continuousOn (χ.continuousOn_symm.comp
      haxc.continuousOn fun t ht => htar t (by linarith [hs t ht]))).isClosed
  have hLpos : ∀ x ∈ (fun t => χ.symm (axisPoint t)) '' Icc (-δ) s,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (V x) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := htar t (by linarith [hs t ht])
    have hv := hVl t ht
    by_cases hx : χ.symm (axisPoint t) ∈ ψ.source
    · refine hd _ hx (cubicRoot ((t - δ) / r)) ((hu _ hx _).2 ?_) ?_ _ hv
      · rw [χ.right_inv h1, cubicRoot_spec, mul_div_cancel₀ _ hr.1.ne', add_sub_cancel]
      · have h2 : (t - δ) / r ≤ -(3 / 2) := by
          rw [div_le_iff₀ hr.1]
          linarith [ht.2]
        have h3 := cubicRoot_spec ((t - δ) / r)
        by_contra! h4
        nlinarith [abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h4)]
    · rw [differential_congr (hout _ hx), MorseDynamics.differential_apply_of_eq_comp hχ
        (χ.map_target h1) (g := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ))
        (ContinuousLinearMap.differentiableAt _) hfχ, hv, ContinuousLinearMap.fderiv]
      simp [b₀]
  obtain ⟨Y, hY, hYL, hlin⟩ := exists_field_near hg hV hL hLpos
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hY.contMDiff_field
  have hline : EqOn (fun t => φ t w) (fun t => χ.symm (axisPoint t)) (Ioo (-δ) s) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, by linarith [hr.2]⟩ (hY.contMDiff_field.of_le (by simp))
      ((hφ.isIntegralCurve w).isMIntegralCurveOn _)
      (MorseDynamics.isMIntegralCurveOn_symm_comp hχ (W := fun _ => b₀)
        (fun t ht => htar t (by linarith [hs t (Ioo_subset_Icc_self ht)])) (fun t ht => ?_)
        fun t _ => ?_) ?_
    · rw [(hYL _ ⟨t, Ioo_subset_Icc_self ht, rfl⟩).eq_of_nhds]
      exact hVl t (Ioo_subset_Icc_self ht)
    · rw [show axisPoint = fun t => t • b₀ from funext hax]
      simpa using ((hasDerivAt_id t).smul_const b₀).hasDerivWithinAt
    · show φ 0 w = χ.symm (axisPoint 0)
      rw [hφ.map_zero, hax, zero_smul, ← hw0, χ.left_inv hw]
  -- the well at its end
  obtain ⟨t₁, ht₁⟩ : ∃ t, t = δ - r * (21 / 8) := ⟨_, rfl⟩
  have ht₁' : t₁ ∈ Ioo (-δ) s := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hx₁ : φ t₁ w = ψ.symm (-axisPoint (3 / 2)) := by
    have h1 := htar t₁ (by linarith [hs t₁ (Ioo_subset_Icc_self ht₁')])
    have h2 : χ.symm (axisPoint t₁) ∈ ψ.source := hψ ▸ ⟨χ.map_target h1, by
      rw [mem_preimage, χ.right_inv h1, mem_ball_iff_norm, hax, hax, ← sub_smul, ← hax, hnorm]
      exact abs_lt.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
    rw [hax, ← neg_smul, ← hax, ← (hu _ h2 (-(3 / 2))).2 (by
      rw [χ.right_inv h1, ht₁]; congr 1; ring), ψ.left_inv h2]
    exact hline ht₁'
  have hb' := isBirth_neg (s := 1) (s' := 1) hb
  have hwell := tendsto_well hb' hg.neg hY.opposite hφ.reverse
  rw [show (ψ.transHomeomorph (Homeomorph.neg E3)).symm (axisPoint (3 / 2)) = φ t₁ w from hx₁.symm]
    at hwell
  have hlim : Tendsto (fun t => φ t (φ t₁ w)) atTop
      (𝓝 ((ψ.transHomeomorph (Homeomorph.neg E3)).symm (axisPoint 1))) := by
    simpa [comp_def] using hwell.1.comp tendsto_neg_atTop_atBot
  have hK : ψ.symm '' closedBall 0 46 ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy))
  obtain ⟨hord, hsign⟩ := h.of_isBirth hb hg (fun x hx => by linarith [hpos x hx, hr.2]) hY
  refine ⟨g, Y, φ, _, ψ.symm '' closedBall 0 46, hord, hlin, hφ, hsign, hb.isClosed_core,
    hK.trans hψχ, fun hwK => ?_, fun x hx => (hb.eventuallyEq hx).eq_of_nhds,
    (isLinearZero_opposite_iff (Nat.zero_le 3)).1 (isLinearZero_well hb' hg.neg hY.opposite
      fun p hp => (hlin p (isCriticalPoint_neg_iff.1 hp)).imp' _ fun _ h => h.neg),
    (hφ.tendsto_atTop_iff_flow t₁).1 hlim, hψχ ((ψ.transHomeomorph (Homeomorph.neg E3)).map_target
      (hb'.axisPoint_mem_target (one_pow 2))), fun t ht => ?_⟩
  · have := hpos w (hK hwK)
    rw [hfχ w hw, hw0, PiLp.zero_apply] at this
    linarith
  · rcases le_or_gt t₁ t with h2 | h2
    · have := hψχ (hwell.2 (-(t - t₁)) (by linarith))
      rwa [neg_neg, ← hφ.map_add, sub_add_cancel] at this
    · have h3 : t ∈ Ioo (-δ) s := ⟨by linarith, h2.trans ht₁'.2⟩
      rw [show φ t w = _ from hline h3]
      exact χ.map_target (htar t (by linarith [hs t (Ioo_subset_Icc_self h3)]))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Cuts about a sink**: every neighbourhood of a sink holds the upper part of a cut. -/
theorem exists_isFlowCut_of_sink (hm : IsLinearZero X m 3) {O : Set M} (hO : O ∈ 𝓝 m) :
    ∃ b, IsFlowCut X b ∧ 0 < b m ∧ ∀ x, 0 ≤ b x → x ∈ O := by
  classical
  obtain ⟨-, χ, hχ, hmχ, hm0, hlin⟩ := hm
  have hnhds : χ.target ∩ χ.symm ⁻¹' O ∈ 𝓝 (0 : E3) := by
    refine inter_mem (χ.open_target.mem_nhds (hm0 ▸ χ.map_source hmχ)) ?_
    refine (χ.continuousAt_symm (hm0 ▸ χ.map_source hmχ)).preimage_mem_nhds ?_
    rwa [← hm0, χ.left_inv hmχ]
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  obtain ⟨r, rfl⟩ : ∃ r, ε = 3 * r := ⟨ε / 3, by ring⟩
  have hr : 0 < r := by linarith
  let β : ContDiffBump (0 : E3) := ⟨2 * r, 3 * r, by linarith, by linarith⟩
  set F : E3 → ℝ := fun y => β y * (r ^ 2 - ‖y‖ ^ 2 + 1)
  have hF : ContDiff ℝ ∞ F := β.contDiff.mul ((contDiff_const.sub (contDiff_norm_sq ℝ)).add
    contDiff_const)
  set b : M → ℝ := fun x => χ.source.indicator (fun x => F (χ x)) x - 1
  have hF0 : ∀ y, y ∉ closedBall (0 : E3) (3 * r) → F y = 0 := fun y hy => by
    simp only [F]
    rw [β.zero_of_le_dist (le_of_lt (by simpa using hy)), zero_mul]
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := by
    have h1 := HandleCalculus.contMDiff_indicator_chart hχ (X := fun q => F q.2)
      (hF.comp contDiff_snd).contDiffOn (isCompact_closedBall _ _) (fun y hy => (hball hy).1)
      fun _ y _ hy => hF0 y hy
    exact (h1.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).sub contMDiff_const
  have hFr : ∀ y, 1 ≤ F y → ‖y‖ ≤ r := fun y hy => by
    by_contra! h
    have h1 : r ^ 2 < ‖y‖ ^ 2 := by gcongr
    have h2 := β.nonneg (x := y)
    have h3 := β.le_one (x := y)
    simp only [F] at hy
    rcases h2.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hy
      linarith
    · nlinarith
  have hmem : ∀ x, 0 ≤ b x → x ∈ χ.source ∧ ‖χ x‖ ≤ r := fun x hx => by
    by_cases hxs : x ∈ χ.source
    · refine ⟨hxs, hFr _ ?_⟩
      simpa [b, hxs] using hx
    · simp [b, hxs] at hx
      linarith
  have hnear : ∀ x ∈ χ.source, ‖χ x‖ ≤ r → b =ᶠ[𝓝 x] fun y => r ^ 2 - ‖χ y‖ ^ 2 := by
    intro x hx hxr
    have h1 : ∀ᶠ y in 𝓝 x, χ y ∈ ball (0 : E3) (2 * r) :=
      (χ.continuousAt hx).eventually (isOpen_ball.mem_nhds (by simpa using (by linarith)))
    filter_upwards [χ.open_source.mem_nhds hx, h1] with y hy h2
    simp [b, hy, F, β.one_of_mem_closedBall (ball_subset_closedBall h2)]
  refine ⟨b, ⟨hb, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
  · obtain ⟨hxs, hxr⟩ := hmem x hx.ge
    have h0 : r ^ 2 - ‖χ x‖ ^ 2 = 0 := (hnear x hxs hxr).eq_of_nhds.symm.trans hx
    have hd : HasFDerivAt (fun y : E3 => r ^ 2 - ‖y‖ ^ 2) _ (χ x) :=
      (hasFDerivAt_const _ _).sub (hasStrictFDerivAt_norm_sq (χ x)).hasFDerivAt
    have hv : differential (𝓡 3) (𝓡 3) χ x (X x) = -χ x := by
      ext l
      rw [hlin x hxs, morseSign, if_pos l.isLt, PiLp.neg_apply, neg_one_mul]
    have hd' := MorseDynamics.differential_apply_of_eq_comp hχ
      (f := χ.source.piecewise (fun y => r ^ 2 - ‖χ y‖ ^ 2) b) hxs hd.differentiableAt
      (fun y hy => piecewise_eq_of_mem _ _ _ hy) (X x)
    have he : b =ᶠ[𝓝 x] χ.source.piecewise (fun y => r ^ 2 - ‖χ y‖ ^ 2) b := by
      filter_upwards [hnear x hxs hxr, χ.open_source.mem_nhds hxs] with y h1 h2
      rw [piecewise_eq_of_mem _ _ _ h2, h1]
    rw [differential_congr he, hd', hd.fderiv, hv]
    simp
    nlinarith
  · rw [(hnear m hmχ (by simpa [hm0] using hr.le)).eq_of_nhds, hm0]
    simpa using pow_pos hr 2
  · obtain ⟨hxs, hxr⟩ := hmem x hx
    have := (hball (mem_closedBall_zero_iff.2 (by linarith : ‖χ x‖ ≤ 3 * r))).2
    rwa [mem_preimage, χ.left_inv hxs] at this

/-- **A high core along an orbit** from the level zero into a sink. -/
theorem exists_isHighCore_of_sink {φ : ℝ → M → M} (h : IsOrdered f X) (hφ : IsFlowOf φ X)
    (hw : f w = 0) (hm : IsLinearZero X m 3) (hlim : Tendsto (fun t => φ t w) atTop (𝓝 m))
    {O : Set M} (hO : O ∈ 𝓝 m) (hwO : ∀ t, 0 ≤ t → φ t w ∈ O) :
    ∃ S B, IsHighCore f X S B w ∧ B ⊆ O := by
  have hs := h.splitting
  have hX := hs.pseudoGradient.contMDiff_field
  have hpos : ∀ t, 0 < t → 0 < f (φ t w) := fun t ht =>
    hs.cut.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero, hw]) ht
  have hfm : 0 < f m := (hpos 1 one_pos).trans_le <|
    ge_of_tendsto ((h.morse.1.continuous.tendsto m).comp hlim) ((eventually_ge_atTop 1).mono
      fun t ht => hs.pseudoGradient.monotone_height hφ h.morse.1 w ht)
  obtain ⟨b, hb, hbm, hbO⟩ := exists_isFlowCut_of_sink hm (inter_mem hO
    (h.morse.1.continuous.continuousAt.eventually (eventually_gt_nhds hfm)))
  obtain ⟨T, hT, hT0⟩ := (((hb.contMDiff.continuous.tendsto m).comp hlim).eventually
    (eventually_gt_nhds hbm)).and (eventually_ge_atTop 0) |>.exists
  have hcont : Continuous fun t => φ t w :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hne : ∀ t, X (φ t w) ≠ 0 := fun t h0 => by
    have h1 := hφ.eq_self_of_field_eq_zero hX h0 (-t)
    rw [hφ.neg_apply] at h1
    exact hs.cut.ne_zero_of_field_eq_zero (h1 ▸ h0) hw
  refine ⟨(fun t => φ t w) '' Icc 0 T ∪ {x | b x = 0}, (fun t => φ t w) '' Icc 0 T ∪ {x | 0 ≤ b x},
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ((isCompact_Icc.image hcont).isClosed).union
      (isClosed_eq hb.contMDiff.continuous continuous_const)
  · exact ((isCompact_Icc.image hcont).isClosed).union
      (isClosed_le continuous_const hb.contMDiff.continuous)
  · exact union_subset_union_right _ fun x (hx : b x = 0) => hx.ge
  · exact .inl ⟨0, left_mem_Icc.2 hT0, hφ.map_zero w⟩
  · rintro x (⟨t, -, rfl⟩ | hx)
    · exact hs.pseudoGradient.pos _ fun hc => hne t (hs.pseudoGradient.eq_zero _ hc)
    · exact hs.pseudoGradient.pos _ fun hc =>
        hb.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero _ hc) hx
  · rw [hw]
    rintro x (⟨t, ht, rfl⟩ | hx) hxw
    · exact hpos t (lt_of_le_of_ne ht.1 fun h0 => hxw (by rw [← h0]; exact hφ.map_zero w))
    · exact (hbO x hx).2
  · intro X' φ' hφ' hX' hXX' x hx t ht
    have hcut : IsFlowCut X' b := ⟨hb.contMDiff, fun y hy => by
      rw [(hXX' y (.inr hy)).eq_of_nhds]; exact hb.pos y hy⟩
    have hup : ∀ y, 0 ≤ b y → ∀ s, 0 ≤ s → 0 ≤ b (φ' s y) := fun y hy s hs => by
      rcases hs.eq_or_lt with rfl | hlt
      · rwa [hφ'.map_zero]
      · exact (hcut.pos_of_lt hφ' (by rwa [hφ'.map_zero]) hlt).le
    have heq : ∀ s ∈ Icc 0 T, φ' s w = φ s w := fun s hs =>
      FloerTheory.NegativeDefinite.flow_eq_of_eqOn hφ hφ' hX'
        (isOpen_setOfPred_eventually_nhds (p := fun y => X' y = X y))
        (fun y (hy : ∀ᶠ z in 𝓝 y, X' z = X z) => hy.self_of_nhds) hs.1 fun u hu =>
          hXX' _ (.inl ⟨u, ⟨hu.1, hu.2.trans hs.2⟩, rfl⟩)
    rcases hx with ⟨s, hs, rfl⟩ | hx
    swap
    · exact .inr (hup x hx t ht)
    show φ' t (φ s w) ∈ _
    rw [← heq s hs, ← hφ'.map_add]
    rcases le_or_gt (t + s) T with hle | hlt
    · exact .inl ⟨t + s, ⟨add_nonneg ht hs.1, hle⟩, (heq _ ⟨add_nonneg ht hs.1, hle⟩).symm⟩
    · refine .inr ?_
      rw [show t + s = (t + s - T) + T by ring, hφ'.map_add, heq T (right_mem_Icc.2 hT0)]
      exact hup _ hT.le _ (by linarith)
  · exact fun p _ => h.morse.2 p
  · rintro p hp hc hl
    have h1 := (hs.neg_iff p hc).2 hl
    rcases hp with ⟨t, ht, rfl⟩ | hp
    · exact hne t (hs.pseudoGradient.eq_zero _ hc)
    · exact h1.asymm (hbO p hp).2
  · rintro x (⟨t, ht, rfl⟩ | hx)
    exacts [hwO t ht.1, (hbO x hx).1]

end FurtherProofs.FloerNaturality

end
