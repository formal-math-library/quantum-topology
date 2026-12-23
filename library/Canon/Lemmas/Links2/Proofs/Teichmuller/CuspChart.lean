import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Published2.Cusp.Chart

/-!
# Coordinates at cusps

The proofs on Penner's coordinates use a matrix as a coordinate at a cusp if the high points of the
half-plane, seen through it, map to punctured neighbourhoods of the cusp and are identified by the
integral translations alone. The official notion asks for a chart of the surface.

## Main statements

* `Published2.Links.Teichmuller.isCuspChart_iff`: both notions agree.
-/

open UpperHalfPlane Topology Set Filter Function.Periodic
open scoped MatrixGroups

namespace Published2.Links.Teichmuller

open _root_.Teichmuller (IsCuspChart cuspHoroball trans)

variable {Sbar : Type*} [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)} {q : ℍ → Sbar} {v : Sbar}
  {c : SL(2, ℝ)}

/-- Two points of the half-plane have the same value if they differ by an integer. -/
theorem qParam_eq_iff {w w' : ℍ} : qParam 1 w = qParam 1 w' ↔ ∃ n : ℤ, w' = trans n • w := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := qParam_left_inv_mod_period one_ne_zero (w : ℂ)
    obtain ⟨m', hm'⟩ := qParam_left_inv_mod_period one_ne_zero (w' : ℂ)
    refine ⟨m - m', UpperHalfPlane.ext ?_⟩
    rw [_root_.Teichmuller.trans_smul_coe]
    rw [h, hm'] at hm
    push_cast at hm ⊢
    linear_combination hm
  · rintro ⟨n, rfl⟩
    rw [_root_.Teichmuller.trans_smul_coe, qParam, qParam, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    push_cast
    ring

/-- Values near zero come from high points. -/
theorem exists_qParam_eq {ζ : ℂ} (h0 : ζ ≠ 0) {Y : ℝ} (hY : 0 ≤ Y)
    (h : ‖ζ‖ < Real.exp (-2 * Real.pi * Y / 1)) : ∃ w : ℍ, Y < w.im ∧ qParam 1 w = ζ := by
  rw [← qParam_right_inv one_ne_zero h0, norm_qParam_lt_iff one_pos] at h
  exact ⟨⟨invQParam 1 ζ, hY.trans_lt h⟩, h, qParam_right_inv one_ne_zero h0⟩

/-- A surface coordinate gives a cusp coordinate. -/
theorem isCuspChart_of_isChart (hq : ∀ u u', q u = q u' ↔ ∃ γ ∈ Δ, γ • u = u')
    (h : Cusp.IsChart q v c 1) : IsCuspChart Δ q v c := by
  obtain ⟨-, e, hv, hv0, he⟩ := h
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 he
  have hint {w w' : ℍ} (hw : A ≤ w.im) (hw' : A ≤ w'.im) (h : q (c • w) = q (c • w')) :
      ∃ n : ℤ, w' = trans n • w := by
    rw [← qParam_eq_iff, ← (hA w hw).2, ← (hA w' hw').2, h]
  have key {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) {w : ℍ} (hw : A < w.im) {n : ℤ}
      (h : γ • c • w = c • trans n • w) (u : ℍ) : γ • c • u = c • trans n • u := by
    have hg (u : ℍ) : (c⁻¹ * γ * c) • u = c⁻¹ • γ • c • u := by rw [mul_smul, mul_smul]
    have hgw : (c⁻¹ * γ * c) • w = trans n • w := by rw [hg, h, inv_smul_smul]
    have hgc : Continuous fun u : ℍ => (c⁻¹ * γ * c) • u := continuous_const_smul _
    have hev : ∀ᶠ u in 𝓝 w, ((trans n)⁻¹ * (c⁻¹ * γ * c)) • u = u := by
      have h1 : ∀ᶠ u in 𝓝 w, A < u.im := continuous_im.continuousAt.eventually (lt_mem_nhds hw)
      have h2 : ∀ᶠ u in 𝓝 w, A < ((c⁻¹ * γ * c) • u).im :=
        (continuous_im.comp hgc).continuousAt.eventually (lt_mem_nhds (by
          rwa [Function.comp_apply, hgw, _root_.Teichmuller.trans_smul_im]))
      have h3 : ∀ᶠ u in 𝓝 w, |((c⁻¹ * γ * c) • u).re - u.re - (n : ℝ)| < 1 := by
        refine (((continuous_re.comp hgc).sub continuous_re).sub
          continuous_const).abs.continuousAt.eventually (gt_mem_nhds ?_)
        change |((c⁻¹ * γ * c) • w).re - w.re - (n : ℝ)| < 1
        rw [hgw, _root_.Teichmuller.trans_smul_re]
        norm_num
      filter_upwards [h1, h2, h3] with u h1 h2 h3
      obtain ⟨m, hm⟩ := hint h1.le h2.le ((hq _ _).2 ⟨γ, hγ, by rw [hg, smul_inv_smul]⟩)
      rw [hm, _root_.Teichmuller.trans_smul_re, add_sub_cancel_left] at h3
      obtain rfl : m = n := by
        have : |m - n| < 1 := by exact_mod_cast h3
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
      rw [mul_smul, hm, inv_smul_smul]
    have hM : ((trans n)⁻¹ * (c⁻¹ * γ * c)) • u = u := by
      obtain h | h := _root_.Teichmuller.sl2_eq_one_or_neg_one_of_eventually_fix _ w hev
      · rw [h, one_smul]
      · rw [h, _root_.Teichmuller.neg_one_smul_eq]
    rw [mul_smul, inv_smul_eq_iff, hg, inv_smul_eq_iff] at hM
    exact hM
  refine ⟨?_, ⟨|A| + 1, by positivity, fun γ hγ w w' hw hw' h => ?_⟩, ?_, fun Y => ?_⟩
  · let w : ℍ := ⟨⟨0, |A| + 1⟩, by positivity⟩
    have hw : A < w.im := (le_abs_self A).trans_lt (lt_add_one _)
    have hw' : A < ((trans 1 : SL(2, ℝ)) • w).im := by rwa [_root_.Teichmuller.trans_smul_im]
    have h1 : q (c • w) = q (c • (trans 1 : SL(2, ℝ)) • w) := by
      refine e.injOn (hA _ hw.le).1 (hA _ hw'.le).1 ?_
      rw [(hA _ hw.le).2, (hA _ hw'.le).2, qParam_eq_iff]
      exact ⟨1, by rw [Int.cast_one]⟩
    obtain ⟨γ, hγ, h2⟩ := (hq _ _).1 h1
    refine ⟨γ, hγ, fun u => ?_⟩
    have h3 := key hγ hw (n := 1) (by rwa [Int.cast_one]) u
    rwa [Int.cast_one] at h3
  · have h1 : A < w.im := (le_abs_self A).trans_lt ((lt_add_one _).trans hw)
    have h2 : A < w'.im := (le_abs_self A).trans_lt ((lt_add_one _).trans hw')
    obtain ⟨n, rfl⟩ := hint h1.le h2.le ((hq _ _).2 ⟨γ, hγ, h⟩)
    exact ⟨n, key hγ h1 h⟩
  · have h1 : Tendsto (fun w : ℍ => e.symm (qParam 1 w)) atImInfty (𝓝 (e.symm 0)) := by
      refine (e.continuousAt_symm (hv0 ▸ e.map_source hv)).tendsto.comp ?_
      exact ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).comp tendsto_coe_atImInfty
    rw [← hv0, e.left_inv hv] at h1
    refine h1.congr' (he.mono fun w hw => ?_)
    rw [← hw.2, e.left_inv hw.1]
  · rw [mem_nhdsWithin_iff_eventually]
    have h1 := (e.continuousAt hv).eventually (Metric.ball_mem_nhds _ (Real.exp_pos
      (-2 * Real.pi * max (max A Y) 0 / 1)))
    filter_upwards [e.open_source.mem_nhds hv, h1] with x hx hx' hne
    rw [hv0, dist_zero_right] at hx'
    obtain ⟨w, hw, hw'⟩ := exists_qParam_eq
      (fun h => hne (e.injOn hx hv (h.trans hv0.symm))) (le_max_right _ _) hx'
    have hwA : A ≤ w.im := ((le_max_left _ _).trans (le_max_left _ _)).trans hw.le
    have hwY : Y < w.im := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hw
    refine ⟨c • w, _root_.Teichmuller.smul_mem_cuspHoroball.2 hwY,
      e.injOn (hA w hwA).1 hx ((hA w hwA).2.trans hw')⟩

/-- The parameter is a local homeomorphism. -/
theorem map_qParam_nhds (w : ℍ) : map (fun w : ℍ => qParam 1 w) (𝓝 w) = 𝓝 (qParam 1 w) := by
  have h : HasStrictDerivAt (qParam 1) (qParam 1 w * (2 * Real.pi * Complex.I / (1 : ℝ))) w := by
    simpa only [id_eq, mul_one] using!
      (((hasStrictDerivAt_id (w : ℂ)).const_mul (2 * Real.pi * Complex.I)).div_const _).cexp
  have h0 : qParam 1 w * (2 * Real.pi * Complex.I / (1 : ℝ)) ≠ 0 :=
    mul_ne_zero (qParam_ne_zero _) (by simp [Real.pi_ne_zero])
  rw [← h.map_nhds_eq h0, ← isOpenEmbedding_coe.map_nhds_eq, map_map]
  rfl

/-- The parameter maps neighbourhoods of infinity to punctured neighbourhoods of zero. -/
theorem map_qParam_atImInfty : map (fun w : ℍ => qParam 1 w) atImInfty = 𝓝[≠] 0 := by
  refine le_antisymm ((qParam_tendsto one_pos).comp tendsto_coe_atImInfty) fun S hS => ?_
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (mem_map.1 hS)
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [Metric.ball_mem_nhds _ (Real.exp_pos (-2 * Real.pi * max A 0 / 1))] with ζ hζ h0
  obtain ⟨w, hw, rfl⟩ := exists_qParam_eq h0 (le_max_right A 0) (mem_ball_zero_iff.1 hζ)
  exact hA w ((le_max_left A 0).trans hw.le)

/-- A cusp coordinate gives a surface coordinate. -/
theorem isChart_of_isCuspChart (hc : Continuous q) (ho : IsOpenMap q)
    (hq : ∀ u u', q u = q u' ↔ ∃ γ ∈ Δ, γ • u = u') (hv : ∀ u, q u ≠ v)
    (h : IsCuspChart Δ q v c) : Cusp.IsChart q v c 1 := by
  classical
  obtain ⟨Y₀, hY₀, hY⟩ := h.exists_height
  obtain ⟨γ₁, hγ₁, hT⟩ := h.exists_trans
  have hT1 (w : ℍ) : q (c • (trans 1 : SL(2, ℝ)) • w) = q (c • w) :=
    ((hq _ _).2 ⟨γ₁, hγ₁, hT w⟩).symm
  have hTn (n : ℤ) : ∀ w : ℍ, q (c • (trans n : SL(2, ℝ)) • w) = q (c • w) := by
    induction n using Int.induction_on with
    | zero => simp [_root_.Teichmuller.trans_zero]
    | succ n ih =>
      intro w
      rw [Int.cast_add, Int.cast_one, _root_.Teichmuller.trans_add, mul_smul, ih, hT1]
    | pred n ih =>
      intro w
      rw [← hT1, ← mul_smul (trans 1 : SL(2, ℝ)) _ w, ← _root_.Teichmuller.trans_add, Int.cast_sub,
        Int.cast_one, add_sub_cancel, ih]
  let F : ℂ → Sbar := fun ζ =>
    if h : ∃ w : ℍ, Y₀ < w.im ∧ qParam 1 w = ζ then q (c • h.choose) else v
  have hF {w : ℍ} (hw : Y₀ < w.im) : F (qParam 1 w) = q (c • w) := by
    have hex : ∃ w' : ℍ, Y₀ < w'.im ∧ qParam 1 w' = qParam 1 w := ⟨w, hw, rfl⟩
    obtain ⟨n, hn⟩ := qParam_eq_iff.1 hex.choose_spec.2
    simp only [F, dif_pos hex]
    exact (hTn n _).symm.trans (congrArg (fun u => q (c • u)) hn.symm)
  have hF0 : F 0 = v := dif_neg fun ⟨w, _, hw⟩ => qParam_ne_zero _ hw
  let B := Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi * Y₀ / 1))
  have hB {ζ : ℂ} (h : ζ ∈ B) : ζ = 0 ∨ ∃ w : ℍ, Y₀ < w.im ∧ qParam 1 w = ζ :=
    or_iff_not_imp_left.2 fun h0 => exists_qParam_eq h0 hY₀.le (mem_ball_zero_iff.1 h)
  have hinj : InjOn F B := by
    intro ζ hζ ζ' hζ' hF'
    obtain rfl | ⟨w, hw, rfl⟩ := hB hζ <;> obtain rfl | ⟨w', hw', rfl⟩ := hB hζ'
    · rfl
    · rw [hF0, hF hw'] at hF'
      exact (hv _ hF'.symm).elim
    · rw [hF0, hF hw] at hF'
      exact (hv _ hF').elim
    · rw [hF hw, hF hw', hq] at hF'
      obtain ⟨γ, hγ, hγ'⟩ := hF'
      obtain ⟨n, hn⟩ := hY γ hγ w w' hw hw' hγ'
      exact qParam_eq_iff.2 ⟨n, smul_left_cancel c (hγ'.symm.trans (hn w))⟩
  have hnhds : ∀ ζ ∈ B, map F (𝓝 ζ) = 𝓝 (F ζ) := by
    intro ζ hζ
    obtain rfl | ⟨w, hw, rfl⟩ := hB hζ
    · rw [← nhdsNE_sup_pure, Filter.map_sup, map_pure, hF0, ← nhdsNE_sup_pure v,
        ← map_qParam_atImInfty, map_map]
      congr 1
      have hev : F ∘ (fun w : ℍ => qParam 1 w) =ᶠ[atImInfty] fun w => q (c • w) :=
        (atImInfty_mem _).2 ⟨Y₀ + 1, fun w hw => hF ((lt_add_one Y₀).trans_le hw)⟩
      rw [map_congr hev]
      refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_atImInfty, .of_forall fun w => hv _⟩)
        fun S hS => ?_
      obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (mem_map.1 hS)
      refine mem_of_superset (h.image_mem_nhdsWithin A) ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa using hA (c⁻¹ • u) (le_of_lt hu)
    · have hev : F ∘ (fun w : ℍ => qParam 1 w) =ᶠ[𝓝 w] fun w => q (c • w) :=
        (continuous_im.continuousAt.eventually (lt_mem_nhds hw)).mono fun w hw => hF hw
      rw [← map_qParam_nhds, map_map, hF hw, map_congr hev]
      exact (ho.comp (isOpenMap_smul c)).map_nhds_eq
        (hc.comp (continuous_const_smul c)).continuousAt
  have hcont : ContinuousOn F B := fun ζ hζ =>
    have h : ContinuousAt F ζ := (hnhds ζ hζ).le
    h.continuousWithinAt
  have hopen : IsOpenMap (B.domRestrict F) := isOpenMap_iff_nhds_le.2 fun ζ => by
    refine (hnhds ζ ζ.2).ge.trans_eq ?_
    rw [← Metric.isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map]
    rfl
  let e := (OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv F B) hcont hopen
    Metric.isOpen_ball).symm
  have he {ζ : ℂ} (h : ζ ∈ B) : F ζ ∈ e.source ∧ e (F ζ) = ζ :=
    ⟨mem_image_of_mem F h, (hinj.toPartialEquiv F B).left_inv h⟩
  have h0 : (0 : ℂ) ∈ B := Metric.mem_ball_self (Real.exp_pos _)
  refine ⟨one_pos, e, hF0 ▸ (he h0).1, hF0 ▸ (he h0).2,
    (atImInfty_mem _).2 ⟨Y₀ + 1, fun w hw => ?_⟩⟩
  have hw' : Y₀ < w.im := (lt_add_one Y₀).trans_le hw
  have h1 : qParam 1 w ∈ B := mem_ball_zero_iff.2 ((norm_qParam_lt_iff one_pos Y₀ w).2 hw')
  have h2 := he h1
  rwa [hF hw'] at h2

/-- **Coordinates at cusps.** Let `q` map the half-plane onto an open part of a surface, which it
identifies with the quotient by the group `Δ`, and let `v` be a point of the surface outside of this
part. The matrix `c` is a cusp coordinate at `v` in the sense of the proofs if and only if it gives
an official coordinate of the surface near `v`, for a cusp of width one. -/
theorem isCuspChart_iff (hc : Continuous q) (ho : IsOpenMap q)
    (hq : ∀ u u', q u = q u' ↔ ∃ γ ∈ Δ, γ • u = u') (hv : ∀ u, q u ≠ v) :
    IsCuspChart Δ q v c ↔ Cusp.IsChart q v c 1 :=
  ⟨isChart_of_isCuspChart hc ho hq hv, isCuspChart_of_isChart hq⟩

end Published2.Links.Teichmuller
