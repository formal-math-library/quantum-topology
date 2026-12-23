/-
Broken limits of monopoles at one end of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Rays
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EndLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Broken limits at an end

In temporal gauge monopoles on an end are trajectories of the slice.  So a sequence of monopoles
with bounded energy on the end tends to a broken trajectory, after a choice of a subsequence.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_isFlowOn_slice`: monopoles in temporal gauge
  are trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_tendsToPath`: the slices of convergent
  fields.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_isBrokenLimit`: broken limits at an end.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsBrokenLimit.comp`: subsequences.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot
open SeibergWitten (contMDiff_direction)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T}

/-- **Monopoles in temporal gauge** on a neck are trajectories. -/
theorem Neck.exists_isFlowOn_slice (N : S.Neck) {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    {J : Set ℝ} (hJ : J.OrdConnected) {δ : ℝ} (hδ : 0 < δ)
    (hJN : ∀ t ∈ J, Icc (t - δ) (t + δ) ⊆ N.times) (ht : ∀ t ∈ J, N.time v t = 0)
    (h : ∀ t ∈ J, ∀ y, S.equation v (N.map (t, y)) + N.term 1 v (N.map (t, y)) = 0) :
    ∃ z, IsFlowOn N.datum.isLocalFrameOn N.datum.field (fun _ => N.datum.perturbation) J z ∧
      ∀ t ∈ J, z t = N.slice v t := by
  have he := N.datum.isLocalFrameOn
  have hf := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hp (t : ℝ) (g) (hg : g ∈ gaugeGroup N.datum.Slice) (x : MonopoleFloer.Field N.datum.Slice)
      (hx : IsSmoothField x) : N.datum.perturbation (gaugeField he N.datum.field g x) =
        turnField he N.datum.field g (N.datum.perturbation x) :=
    apply_gaugeField_of_isTame N.datum.isTame h0 (contMDiff_direction he N.datum.field hf h0) hg hx
  obtain ⟨θ, z, hθ, hz, hzθ⟩ := N.exists_isFlowOn hv hδ hJN (p := fun _ => N.datum.perturbation)
    hp fun t ht y => by
      have h1 : (t, y) ∈ N.map.source :=
        N.source_map ▸ ⟨hJN t ht ⟨by linarith, by linarith⟩, trivial⟩
      have h2 := h t ht y
      rwa [term, if_pos (N.map.map_source h1), N.map.left_inv h1, Pi.one_apply, one_smul] at h2
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨z, hz, fun t ht => ht.elim⟩
  have hg : (1 : N.datum.Slice → ℂ) ∈ gaugeGroup N.datum.Slice :=
    ⟨contMDiff_const, fun _ => norm_one⟩
  refine ⟨_, hz.gaugeField hf h0 (phaseTurn_mem_gaugeGroup hθ hg t₀) fun t _ x hx =>
    hp t _ (phaseTurn_mem_gaugeGroup hθ hg t₀) x hx, fun t htJ => ?_⟩
  -- the phase does not depend on the time
  have h1 (y : N.datum.Slice) : θ t₀ y = θ t y := by
    have h2 : Differentiable ℝ fun s => θ s y :=
      (hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
    have h3 := hJ.convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => h2 s) (C := 0)
      (fun s hs => ?_) htJ ht₀
    · rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h3
    · have h4 := congrFun (hzθ s hs).1 y
      simp only [phaseTime, ht s hs, Pi.zero_apply, mul_zero, neg_eq_zero] at h4
      rw [h4, norm_zero]
  rw [← (hzθ t htJ).2]
  refine congrArg (fun g => gaugeField he N.datum.field g (z t)) (funext fun y => ?_)
  simp only [phaseTurn, h1 y]

/-- **The slices of convergent pairs** in temporal gauge converge. -/
theorem Neck.exists_tendsToPath (N : S.Neck) {u : ℕ → M → PairSpace} {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) {J : Set ℝ} (hJ : IsOpen J) {δ : ℝ} (hδ : 0 < δ)
    (hJN : ∀ t ∈ J, Icc (t - δ) (t + δ) ⊆ N.times)
    (hc : ∀ t ∈ J, ∀ y, S.pairs.TendstoSmoothlyAt atTop u v (N.map (t, y)))
    {z : ℕ → ℝ → MonopoleFloer.Field N.datum.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    (hzu : ∀ᶠ n in atTop, ∀ t ∈ J, N.time (u n) t = 0 ∧ z n t = N.slice (u n) t) :
    ∃ y, IsSmoothFamily y ∧ ∀ a b, Icc a b ⊆ J → TendsToPath N.datum.frame (Icc a b) z y := by
  have he := N.datum.isLocalFrameOn
  have hN {t : ℝ} (ht : t ∈ J) : t ∈ N.times := hJN t ht ⟨by linarith, by linarith⟩
  obtain ⟨c, y, hcy, hv⟩ := N.exists_path_of_margin hv hδ hJN
  have hy : IsSmoothFamily y := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hcy,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hcy⟩
  have hv0 {t : ℝ} (ht : t ∈ J) : N.time v t = 0 := funext fun x => by
    have h1 (v : M → PairSpace) : N.time v t x = (v (N.map (t, x))).fst 0 :=
      congrArg (fun q : PairSpace => q.fst 0) (N.toPath_time_slice v (t, x))
    have h2 : Continuous fun q : PairSpace => q.fst 0 := by fun_prop
    refine (h1 v).trans (tendsto_nhds_unique (((h2.tendsto _).comp (hc t ht x).tendsto_apply).congr'
      ?_) tendsto_const_nhds)
    filter_upwards [hzu] with n hn
    exact (h1 (u n)).symm.trans (congrFun (hn t ht).1 x)
  refine ⟨y, hy, fun a b hab s hs t ht k => ?_⟩
  have hK : IsCompact (Icc s t ×ˢ (univ : Set N.datum.Slice)) := isCompact_Icc.prod isCompact_univ
  have hc' := InstantonFloer.isLocalFrameOn_cylinderFrame he
  have hst {p : ℝ × N.datum.Slice} (hp : p ∈ Icc s t ×ˢ (univ : Set N.datum.Slice)) : p.1 ∈ J :=
    hab ⟨hs.1.trans hp.1.1, hp.1.2.trans ht.2⟩
  have h1 := isSupClose_of_tendstoNearM (f := fun n => slabField 0 (z n)) (g := slabField 0 y) hc'
    hK (fun p hp => ((N.tendstoSmoothlyAt_iff (hN (hst hp)) p.2).1 (hc p.1 (hst hp) p.2)).congr
      ((hJ.prod isOpen_univ).mem_nhds ⟨hst hp, trivial⟩) (hzu.mono fun n hn q hq => ?_)
        fun q hq => ?_) k
  · obtain ⟨C, hC⟩ := exists_sobolevSize_le hc' hK k PairSpace
    exact tendsto_zero_of_le_mul ENNReal.coe_ne_top h1 (Eventually.of_forall fun n => hC _
      ((contMDiff_slabField (c := 0) contMDiff_const (hz n)).sub
        (contMDiff_slabField (c := 0) contMDiff_const hy)))
  · simp [slabField, hn q.1 hq.1]
  · simp [slabField, hv0 hq.1, (hv q.1 hq.1).self_of_nhds.2]

/-- An integral over times on one side of zero. -/
private theorem integral_le_of_sign {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {σ : ℝ}
    (hσ : σ * σ = 1) {R s a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, R ≤ σ * t ∧ σ * t ≤ s) :
    ∫ t in a..b, f t ≤ ∫ t in R..s, f (σ * t) := by
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at ha hb ⊢
    exact intervalIntegral.integral_mono_interval ha.1 hab hb.2 (ae_of_all _ h0)
      (hf.intervalIntegrable _ _)
  · simp only [neg_one_mul] at ha hb ⊢
    rw [← neg_neg a, ← neg_neg b, ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_mono_interval hb.1 (neg_le_neg hab) ha.2
      (ae_of_all _ fun t => h0 _) ((hf.comp continuous_neg).intervalIntegrable _ _)

omit [I.Boundaryless] in
/-- The energy of the trajectory on an end. -/
private theorem End.energy_le (e : S.End) {v : M → PairSpace} {J : Set ℝ}
    {z : ℝ → MonopoleFloer.Field e.datum.Slice} (hz : IsFlowOn e.datum.isLocalFrameOn e.datum.field
      (fun _ => e.datum.perturbation) J z) (hzv : ∀ t ∈ J, z t = e.slice v t) {R s a b B : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, R ≤ e.sign * t ∧ e.sign * t ≤ s)
    (hJ : ∀ t, R ≤ t → t ≤ s → e.sign * t ∈ J)
    (hB :
      let g (t : ℝ) := gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation
        (e.slice v (e.sign * t))
      ∫ t in R..s, fieldInner e.datum.frame (g t) (g t) ≤ B) :
    ∫ t in a..b, fieldNorm e.datum.frame 0 (timeDeriv 1 z t) ^ 2 ≤ 4 * B := by
  have he := e.datum.isLocalFrameOn
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have hRs : R ≤ s := (h a (left_mem_Icc.2 hab)).1.trans (h a (left_mem_Icc.2 hab)).2
  refine (integral_le_of_sign ((continuous_fieldNorm_family he hv 0).pow 2)
    (fun t => sq_nonneg _) e.sign_mul_self hab h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB zero_le_four)
  rw [← intervalIntegral.integral_const_mul]
  have h1 : EqOn (fun t => 4 * fieldInner e.datum.frame (timeDeriv 1 z (e.sign * t))
      (timeDeriv 1 z (e.sign * t))) (fun t => 4 * fieldInner e.datum.frame
        (gradient he e.datum.field e.datum.perturbation (e.slice v (e.sign * t)))
        (gradient he e.datum.field e.datum.perturbation (e.slice v (e.sign * t)))) (uIcc R s) := by
    intro t ht
    rw [uIcc_of_le hRs] at ht
    have h2 := hJ t ht.1 ht.2
    simp only [hz.2 _ h2, hzv _ h2]
    simp [fieldInner]
  rw [← intervalIntegral.integral_congr h1]
  have hc : Continuous fun t => e.sign * t := by fun_prop
  exact intervalIntegral.integral_mono_on hRs
    ((((continuous_fieldNorm_family he hv 0).pow 2).comp hc).intervalIntegrable _ _)
    (((((contDiff_fieldInner he hv hv).continuous).comp hc).const_mul 4).intervalIntegrable _ _)
    fun t _ => fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hv _)

/-- **Broken limits at an end.**  Monopoles in temporal gauge on an end, with bounded energy, which
converge at bounded times have a subsequence which tends to a broken trajectory. -/
theorem End.exists_isBrokenLimit (e : S.End)
    (hM : IsMorse e.datum.isLocalFrameOn e.datum.field e.datum.perturbation univ) {R : ℝ}
    (hR : 0 < R) {b : ℕ → EReal} (hb : Tendsto b atTop (𝓝 ⊤)) {u : ℕ → M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n)) {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    (hc : S.pairs.ConvergesSmoothly univ u v)
    (ht : ∀ n (s : ℝ), R ≤ s → e.time (u n) (e.sign * s) = 0)
    (heq : ∀ n (s : ℝ), R ≤ s → (s : EReal) ≤ b n + 4 → ∀ y,
      S.equation (u n) (e.map (e.sign * s, y)) + e.term 1 (u n) (e.map (e.sign * s, y)) = 0)
    {B : ℝ} (hB : ∀ n (s : ℝ), (s : EReal) ≤ b n + 4 →
      let g (t : ℝ) := gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation
        (e.slice (u n) (e.sign * t))
      ∫ t in R..s, fieldInner e.datum.frame (g t) (g t) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice)
      (t : Fin (m + 1) → ℕ → ℝ) (w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice)
      (x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice), StrictMono ψ ∧
      e.IsBrokenLimit (R + 4) (b ∘ ψ) (u ∘ ψ) z t w x := by
  have hσσ (s : ℝ) : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h34 {a : EReal} {c d : ℝ} (hcd : c ≤ d) : a + c ≤ a + d :=
    add_le_add_right (EReal.coe_le_coe_iff.2 hcd) a
  set J : ℕ → Set ℝ := fun n => {t | R ≤ e.sign * t ∧ ((e.sign * t : ℝ) : EReal) ≤ b n + 4} with hJ
  have hconv (n : ℕ) : (J n).OrdConnected := by
    refine ⟨fun s hs t ht v hv => ?_⟩
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;>
      simp only [hJ, h, one_mul, neg_one_mul, mem_ofPred_eq] at hs ht ⊢
    · exact ⟨hs.1.trans hv.1, (EReal.coe_le_coe_iff.2 hv.2).trans ht.2⟩
    · exact ⟨ht.1.trans (neg_le_neg hv.2), (EReal.coe_le_coe_iff.2 (neg_le_neg hv.1)).trans hs.2⟩
  have hmargin {t : ℝ} (ht : R ≤ e.sign * t) : Icc (t - R / 2) (t + R / 2) ⊆ e.times := by
    intro s hs
    rw [e.mem_times]
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;>
      simp only [h, one_mul, neg_one_mul] at ht ⊢
    · linarith [hs.1]
    · linarith [hs.2]
  choose z hz hzu using fun n => e.toNeck.exists_isFlowOn_slice (hu n) (hconv n) (half_pos hR)
    (fun t ht => hmargin ht.1) (fun t h => by simpa only [hσσ] using ht n (e.sign * t) h.1)
    fun t h y => by simpa only [hσσ] using heq n (e.sign * t) h.1 h.2 y
  -- the energy
  have hE (n : ℕ) (a c : ℝ) (hac : a ≤ c) (h : ∀ t ∈ Icc a c, R + 4 - 3 ≤ e.sign * t ∧
      ((e.sign * t : ℝ) : EReal) ≤ b n + 3) : IsFlowOn e.datum.isLocalFrameOn e.datum.field
        (fun _ => e.datum.perturbation) (Icc a c) (z n) ∧
          ∫ t in a..c, fieldNorm e.datum.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ 4 * B := by
    have h1 {s : ℝ} (hs : (s : EReal) ≤ b n + 3) : (s : EReal) ≤ b n + 4 :=
      hs.trans (h34 (by norm_num : (3 : ℝ) ≤ 4))
    have h2 : ((max (e.sign * a) (e.sign * c) : ℝ) : EReal) ≤ b n + 4 := by
      rcases max_choice (e.sign * a) (e.sign * c) with h3 | h3 <;> rw [h3]
      · exact h1 (h a (left_mem_Icc.2 hac)).2
      · exact h1 (h c (right_mem_Icc.2 hac)).2
    refine ⟨⟨(hz n).1, fun t ht => (hz n).2 t ⟨by linarith [(h t ht).1], h1 (h t ht).2⟩⟩,
      e.energy_le (hz n) (hzu n) hac (fun t ht => ⟨by linarith [(h t ht).1], ?_⟩)
        (fun t h3 h4 => ?_) (hB n _ h2)⟩
    · rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;> rw [h]
      · exact le_max_of_le_right (by linarith [ht.2])
      · exact le_max_of_le_left (by linarith [ht.1])
    · simp only [hJ, mem_ofPred_eq, hσσ]
      exact ⟨h3, (EReal.coe_le_coe_iff.2 h4).trans h2⟩
  -- the limit at bounded times
  have hy : ∃ y, IsSmoothFamily y ∧ TendsToPath e.datum.frame (Icc (R + 4) (R + 4 + 1))
      (fun n s => z n (e.sign * s)) y := by
    have h1 : Continuous fun t => e.sign * t := by fun_prop
    obtain ⟨y, hy, h2⟩ := e.toNeck.exists_tendsToPath hv
      (J := {t | R < e.sign * t ∧ e.sign * t < R + 6})
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)) (half_pos hR)
      (fun t ht => hmargin ht.1.le) (fun t _ x => (MetricBundle.convergesSmoothly_iff isOpen_univ
        (fun n x _ => (hu n).isSmoothAt x) fun x _ => hv.isSmoothAt x).1 hc _ trivial)
      (fun n => (hz n).1) ((hb.eventually_const_le (EReal.coe_lt_top (R + 6))).mono
        fun n hn t h3 => ⟨by simpa only [hσσ] using ht n (e.sign * t) h3.1.le, hzu n t ⟨h3.1.le,
          ((EReal.coe_le_coe_iff.2 h3.2.le).trans hn).trans (le_add_of_nonneg_right zero_le_four)⟩⟩)
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h
    · refine ⟨y, hy, ?_⟩
      simpa only [h, one_mul] using h2 (R + 4) (R + 4 + 1) fun t ht => by
        simp only [h, one_mul, mem_ofPred_eq]
        constructor <;> linarith [ht.1, ht.2]
    · refine ⟨_, isSmoothFamily_comp hy contDiff_neg, fun a ha c hc k => ?_⟩
      have h3 := (h2 (-(R + 4 + 1)) (-(R + 4)) fun t ht => by
        simp only [h, neg_one_mul, mem_ofPred_eq]
        constructor <;> linarith [ht.1, ht.2]).neg e.datum.isLocalFrameOn (fun n => (hz n).1) hy
      simpa only [h, neg_one_mul] using h3 a ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩ c
        ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩ k
  obtain ⟨y, hy, hzy⟩ := hy
  obtain ⟨ψ, hψ, m, τ, w, x, hw, hx, hlim, hfirst, hmoves⟩ := hM.exists_tendsToBroken_ray
    e.datum.contMDiff_field e.datum.field_ne_zero e.datum.isTame e.sign_mul_self hb
      (fun n => (hz n).1) (fun n a c hac h => (hE n a c hac h).imp_left IsFlowOn.isFlowIn) hy hzy
  have hb4 (n : ℕ) {s : ℝ} (h1 : R + 4 ≤ s) (h2 : (s : EReal) ≤ b (ψ n)) :
      R ≤ s ∧ (s : EReal) ≤ b (ψ n) + 4 :=
    ⟨by linarith, h2.trans (le_add_of_nonneg_right zero_le_four)⟩
  refine ⟨ψ, m, _, τ, w, x, hψ, hlim, fun n => isSmoothFamily_comp (hz _).1
    (contDiff_const.mul contDiff_id), fun n => ?_, fun n s hs _ => ht _ s (by linarith),
    fun n s hs hsb => (hzu _ _ ?_).symm, hw, hx, hfirst, hmoves⟩
  · simp only [hσσ]
    exact ⟨(hz _).1, fun t ht => (hz _).2 t (hb4 n ht.1 ht.2)⟩
  · simp only [hJ, mem_ofPred_eq, hσσ]
    exact hb4 n hs hsb

omit [I.Boundaryless] in
/-- **Subsequences of broken limits**, which depend only on the fields on the end. -/
theorem End.IsBrokenLimit.comp {e : S.End} {R : ℝ} {b : ℕ → EReal} (hb : Tendsto b atTop (𝓝 ⊤))
    {u u' : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ}
    {t : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
    {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice} (h : e.IsBrokenLimit R b u z t w x)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hR : 0 < R)
    (hu : ∀ n, ∀ y ∈ e.map.target, u' n y = u (ψ n) y) :
    e.IsBrokenLimit R (b ∘ ψ) u' (z ∘ ψ) (fun i => t i ∘ ψ) w x := by
  have hu' (n : ℕ) {s : ℝ} (hs : R ≤ s) :
      e.time (u' n) (e.sign * s) = e.time (u (ψ n)) (e.sign * s) ∧
        e.slice (u' n) (e.sign * s) = e.slice (u (ψ n)) (e.sign * s) :=
    e.time_slice_eq fun y => (hu n _ (e.map.map_source (by
      rw [e.source_map, mem_prod, e.mem_times, ← mul_assoc, e.sign_mul_self, one_mul]
      exact ⟨hR.trans_le hs, trivial⟩))).trans (e.toPath_time_slice (u (ψ n)) _).symm
  refine ⟨h.toTendsToBroken.comp hψ.tendsto_atTop fun i s hs => ?_,
    fun n => h.isSmoothFamily_path _, fun n => h.isFlowOn _,
    fun n s hs hsb => (hu' n hs).1.trans (h.time_eq_zero _ s hs hsb),
    fun n s hs hsb => (hu' n hs).2.trans (h.slice_eq _ s hs hsb), h.isSmoothFamily, h.isSmoothField,
    fun n => h.first _, fun i hi => (h.moves i hi).imp (fun h1 n => h1 _) fun h1 =>
      ⟨fun s => hψ.tendsto_atTop.eventually (h1.1 s), h1.2⟩⟩
  -- the times near the times `t i` do not depend on the subsequence
  obtain ⟨n, hn⟩ := hs.exists
  rcases eq_or_ne i 0 with rfl | hi
  · have h1 : R ≤ R + s := hn.1.trans_eq (by simp only [h.first])
    simp only [h.first]
    exact (hb.eventually_const_le (EReal.coe_lt_top (R + s))).mono fun n hn => ⟨h1, hn⟩
  · refine ((h.tendsto_sub 0 i (Fin.pos_of_ne_zero hi)).eventually_ge_atTop (-s)).and ?_ |>.mono
      fun n hn => ⟨by linarith [hn.1, h.first n], hn.2⟩
    rcases h.moves i hi with h1 | h1
    · have h2 : ((t i (ψ n) + s : ℝ) : EReal) ≤ b (ψ n) := hn.2
      rw [← h1, EReal.coe_le_coe_iff] at h2
      exact .of_forall fun n => (EReal.coe_le_coe_iff.2 (by linarith)).trans_eq (h1 n)
    · exact h1.1 s

end FurtherProofs.MonopoleKnot.SpincBundle
