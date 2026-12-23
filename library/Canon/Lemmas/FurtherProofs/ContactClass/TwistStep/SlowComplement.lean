/-
The surface of a twist without the upper circles is connected.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.CrossOnce
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.ParallelBand
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SlowCircles

/-!
# The complement of the upper circles of a twist

The slowly climbing circle of the twisted band crosses the circle at one height in that band once.
So a parallel of the latter joins its two sides, and the surface is connected off the circles at
one height and this circle.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.isPreconnected_compl_slow`: this connectedness.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (graphCircle range_graphCircle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The heights climb strictly over the page. -/
theorem strictMonoOn_slowHeight {κ ε k : ℝ} (hε : 0 < ε) :
    StrictMonoOn (slowHeight κ ε k) (Icc 0 π) := fun s hs t ht hst => by
  have := Real.strictAntiOn_cos hs ht hst
  unfold slowHeight
  nlinarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S}

namespace IsTwistSurface

variable (h : IsTwistSurface a G B Q i₀ κ z) (hs : IsSlowTwist G B i₀ κ ε k)
include h hs

/-- Near the height `κ` the twisted circle misses the band `i₀` off the page. -/
private theorem exists_pos_forall_ne : ∃ δ > 0, ∀ r, |r| < δ → ∀ t s : ℝ, Real.sin t ≤ 0 →
    B (t, slowHeight κ ε k t) ≠ G i₀ (s, κ + r) := by
  have hBc : Continuous fun t => B (t, slowHeight κ ε k t) :=
    h.isBand_twisted.contMDiff.continuous.comp
      (continuous_id.prodMk contDiff_slowHeight.continuous)
  have hper : Periodic (fun t => (B (t, slowHeight κ ε k t), Real.sin t)) (2 * π) := fun t =>
    Prod.ext (h.isBand_twisted.periodic_graph periodic_slowHeight t) (Real.sin_add_two_pi t)
  set K : Set S := (fun t => B (t, slowHeight κ ε k t)) '' (Icc 0 (2 * π) ∩ {t | Real.sin t ≤ 0})
  have hK : IsClosed K := ((isCompact_Icc.inter_right
    (isClosed_le Real.continuous_sin continuous_const)).image hBc).isClosed
  have hmem : ∀ t, Real.sin t ≤ 0 → B (t, slowHeight κ ε k t) ∈ K := fun t ht => by
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨u, ⟨Ico_subset_Icc_self hu, (congrArg Prod.snd he).symm.trans_le ht⟩,
      (congrArg Prod.fst he).symm⟩
  have hGc : Continuous fun p : ℝ × ℝ => G i₀ (p.1, κ + p.2) :=
    (h.isBand i₀).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := (0 : ℝ)))
    (hK.isOpen_compl.preimage hGc) (by
      rintro ⟨s, r⟩ ⟨-, hr⟩ ⟨t, ht, he⟩
      obtain rfl : r = 0 := hr
      exact hs.apply_ne t s ht.2 (he.trans (congrArg (fun y => G i₀ (s, y)) (add_zero κ))))
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨δ, hδ, fun r hr t s ht he => ?_⟩
  have hp : Periodic (fun s => G i₀ (s, κ + r)) (2 * π) := fun s => (h.isBand i₀).periodic s _
  obtain ⟨s', hs', he'⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos s
  have hr' : r ∈ v := hδv (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  refine huv (mk_mem_prod (hu (Ico_subset_Icc_self hs')) hr') ?_
  show G i₀ (s', κ + r) ∈ K
  rw [← show G i₀ (s, κ + r) = G i₀ (s', κ + r) from he', ← he]
  exact hmem t ht

/-- **The surface is connected off the circles at one height and the twisted circle.** -/
theorem isPreconnected_compl_slow
    (hb : IsPreconnected (circleSet (levelCircles G κ))ᶜ) :
    IsPreconnected (circleSet (levelCircles G κ) ∪ range (slowCircles G B i₀ κ ε k i₀))ᶜ := by
  obtain ⟨hε, hε'⟩ := hs.slope_mem
  obtain ⟨hk, hk'⟩ := hs.shift_mem
  obtain ⟨hκ, hκ'⟩ := h.height_mem
  obtain ⟨δ₀, hδ₀, hfree⟩ := h.exists_pos_forall_ne hs
  obtain ⟨δ, hδ, hδlt⟩ := exists_between (lt_min hδ₀ (half_pos hε))
  have h1 : δ < δ₀ := hδlt.trans_le (min_le_left _ _)
  have h2 : δ < ε / 2 := hδlt.trans_le (min_le_right _ _)
  have hBs := h.isBand_twisted.isSmoothEmbedding_graph contDiff_slowHeight periodic_slowHeight
    (h.abs_slowHeight_lt hs)
  have hrange : range (slowCircles G B i₀ κ ε k i₀) =
      range fun t => bandAlong B (slowHeight κ ε k) (1 / 2) (t, 0) := by
    rw [range_graphCircle ((h.isBand_update i₀).periodic_graph periodic_slowHeight), update_self]
    simp [bandAlong]
  have hcore : ∀ t, bandAlong B (slowHeight κ ε k) (1 / 2) (t, 0) =
      slowCircles G B i₀ κ ε k i₀ (Circle.exp t) := fun t => by
    rw [h.slow_exp, update_self]
    simp [bandAlong]
  have hmax : ∀ t, |slowHeight κ ε k t| + 1 / 2 ≤ 1 := fun t => by
    obtain ⟨h3, h4⟩ := h.slowHeight_mem hs t
    rw [abs_of_pos h3]
    exact le_sub_iff_add_le.1 (h4.le.trans (by norm_num))
  -- the crossing with the circle at the height `κ` and with its parallel
  have hpi := Real.pi_pos
  set t₁ := Real.arccos k
  have ht₁ : t₁ ∈ Ioo 0 π := ⟨Real.arccos_pos.2 (hk'.trans_le (by norm_num)), lt_of_le_of_ne
      (Real.arccos_le_pi k)
    fun e => (Real.arccos_eq_pi.1 e).not_gt (lt_of_le_of_lt (by norm_num) hk)⟩
  have hcos₁ : Real.cos t₁ = k := Real.cos_arccos (le_trans (by norm_num) hk.le)
      (hk'.le.trans (by norm_num))
  have hq : δ / ε < 1 / 2 := by rw [div_lt_iff₀ hε]; linarith
  have hq0 : 0 < δ / ε := div_pos hδ hε
  set t₂ := Real.arccos (k - δ / ε)
  have ht₂ : t₂ ∈ Ioo 0 π := ⟨Real.arccos_pos.2 (by linarith), lt_of_le_of_ne
    (Real.arccos_le_pi _) fun e => by linarith [Real.arccos_eq_pi.1 e]⟩
  have hcos₂ : Real.cos t₂ = k - δ / ε := Real.cos_arccos (by linarith) (by linarith)
  have hslow₁ : slowHeight κ ε k t₁ = κ := (slowHeight_eq_iff hε.ne').2 hcos₁
  have hslow₂ : slowHeight κ ε k t₂ = κ + δ := by
    rw [slowHeight, hcos₂, sub_sub_cancel, mul_div_cancel₀ _ hε.ne']
  have hmono := strictMonoOn_slowHeight (κ := κ) (k := k) hε
  have h12 : t₁ < t₂ := (hmono.lt_iff_lt (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂)).1 (by
    rw [hslow₁, hslow₂]
    exact lt_add_of_pos_right _ hδ)
  have hsin : ∀ t ∈ Ioo 0 π, 0 < Real.sin t := fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hturn : ∀ {s t : ℝ}, t ∈ Ioo s (s + 2 * π) → ¬ ∃ m : ℤ, t = s + m * (2 * π) := by
    rintro s t ht ⟨m, rfl⟩
    have hm0 : (0 : ℝ) < m := by nlinarith [ht.1]
    have hm1 : (m : ℝ) < 1 := by nlinarith [ht.2]
    norm_cast at hm0 hm1
    omega
  have hG : Continuous (G i₀) := (h.isBand i₀).contMDiff.continuous
  -- the points of the strip about the twisted circle that are above the height `κ`
  have habove : ∀ t ∈ Ioo 0 π, ∀ y, κ < slowHeight κ ε k t + 1 / 2 * y → |y| < 1 →
      bandAlong B (slowHeight κ ε k) (1 / 2) (t, y) =
        G i₀ (t, slowHeight κ ε k t + 1 / 2 * y) ∧
      bandAlong B (slowHeight κ ε k) (1 / 2) (t, y) ∉ circleSet (levelCircles G κ) := by
    intro t ht y hy hy1
    have e : bandAlong B (slowHeight κ ε k) (1 / 2) (t, y) =
        G i₀ (t, slowHeight κ ε k t + 1 / 2 * y) := h.twisted_apply _ (hsin t ht).le
    refine ⟨e, ?_⟩
    rw [e, h.mem_level_iff i₀ (abs_height_along_lt (by norm_num) hmax t hy1)]
    exact hy.ne'
  have hclosed : ∀ c : Circle → S, Continuous c → IsClosed (range c) := fun c hc =>
    (isCompact_range hc).isClosed
  rw [hrange]
  refine isPreconnected_compl_union_core (t₁ := t₁)
    (P := (fun t => G i₀ (t, κ + δ)) '' Ioo t₂ (t₂ + 2 * π))
    (isClosed_iUnion_of_finite fun i => hclosed _ ((h.isBand i).isSmoothEmbedding_graph
      contDiff_const (fun _ => rfl) fun _ => h.abs_level_lt).contMDiff.continuous) hb
    (isBand_along h.isBand_twisted contDiff_slowHeight periodic_slowHeight (by norm_num) hmax)
    ?_ (fun t ht hm => ?_) ?_ (isPreconnected_Ioo.image _ (hG.comp (by fun_prop)).continuousOn)
    ?_ ?_
  · rw [hcore, h.slow_exp_of_sin i₀ (Or.inr (hsin t₁ ht₁).le), hslow₁, h.mem_level_iff i₀
      h.abs_level_lt]
  · rw [hcore] at hm
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨-, hc, -, h0⟩ := h.exists_of_mem_inter hs hu
    exact hturn ht (exists_eq_add_of_cos_eq (hc.trans hcos₁.symm) (hsin t₁ ht₁) (h0 rfl))
  · rw [← hrange]
    exact hclosed _ ((h.isBand_update i₀).isSmoothEmbedding_graph contDiff_slowHeight
      periodic_slowHeight (h.abs_slowHeight_lt hs)).contMDiff.continuous
  · rintro _ ⟨t, ht, rfl⟩ (hm | ⟨s, hm⟩)
    · linarith [(h.mem_level_iff i₀ (abs_lt.2
        ⟨lt_add_of_lt_of_nonneg (lt_of_le_of_lt (by norm_num) hκ) hδ.le, by linarith⟩)).1 hm]
    · simp only [hcore, h.slow_exp, update_self] at hm
      by_cases hs0 : Real.sin s ≤ 0
      · exact hfree δ (by rwa [abs_of_pos hδ]) s t hs0 hm
      rw [not_le] at hs0
      rw [h.twisted_apply (s, slowHeight κ ε k s) hs0.le] at hm
      obtain ⟨h3, m, hm⟩ := (h.isBand i₀).injective (s, slowHeight κ ε k s) (t, κ + δ)
        (h.abs_slowHeight_lt hs s) (abs_lt.2
            ⟨lt_add_of_lt_of_nonneg (lt_of_le_of_lt (by norm_num) hκ) hδ.le, by linarith⟩) hm
      simp only at h3 hm
      have hc : Real.cos s = Real.cos t₂ := by
        rw [← hslow₂, slowHeight, slowHeight, add_right_inj] at h3
        linarith [mul_left_cancel₀ hε.ne' h3]
      obtain ⟨l, hl⟩ := exists_eq_add_of_cos_eq hc (hsin t₂ ht₂) hs0
      exact hturn ht ⟨l - m, by push_cast; linarith⟩
  · rintro σ (rfl | rfl)
    · obtain ⟨s, hs₁, hs₂⟩ := exists_between h12
      have hsI : s ∈ Ioo 0 π := ⟨ht₁.1.trans hs₁, hs₂.trans ht₂.2⟩
      have h3 := hmono (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self hsI) hs₁
      have h4 := hmono (Ioo_subset_Icc_self hsI) (Ioo_subset_Icc_self ht₂) hs₂
      rw [hslow₁] at h3
      rw [hslow₂] at h4
      refine ⟨s, ⟨hs₁, by linarith [hsI.2, ht₁.1]⟩, 2 * (κ + δ - slowHeight κ ε k s),
        ⟨mul_pos zero_lt_two (sub_pos.2 h4), by linarith⟩, fun r hr =>
            (habove s hsI _ (by linarith [hr.1]) ?_).2, ?_⟩
      · rw [one_mul, abs_of_nonneg hr.1]
        linarith [hr.2]
      · rw [(habove s hsI _ (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)).1]
        refine ⟨s + 2 * π, ⟨by linarith [hsI.1, ht₂.2], add_lt_add_of_lt_of_le hs₂ le_rfl⟩, ?_⟩
        simp only [(h.isBand i₀).periodic]
        congr 2
        ring
    · obtain ⟨s, hs₂, hsπ⟩ := exists_between ht₂.2
      have hsI : s ∈ Ioo 0 π := ⟨ht₂.1.trans hs₂, hsπ⟩
      have h4 := hmono (Ioo_subset_Icc_self ht₂) (Ioo_subset_Icc_self hsI) hs₂
      rw [hslow₂] at h4
      obtain ⟨-, h5⟩ := h.slowHeight_mem hs s
      refine ⟨s, ⟨h12.trans hs₂, by linarith [ht₁.1]⟩, 2 * (slowHeight κ ε k s - (κ + δ)),
        ⟨mul_pos zero_lt_two (sub_pos.2 h4), by linarith⟩, fun r hr =>
            (habove s hsI _ (by linarith [hr.2]) ?_).2, ?_⟩
      · rw [neg_one_mul, abs_neg, abs_of_nonneg hr.1]
        linarith [hr.2]
      · rw [(habove s hsI _ (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)).1]
        refine ⟨s, ⟨hs₂, by linarith [ht₂.1]⟩, ?_⟩
        show G i₀ (s, κ + δ) = _
        congr 2
        ring

end IsTwistSurface

end FurtherProofs.ContactClass

end
