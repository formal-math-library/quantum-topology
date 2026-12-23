/-
An arc of a bordered diagram made into a smooth circle at the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.SmoothedArcs

/-!
# Smoothed arcs

The loop of an arc of a bordered diagram has a corner at the puncture.  Inside the disc of radius
`1/4` about the puncture its two rays are joined by a smooth curve, so that it becomes a smoothly
embedded circle.

## Main definitions

* `BorderedFloer.GeneratorCount.IsSmoothedArc`: the circle.

## Main results

* `BorderedFloer.GeneratorCount.exists_smoothedArc`: every arc can be smoothed.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.NiceCode
open scoped Real Manifold ContDiff

noncomputable section

namespace BorderedFloer.GeneratorCount

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The circle is the arc of `q`, smoothed inside the disc of radius `1/4` about the puncture. -/
structure IsSmoothedArc (q : Fin (4 * k)) (c : Circle → H.Surface) : Prop where
  /-- The circle is smoothly embedded. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c
  /-- It is the arc off the disc. -/
  mem_range_iff : ∀ x ∉ disc H (1 / 4), x ∈ range c ↔ x ∈ range (H.arc (Z.matching q))
  /-- A path runs once round it, up to the time one along the arc from the ray of `q` to that of
  the partner and then back inside the disc of radius `1/2`. -/
  exists_path : ∃ g : ℝ → H.Surface, range c = g '' Ico 0 2 ∧ ContinuousOn g (Icc 0 2) ∧
    InjOn g (Ico 0 2) ∧ g 0 = rayPoint H q (1 / 2) ∧ g 1 = rayPoint H (Z.partner q) (1 / 2) ∧
    g 2 = g 0 ∧ g '' Icc 0 1 = range (H.arc (Z.matching q)) \ H.endChart.symm '' ball 0 (1 / 2) ∧
    ∀ t ∈ Icc (1 : ℝ) 2, g t ∈ disc H (1 / 2)

/-- **Every arc can be smoothed at the puncture.** -/
theorem exists_smoothedArc (q : Fin (4 * k)) : ∃ c, IsSmoothedArc H q c := by
  have := SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨δ, b, r₀, r₁, hb⟩ := exists_arcBody H q (ρ := 1 / 2) (by norm_num)
  have h2 : ∀ᶠ t in 𝓝 (2 : ℝ), r₀ (t - 2) ∈ Ioo (0 : ℝ) 1 ∧
      b (t - 2) = rayPoint H q (r₀ (t - 2)) ∧ ContDiffAt ℝ ∞ r₀ (t - 2) ∧
      0 < deriv r₀ (t - 2) :=
    ((continuous_sub_right (2 : ℝ)).tendsto' (2 : ℝ) 0 (by norm_num)).eventually hb.start
  have hshift : ∀ {f : ℝ → ℝ} {c t : ℝ}, ContDiffAt ℝ ∞ f (t - c) →
      ContDiffAt ℝ ∞ (fun u => f (u - c)) t ∧ deriv (fun u => f (u - c)) t = deriv f (t - c) :=
    fun {f c t} hf => ⟨hf.comp (f := fun u : ℝ => u - c) t (contDiffAt_id.sub contDiffAt_const),
      ((hf.differentiableAt (by simp)).hasDerivAt.comp_sub_const t c).deriv⟩
  -- the signed radius in the join
  obtain ⟨κ, hκs, hκd, hκ1, hκ2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => -r₁ t) (κ₂ := fun t => r₀ (t - 2)) (one_lt_two : (1 : ℝ) < 2)
    (by filter_upwards [hb.finish] with t ⟨_, _, hc, hd⟩
        exact ⟨hc.neg, by rw [deriv.fun_neg]; linarith⟩)
    (by filter_upwards [h2] with t ⟨_, _, hc, hd⟩
        exact ⟨(hshift hc).1, (hshift hc).2.symm ▸ hd⟩)
    (by simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb.finish_eq, hb.start_eq]; norm_num)
  have hκv : κ 1 = -(1 / 2) ∧ κ 2 = 1 / 2 := by
    refine ⟨?_, ?_⟩
    · rw [hκ1.self_of_nhds]; simp only [hb.finish_eq]
    · rw [hκ2.self_of_nhds]; simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb.start_eq]
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκI : ∀ t ∈ Ioo (1 : ℝ) 2, |κ t| < 1 / 2 := fun t ht =>
    abs_lt.2 ⟨by linarith [hκm ht.1, hκv.1], by linarith [hκm ht.2, hκv.2]⟩
  have hang := H.angle_spec.2
  have hne : H.angle (Z.partner q) ≠ H.angle q := H.angle_spec.1.injective.ne (Z.partner_ne q)
  -- the join
  set J : ℝ → H.Surface := fun u =>
    H.endChart.symm (joinPath (H.angle (Z.partner q)) (H.angle q) u)
  have hJl : ∀ u ≤ -(1 / 4 : ℝ), J u = rayPoint H (Z.partner q) (-u) := fun u hu => by
    simp only [J, joinPath_of_le _ _ hu]; rfl
  have hJr : ∀ u, (1 / 4 : ℝ) ≤ u → J u = rayPoint H q u := fun u hu => by
    simp only [J, joinPath_of_ge _ _ hu]; rfl
  set g : ℝ → H.Surface := fun t => if t ≤ 1 then b t else J (κ t) with hg
  -- the germs at the junctions
  have j1 : ∀ᶠ t in 𝓝 (1 : ℝ), J (κ t) = b t := by
    filter_upwards [hκ1, hb.finish, (hκs.continuous.tendsto' (1 : ℝ) (-(1 / 2))
      hκv.1).eventually (Iio_mem_nhds (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num))]
      with t hκt ⟨_, hbt, _, _⟩ hlt
    rw [hJl _ (le_of_lt (show κ t < -(1 / 4) from hlt)), hκt, neg_neg, hbt]
  have j2 : ∀ᶠ t in 𝓝 (2 : ℝ), J (κ t) = b (t - 2) := by
    filter_upwards [hκ2, h2, (hκs.continuous.tendsto' (2 : ℝ) (1 / 2)
      hκv.2).eventually (Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num))]
      with t hκt ⟨_, hbt, _, _⟩ hlt
    rw [hJr _ (le_of_lt (show 1 / 4 < κ t from hlt)), hκt, hbt]
  -- where the parts lie
  have hout : ∀ t ∈ Icc (0 : ℝ) 1,
      b t ∈ range (H.arc (Z.matching q)) ∧ b t ∉ H.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    hb.image_eq.subset ⟨t, ht, rfl⟩
  have hin : ∀ {u : ℝ}, |u| < 1 / 2 → J u ∈ H.endChart.symm '' ball 0 (1 / 2) := fun {u} hu =>
    ⟨_, mem_ball_zero_iff.2 (norm_joinPath_lt _ _ (by norm_num) hu), rfl⟩
  have hJi : ∀ {u v : ℝ}, |u| < 1 → |v| < 1 → J u = J v → u = v := fun hu hv h =>
    joinPath_injective (hang _) (hang q) hne (H.endChart.symm.injOn
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hu))
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hv)) h)
  have hgi : ∀ t ∈ Icc (0 : ℝ) 1, g t = b t := fun t ht => if_pos ht.2
  have hgo : ∀ t ∈ Ioo (1 : ℝ) 2, g t = J (κ t) := fun t ht => if_neg (not_le.2 ht.1)
  have hinj : InjOn g (Ico 0 2) := by
    intro t ht t' ht' he
    have hIb : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ∈ Ioo (-δ) (1 + δ) := fun hu hu' =>
      ⟨by linarith [hb.pos], by linarith [hb.pos]⟩
    simp only [hg] at he
    split_ifs at he with a c c
    · exact hb.injOn (hIb ht.1 a) (hIb ht'.1 c) he
    · exact absurd (he ▸ hin (hκI t' ⟨not_le.1 c, ht'.2⟩)) (hout t ⟨ht.1, a⟩).2
    · exact absurd (he ▸ hin (hκI t ⟨not_le.1 a, ht.2⟩)) (hout t' ⟨ht'.1, c⟩).2
    · exact hκm.injective (hJi ((hκI t ⟨not_le.1 a, ht.2⟩).trans (by norm_num))
        ((hκI t' ⟨not_le.1 c, ht'.2⟩).trans (by norm_num)) he)
  have hreg : ∀ t ∈ Ico (0 : ℝ) 2, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ g t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) g t ≠ 0 := by
    have hleft : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ b t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) b t ≠ 0 := fun t ht =>
      have hI : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1, hb.pos], by linarith [ht.2, hb.pos]⟩
      ⟨hb.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2), hb.mfderiv_ne_zero t hI⟩
    have hmid : ∀ {t : ℝ}, |κ t| < 1 / 2 → ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => J (κ u)) t ∧
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => J (κ u)) t ≠ 0 := by
      intro t ht
      obtain ⟨h1, h2⟩ := joinPath_regular hne (κ t)
      refine symm_regular H (γ := fun u => joinPath (H.angle (Z.partner q)) (H.angle q) (κ u))
        (h1.comp t hκs.contDiffAt) (fun h0 => h2 ?_)
        ((norm_joinPath_lt _ _ (by norm_num) ht).trans (by norm_num))
      have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ)
            (fun u => joinPath (H.angle (Z.partner q)) (H.angle q) (κ u)) t =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (joinPath (H.angle (Z.partner q)) (H.angle q)) (κ t)).comp
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) κ t) :=
        mfderiv_comp t (h1.contMDiffAt.mdifferentiableAt (by simp))
          (hκs.contMDiff.mdifferentiable (by simp) t)
      rw [h0] at hcomp
      refine eq_zero_of_comp_toSpanSingleton (hκd t).ne' _ ?_
      have hF : (mfderiv 𝓘(ℝ) 𝓘(ℝ) κ t : ℝ →L[ℝ] ℝ) =
          ContinuousLinearMap.toSpanSingleton ℝ (deriv κ t) := by
        rw [mfderiv_eq_fderiv]
        exact ((hκs.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv
      rw [← hF]
      exact hcomp.symm
    intro t ht
    suffices ∃ f : ℝ → H.Surface, g =ᶠ[𝓝 t] f ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ≠ 0 by
      obtain ⟨f, he, h1, h2⟩ := this
      refine ⟨h1.congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq]
      exact h2
    rcases lt_trichotomy t 1 with h | rfl | h
    · refine ⟨_, ?_, hleft t ⟨ht.1, h.le⟩⟩
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [hg, le_of_lt (show u < 1 from hu)]
    · refine ⟨_, ?_, hleft 1 ⟨zero_le_one, le_rfl⟩⟩
      filter_upwards [j1] with u hj
      simp only [hg]
      split_ifs
      exacts [rfl, hj]
    · refine ⟨_, ?_, hmid (hκI t ⟨h, ht.2⟩)⟩
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp only [hg, if_neg (not_le.2 (show (1 : ℝ) < u from hu))]
  have hT : Tendsto (fun t : ℝ => t + 2) (𝓝 0) (𝓝 2) :=
    (continuous_add_const 2).tendsto' 0 2 (by norm_num)
  have hper : ∀ᶠ t in 𝓝 (0 : ℝ), g (t + 2) = g t := by
    filter_upwards [hT.eventually j2, hT.eventually (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t hj ht1 ht2
    simp only [hg, if_pos (le_of_lt (show t < 1 from ht2)),
      if_neg (not_le.2 (show 1 < t + 2 from ht1)), hj, add_sub_cancel_right]
  obtain ⟨c, hc, hcr⟩ := exists_circle_of_period (E := ℂ) (g := g) (by norm_num : (0 : ℝ) < 2)
    hreg hper hinj
  have hend : g 2 = g 0 := by simpa using hper.self_of_nhds
  have hb0 : b 0 = rayPoint H q (1 / 2) := by
    have := hb.start.self_of_nhds.2.1
    rwa [hb.start_eq] at this
  have hb1 : b 1 = rayPoint H (Z.partner q) (1 / 2) := by
    have := hb.finish.self_of_nhds.2.1
    rwa [hb.finish_eq] at this
  have hg0 : g 0 = b 0 := hgi 0 ⟨le_rfl, zero_le_one⟩
  have hray : ∀ p : Fin (4 * k), rayPoint H p (1 / 2) ∈ disc H (1 / 2) := fun p =>
    ⟨_, by rw [mem_closedBall_zero_iff]; simp [Complex.norm_exp_ofReal_mul_I], rfl⟩
  refine ⟨c, hc, fun x hx => ⟨?_, ?_⟩, g, hcr, fun t ht => ?_, hinj, hg0.trans hb0,
    (hgi 1 ⟨zero_le_one, le_rfl⟩).trans hb1, hend, (image_congr hgi).trans hb.image_eq,
    fun t ht => ?_⟩
  · rw [hcr]
    rintro ⟨t, ht, rfl⟩
    rcases le_or_gt t 1 with h | h
    · rw [hgi t ⟨ht.1, h⟩]
      exact (hout t ⟨ht.1, h⟩).1
    · rw [hgo t ⟨h, ht.2⟩] at hx ⊢
      have hu := hκI t ⟨h, ht.2⟩
      rcases le_or_gt |κ t| (1 / 4) with h4 | h4
      · exact absurd ⟨_, mem_closedBall_zero_iff.2
          (norm_joinPath _ _ (κ t) ▸ (joinRadius_bounds (κ t)).2 h4), rfl⟩ hx
      rcases lt_abs.1 h4 with h4 | h4
      · rw [hJr (κ t) h4.le]
        exact (rayPoint_spec H q ⟨by linarith, by linarith [(abs_lt.1 hu).2]⟩).2.2.2
      · rw [hJl (κ t) (by linarith), ← Z.matching_partner q]
        exact (rayPoint_spec H _ ⟨by linarith, by linarith [(abs_lt.1 hu).1]⟩).2.2.2
  · intro hi
    rw [hcr]
    by_cases hd : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨p, hp, r, hr, rfl⟩ := exists_ray_of_mem_arc H hi hd hx
      have hm : ∀ {w : ℝ}, |w| < 1 / 2 → J w ∈ g '' Ico 0 2 := fun {w} hw => by
        obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
          hκs.continuous.continuousOn (show w ∈ Ioo (κ 1) (κ 2) by
            rw [hκv.1, hκv.2]; exact abs_lt.1 hw)
        exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, hgo t ht⟩
      rcases Z.eq_or_eq_partner hp with rfl | rfl
      · exact hJr r hr.1.le ▸ hm (by rw [abs_of_pos] <;> linarith [hr.1, hr.2])
      · have := hJl (-r) (by linarith [hr.1]) ▸
          hm (w := -r) (by rw [abs_neg, abs_of_pos] <;> linarith [hr.1, hr.2])
        rwa [neg_neg] at this
    · obtain ⟨t, ht, rfl⟩ := hb.image_eq.symm.subset ⟨hi, hd⟩
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hgi t ht⟩
  · rcases ht.2.lt_or_eq with h | rfl
    · exact (hreg t ⟨ht.1, h⟩).1.continuousAt.continuousWithinAt
    · have h0 : ContinuousAt (fun t : ℝ => g (t - 2)) 2 :=
        ContinuousAt.comp (g := g) (by simpa using (hreg 0 ⟨le_rfl, by norm_num⟩).1.continuousAt)
          (continuous_sub_right (2 : ℝ)).continuousAt
      refine (h0.congr ?_).continuousWithinAt
      filter_upwards [((continuous_sub_right (2 : ℝ)).tendsto' (2 : ℝ) 0
        (by norm_num)).eventually hper] with t ht
      rw [← ht, sub_add_cancel]
  · rcases ht.1.eq_or_lt with rfl | h1
    · rw [hgi 1 ⟨zero_le_one, le_rfl⟩, hb1]
      exact hray _
    rcases ht.2.lt_or_eq with h2 | rfl
    · rw [hgo t ⟨h1, h2⟩]
      exact image_mono ball_subset_closedBall (hin (hκI t ⟨h1, h2⟩))
    · rw [hend, hg0, hb0]
      exact hray _

end BorderedFloer.GeneratorCount
