import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Published2.GraphThickening

/-!
# The interior of a thickened graph

The handles of a thickened graph without their free boundary form an open set. Near the interior
points of the discs along which the 1-handles are attached this follows from invariance of domain.

## Main result

* `Published2.GraphThickening.isOpen_region`: the handles without their free boundary are open.
-/

open Metric Module Set Topology

namespace Published2.GraphThickening

variable {n : ℕ} {V E X : Type*} [TopologicalSpace X] (T : GraphThickening n V E X)

/-- The interior points of an attaching disc lie in the interior of the union of the two handles. -/
theorem mem_nhds_tube_end (e : E) (b : Bool) (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hx : ‖x.1‖ < 1) : T.ball (T.ends e b) '' {y | ‖y.1‖ < 1} ∪ T.tube e '' {p | ‖p.1.1‖ < 1} ∈
      𝓝 (T.tube e (x, if b then 1 else 0)) := by
  obtain ⟨F, hF, hFb⟩ := T.exists_extend_ball (T.ends e b)
  obtain ⟨G, hG, hGt⟩ := T.exists_extend_tube e
  -- near the disc, the tube on one side and the radii of the ball on the other side
  let c (s : ℝ) : unitInterval :=
    if b then unitInterval.symm (projIcc 0 1 zero_le_one s) else projIcc 0 1 zero_le_one s
  let k (z : EuclideanSpace ℝ (Fin n) × ℝ) : X := G (z.1, c z.2)
  let h (z : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    (1 + min z.2 0) • F.symm (k z)
  let W₀ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.ball 0 1 ×ˢ Ioo (-1) 1
  have hc : Continuous c := by
    cases b
    exacts [continuous_projIcc (h := zero_le_one),
      unitInterval.continuous_symm.comp (continuous_projIcc (h := zero_le_one))]
  have hc0 {s : ℝ} (hs : s ≤ 0) : c s = if b then 1 else 0 := by
    have h0 : projIcc (0 : ℝ) 1 zero_le_one s = 0 := projIcc_of_le_left _ hs
    cases b
    exacts [h0, (congrArg unitInterval.symm h0).trans unitInterval.symm_zero]
  have hc1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (c s : ℝ) = if b then 1 - s else s := by
    have h0 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs⟩ := projIcc_of_mem _ hs
    cases b
    exacts [congrArg Subtype.val h0, congrArg (fun t => (unitInterval.symm t : ℝ)) h0]
  have hk {z} (hz : z ∈ W₀) :
      k z = T.tube e (⟨z.1, ball_subset_closedBall hz.1⟩, c z.2) := (hGt (⟨z.1, _⟩, c z.2)).symm
  have hkc : ContinuousOn k W₀ :=
    G.continuousOn.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (hc.comp continuous_snd))).continuousOn
      fun z hz => hG ⟨ball_subset_closedBall hz.1, (c z.2).2⟩
  have hend {z} (hz : z ∈ W₀) (hs : z.2 ≤ 0) : ‖F.symm (k z)‖ = 1 ∧ k z ∈ F.target := by
    obtain ⟨y, hy, hyt⟩ := T.tube_end_mem e b ⟨z.1, ball_subset_closedBall hz.1⟩
    rw [hk hz, hc0 hs, ← hyt, hFb, F.left_inv (hF y.2)]
    exact ⟨hy, F.map_source (hF y.2)⟩
  have hneg {z} (hz : z ∈ W₀) (hs : z.2 ≤ 0) : h z = (1 + z.2) • F.symm (k z) ∧
      ‖h z‖ = 1 + z.2 := by
    have h1 : h z = (1 + z.2) • F.symm (k z) := by simp only [h, min_eq_left hs]
    refine ⟨h1, ?_⟩
    rw [h1, norm_smul, (hend hz hs).1, mul_one, Real.norm_of_nonneg (by linarith [hz.2.1])]
  have hpos {z} (hs : 0 ≤ z.2) : h z = F.symm (k z) := by
    simp only [h, min_eq_right hs, add_zero, one_smul]
  have hW : IsOpen (W₀ ∩ k ⁻¹' F.target) :=
    hkc.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo) F.open_target
  have hhc : ContinuousOn h (W₀ ∩ k ⁻¹' F.target) :=
    (continuous_const.add (continuous_snd.min continuous_const)).continuousOn.smul
      (F.continuousOn_symm.comp (hkc.mono inter_subset_left) fun _ hz => hz.2)
  have hkinj {z z'} (hz : z ∈ W₀) (hz' : z' ∈ W₀) (hzz : k z = k z') :
      z.1 = z'.1 ∧ c z.2 = c z'.2 := by
    rw [hk hz, hk hz'] at hzz
    have h1 := T.isEmbedding_tube.injective (a₁ := ⟨e, _⟩) (a₂ := ⟨e, _⟩) hzz
    simpa using h1
  have hinj : InjOn h (W₀ ∩ k ⁻¹' F.target) := by
    suffices H : ∀ z ∈ W₀ ∩ k ⁻¹' F.target, ∀ z' ∈ W₀ ∩ k ⁻¹' F.target, z.2 ≤ z'.2 →
        h z = h z' → z = z' by
      intro z hz z' hz' hzz
      rcases le_total z.2 z'.2 with hs | hs
      exacts [H z hz z' hz' hs hzz, (H z' hz' z hz hs hzz.symm).symm]
    rintro z ⟨hz, hzF⟩ z' ⟨hz', hzF'⟩ hs hzz
    rcases le_or_gt z'.2 0 with h0 | h0
    · have h1 := (hneg hz (hs.trans h0)).2
      rw [hzz, (hneg hz' h0).2] at h1
      have h2 : z.2 = z'.2 := by linarith
      rw [(hneg hz (hs.trans h0)).1, (hneg hz' h0).1, h2] at hzz
      exact Prod.ext (hkinj hz hz' (F.symm.injOn hzF hzF'
        (smul_right_injective _ (by linarith [hz'.2.1] : (1 + z'.2) ≠ 0) hzz))).1 h2
    have h1' : z'.2 ∈ Icc (0 : ℝ) 1 := ⟨h0.le, hz'.2.2.le⟩
    rw [hpos h0.le] at hzz
    rcases le_or_gt z.2 0 with h2 | h2
    · have h3 : ‖h z‖ ≤ 1 := (hneg hz h2).2.trans_le (by linarith)
      have h4 : k z' = T.ball (T.ends e b) ⟨h z, mem_closedBall_zero_iff.2 h3⟩ :=
        (F.right_inv hzF').symm.trans ((congrArg F hzz.symm).trans (hFb ⟨h z, _⟩).symm)
      rw [hk hz'] at h4
      have h5 : c z'.2 = 0 ∨ c z'.2 = 1 := T.eq_zero_or_eq_one_of_tube_eq_ball _ _ _ _ h4
      have h6 := hc1 h1'
      rcases h5 with h5 | h5 <;> rw [h5] at h6 <;> cases b <;> simp at h6 <;>
        linarith [hz'.2.2]
    · rw [hpos h2.le] at hzz
      obtain ⟨h3, h4⟩ := hkinj hz hz' (F.symm.injOn hzF hzF' hzz)
      have h5 := (hc1 ⟨h2.le, hz.2.2.le⟩).symm.trans ((congrArg Subtype.val h4).trans (hc1 h1'))
      exact Prod.ext h3 (by cases b <;> simpa using h5)
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hW hhc hinj
  have hsub : h '' (W₀ ∩ k ⁻¹' F.target) ⊆ F.source := by
    rintro _ ⟨z, ⟨hz, hzF⟩, rfl⟩
    rcases le_total z.2 0 with hs | hs
    · exact hF (mem_closedBall_zero_iff.2 ((hneg hz hs).2.trans_le (by linarith)))
    · exact hpos hs ▸ F.map_target hzF
  have hx0 : (x.1, (0 : ℝ)) ∈ W₀ := ⟨mem_ball_zero_iff.2 hx, by norm_num, by norm_num⟩
  refine Filter.mem_of_superset ((F.isOpen_image_of_subset_source hopen hsub).mem_nhds
    ⟨_, ⟨_, ⟨hx0, (hend hx0 le_rfl).2⟩, rfl⟩, ?_⟩) ?_
  · rw [hpos le_rfl, F.right_inv (hend hx0 le_rfl).2, hk hx0, hc0 le_rfl]
  · rintro _ ⟨_, ⟨z, ⟨hz, hzF⟩, rfl⟩, rfl⟩
    rcases le_or_gt 0 z.2 with hs | hs
    · rw [hpos hs, F.right_inv hzF, hk hz]
      have h1 : ‖z.1‖ < 1 := mem_ball_zero_iff.1 hz.1
      exact Or.inr (mem_image_of_mem _ h1)
    · have h1 : ‖h z‖ < 1 := (hneg hz hs.le).2.trans_lt (by linarith)
      generalize h z = y at h1 ⊢
      exact Or.inl ⟨⟨y, mem_closedBall_zero_iff.2 h1.le⟩, h1, hFb ⟨y, _⟩⟩

/-- **The handles without their free boundary form an open set.** -/
theorem isOpen_region :
    IsOpen ((⋃ v, T.ball v '' {y | ‖y.1‖ < 1}) ∪ ⋃ e, T.tube e '' {p | ‖p.1.1‖ < 1}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ (hx | hx)
  · obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨F, hF, hFb⟩ := T.exists_extend_ball v
    have h := F.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hF)
    refine Filter.mem_of_superset (h.mem_nhds ⟨y, mem_ball_zero_iff.2 hy, (hFb y).symm⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨v, ⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, hFb _⟩)
  · obtain ⟨e, ⟨x, t⟩, hp, rfl⟩ := mem_iUnion.1 hx
    by_cases ht : t = 0 ∨ t = 1
    · obtain ⟨b, rfl⟩ : ∃ b : Bool, t = if b then 1 else 0 := by
        rcases ht with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      exact Filter.mem_of_superset (T.mem_nhds_tube_end e b x hp) (union_subset_union
        (subset_iUnion (fun v => T.ball v '' {y | ‖y.1‖ < 1}) _)
        (subset_iUnion (fun e => T.tube e '' {p | ‖p.1.1‖ < 1}) e))
    · obtain ⟨G, hG, hGt⟩ := T.exists_extend_tube e
      have hs : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆
          closedBall 0 1 ×ˢ Icc 0 1 := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
      have h := G.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hs.trans hG)
      rw [not_or] at ht
      refine Filter.mem_of_superset (h.mem_nhds ⟨(x, t), ⟨mem_ball_zero_iff.2 hp,
        unitInterval.pos_iff_ne_zero.2 ht.1, unitInterval.lt_one_iff_ne_one.2 ht.2⟩,
        (hGt (x, t)).symm⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨e, (⟨z.1, (hs hz).1⟩, ⟨z.2, (hs hz).2⟩), mem_ball_zero_iff.1 hz.1,
        hGt (⟨z.1, _⟩, ⟨z.2, _⟩)⟩)

end Published2.GraphThickening
