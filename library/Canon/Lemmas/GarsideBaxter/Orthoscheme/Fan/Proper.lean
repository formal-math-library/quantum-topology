import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Local
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Compact
import Canon.Lemmas.GarsideBaxter.CATZero.GeodesicExists
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Fans are proper geodesic spaces

Close to each of its points the metric of a fan is that of the flags, and the flags of a fan form
a closed set. So the fan is a closed subspace of the space of flags with an equivalent metric,
and its closed balls are compact. A broken line can be cut at any length, so there are points
arbitrarily close to being midpoints, and with them geodesics.

* `GarsideBaxter.Orthoscheme.Fan.isClosedEmbedding_flag`: the fan as a closed subspace.
* `GarsideBaxter.Orthoscheme.Fan.instProperSpace`: compactness of closed balls.
* `GarsideBaxter.Orthoscheme.Fan.exists_near_midpoint`: approximate midpoints.
* `GarsideBaxter.Orthoscheme.Fan.exists_isGeodesic`: geodesics.
-/

open Module Filter Topology

namespace GarsideBaxter.Orthoscheme.Fan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {P : Set (Submodule K V)} {p q : Fan P} {L : ℝ}

/-- The fan is a closed subspace of the weighted flags. -/
theorem isClosedEmbedding_flag : IsClosedEmbedding (flag : Fan P → WeightedFlag K V) := by
  refine ⟨⟨?_, fun p q h => Fan.ext h⟩, isClosed_iff_clusterPt.2 fun v hv => ?_⟩
  · refine isInducing_iff_nhds.2 fun m => le_antisymm
      (lipschitzWith_flag.continuous.tendsto m).le_comap ?_
    obtain ⟨ε, hε, h⟩ := exists_near m
    refine (Metric.nhds_basis_ball.ge_iff).2 fun δ hδ => mem_comap.2
      ⟨Metric.ball m.flag (min ε δ), Metric.ball_mem_nhds _ (lt_min hε hδ), fun p hp => ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_comm] at hp
    rw [Metric.mem_ball, dist_comm, (h p (hp.trans_le (min_le_left _ _))).2.1]
    exact hp.trans_le (min_le_right _ _)
  · obtain ⟨ε, hε, h⟩ := v.exists_gap
    obtain ⟨_, hw, p, rfl⟩ := (clusterPt_principal_iff.1 hv) _ (Metric.ball_mem_nhds v hε)
    rw [Metric.mem_ball, dist_comm] at hw
    refine ⟨⟨v, fun s => ?_⟩, rfl⟩
    obtain ⟨r, hr⟩ := (h _ hw).2 s
    exact hr ▸ p.level_mem r

/-- Closed balls of a fan are compact. -/
instance instProperSpace : ProperSpace (Fan P) where
  isCompact_closedBall c r :=
    (isClosedEmbedding_flag.isCompact_preimage (isCompact_closedBall c.flag r)).of_isClosed_subset
      Metric.isClosed_closedBall fun p hp => (dist_flag_le p c).trans hp

/-- A step of a broken line is cut at any proportion into two steps. -/
theorem exists_cut_step {p q : Fan P} (h : p.flag.Comonotone q.flag) {μ : ℝ}
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    ∃ x : Fan P, p.flag.Comonotone x.flag ∧ x.flag.Comonotone q.flag ∧
      dist p.flag x.flag = μ * dist p.flag q.flag ∧
      dist x.flag q.flag = (1 - μ) * dist p.flag q.flag := by
  obtain ⟨b, a, c, ha, hc⟩ := WeightedFlag.exists_common_adapted p.flag q.flag
  have hx := WeightedFlag.adapted_segment ha hc h0 h1
  have hord : ∀ i j, a i < a j → c i ≤ c j := fun i j => h.apply_le ha hc
  refine ⟨⟨p.flag.segment q.flag μ, h.level_segment_mem p.level_mem q.level_mem h0 h1⟩,
    ha.comonotone hx fun i j hij => add_le_add
      (mul_le_mul_of_nonneg_left hij.le (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (hord i j hij) h0),
    hx.comonotone hc fun i j hij => ?_, ?_, ?_⟩
  · by_contra! hji
    have hji' : a j ≤ a i := le_of_not_gt fun h' => (hord i j h').not_gt hji
    exact hij.not_ge (add_le_add (mul_le_mul_of_nonneg_left hji' (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left hji.le h0))
  · have := WeightedFlag.dist_segment_segment (v := p.flag) (w := q.flag) le_rfl zero_le_one h0 h1
    rwa [WeightedFlag.segment_zero, zero_sub, abs_neg, abs_of_nonneg h0] at this
  · have := WeightedFlag.dist_segment_segment (v := p.flag) (w := q.flag) h0 h1 zero_le_one le_rfl
    rwa [WeightedFlag.segment_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at this

/-- A broken line can be cut at any length. -/
theorem IsBrokenLine.exists_split (h : IsBrokenLine p q L) {s : ℝ} (hs : 0 ≤ s) (hsL : s ≤ L) :
    ∃ z, IsBrokenLine p z s ∧ IsBrokenLine z q (L - s) := by
  induction h generalizing s with
  | refl p =>
    obtain rfl : s = 0 := le_antisymm hsL hs
    exact ⟨p, .refl p, by simpa using IsBrokenLine.refl p⟩
  | @cons a b c L hc hbc ih =>
    set d := dist a.flag b.flag
    rcases le_or_gt d s with hds | hds
    · obtain ⟨z, h₁, h₂⟩ := ih (sub_nonneg.2 hds) (by linarith)
      refine ⟨z, add_sub_cancel d s ▸ .cons hc h₁, ?_⟩
      rwa [show d + L - s = L - (s - d) by ring]
    have hd : 0 < d := hs.trans_lt hds
    obtain ⟨z, hz₁, hz₂, hd₁, hd₂⟩ :=
      exists_cut_step hc (div_nonneg hs hd.le) ((div_le_one hd).2 hds.le)
    rw [div_mul_cancel₀ _ hd.ne'] at hd₁
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at hd₂
    refine ⟨z, hd₁ ▸ isBrokenLine_step hz₁, ?_⟩
    rw [show d + L - s = dist z.flag b.flag + L by rw [hd₂]; ring]
    exact .cons hz₂ hbc

/-- Two points have points arbitrarily close to being their midpoint. -/
theorem exists_near_midpoint (p q : Fan P) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist p z ≤ dist p q / 2 + ε ∧ dist z q ≤ dist p q / 2 + ε := by
  obtain ⟨L, hL, h⟩ := exists_isBrokenLine_lt p q (lt_add_of_pos_right (dist p q) hε)
  have hL0 : 0 ≤ L := dist_nonneg.trans (dist_le_of_isBrokenLine h)
  obtain ⟨z, h₁, h₂⟩ := h.exists_split (by linarith : (0 : ℝ) ≤ L / 2) (half_le_self hL0)
  exact ⟨z, (dist_le_of_isBrokenLine h₁).trans (by linarith),
    (dist_le_of_isBrokenLine h₂).trans (by linarith)⟩

/-- Any two points of a fan are joined by a geodesic. -/
theorem exists_isGeodesic (p q : Fan P) : ∃ γ, EMetric.IsGeodesic γ (dist p q) p q :=
  CATZero.exists_isGeodesic_of_near_midpoint (fun x y _ hε => exists_near_midpoint x y hε) p q

end GarsideBaxter.Orthoscheme.Fan
