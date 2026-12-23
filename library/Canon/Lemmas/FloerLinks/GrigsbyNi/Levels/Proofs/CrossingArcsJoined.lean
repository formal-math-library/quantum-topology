/-
Every crossing on the edge of a straight pair is joined to the wall and to a tube.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsOrbit
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.ReducedEdge

/-!
# Crossings on the edge are joined from tubes to the wall

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.isJoined`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ}

/-- Crossings are only met on a wall over at least one strand. -/
theorem IsStraightPair.pos_of_wall (h : X.IsStraightPair φ ψ k ε) {p : ℂ × ℝ}
    (hp : p ∈ X.liftedSide) (hr : ‖p.1‖ = X.radius) (hP : φ (X.proj p) = 1)
    (hQ : ψ (X.proj p) = 1) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  obtain ⟨δ₁, hδ₁, α, hα⟩ := h.left.exists_wall
  obtain ⟨δ₂, hδ₂, β, hβ⟩ := h.right.exists_wall
  simp only [Nat.cast_zero, mul_zero, zpow_zero, mul_one] at hα hβ
  obtain ⟨z, t⟩ := p
  have hz : |‖z‖ - X.radius| = 0 := by rw [hr, sub_self, abs_zero]
  obtain ⟨j, hj⟩ := exp_two_pi_eq_iff.1 (Subtype.ext ((hα z t (by rw [hz]; exact hδ₁)).symm.trans
    (hP.trans (hQ.symm.trans (hβ z t (by rw [hz]; exact hδ₂))))))
  have hev : X.pulledTurn φ =ᶠ[𝓝 (z, t)] X.pulledTurn ψ := by
    filter_upwards [(isOpen_lt (continuous_fst.norm.sub continuous_const).abs
      continuous_const).mem_nhds (show |‖z‖ - X.radius| < min δ₁ δ₂ by
        rw [hz]; exact lt_min hδ₁ hδ₂)] with ⟨u, x⟩ hu
    have hu' : |‖u‖ - X.radius| < min δ₁ δ₂ := hu
    rw [pulledTurn, pulledTurn, hα u x (hu'.trans_le (min_le_left _ _)),
      hβ u x (hu'.trans_le (min_le_right _ _)),
      (exp_two_pi_eq_iff (s := k * x + α) (t := k * x + β)).2 ⟨j, by linarith⟩]
  obtain ⟨v, hv1, hv2⟩ := h.exists_turn_vector hp hP hQ 1 0
  rw [hev.fderiv_eq, hv2] at hv1
  exact zero_ne_one hv1

/-- The part of the edge of a crossing contains it. -/
theorem mem_sheet_inter (X : LiftedExterior N n) {p : ℂ × ℝ} (hp : p ∈ X.liftedSide)
    (hP : φ (X.proj p) = 1) (hQ : ψ (X.proj p) = 1) :
    X.proj p ∈ sheet X.side φ ∩ sheet X.side ψ :=
  ⟨⟨(X.side_iff p hp.1 (X.liftedSide_subset_domain hp).2).2 hp.2, hP⟩,
    (X.side_iff p hp.1 (X.liftedSide_subset_domain hp).2).2 hp.2, hQ⟩

/-- Every crossing of a pair of sign one on the edge is joined to the wall and to a tube. -/
theorem IsStraightPair.isJoined_of_one (h : X.IsStraightPair φ ψ k 1) : X.IsJoined φ ψ := by
  rintro x ⟨⟨hx, hP⟩, -, hQ⟩ hx0
  obtain ⟨p, hp, hp0, rfl⟩ := X.exists_lift x hx
  have hps : p ∈ X.liftedSide := ⟨hp, (X.side_iff p hp hp0).1 hx⟩
  obtain ⟨G, hG⟩ := h.exists_isLevelMap
    (w := 1 / 40) (show IsWindow (1 / 40) from ⟨by norm_num, le_rfl⟩)
  have hw : IsWindow (1 / 40 : ℝ) := ⟨by norm_num, le_rfl⟩
  have hpK : p ∈ X.crossingPart φ ψ G (G p) := ⟨hps, hP, hQ, rfl⟩
  obtain ⟨Θ, hΘ⟩ := h.exists_crossingFlow (hG.isCompact_crossingPart h.pos
    h.isCrossing.left.contMDiff h.isCrossing.right.contMDiff (G p))
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hpath : ∀ {a b : ℝ}, (0 : ℝ) ∈ Icc a b →
      (∀ t ∈ Icc a b, Θ t p ∈ X.crossingPart φ ψ G (G p)) → ∀ t ∈ Icc a b,
        X.proj (Θ t p) ∈ connectedComponentIn (sheet X.side φ ∩ sheet X.side ψ) (X.proj p) := by
    intro a b h0 hall t ht
    have hc : ContinuousOn (fun t => X.proj (Θ t p)) (Icc a b) :=
      X.contMDiffOn_proj.continuousOn.comp
      (hΘ.contDiff_orbit p).continuous.continuousOn fun s hs =>
        X.liftedSide_subset_domain (hall s hs).1
    refine (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
      ⟨0, h0, congrArg X.proj (hΘ.zero p)⟩ ?_ (mem_image_of_mem _ ht)
    rintro _ ⟨s, hs, rfl⟩
    exact X.mem_sheet_inter (hall s hs).1 (hall s hs).2.1 (hall s hs).2.2.1
  have hself := mem_connectedComponentIn (X.mem_sheet_inter (φ := φ) (ψ := ψ) hps hP hQ)
  rcases (X.edge_iff p hp hp0).1 hx0 with hr | ⟨i, q, hq, rfl⟩
  · obtain ⟨T, hT, hρ, hK⟩ := hΘ.exists_orbit_tube h hG hw (h.pos_of_wall hps hr hP hQ) hpK hr
    refine ⟨⟨_, hself, X.proj_mem_wallEdge hr⟩, _,
      hpath (a := -T) (b := 0) ⟨by linarith, le_rfl⟩ (fun t ht => ?_) (-T) ⟨le_rfl, by linarith⟩,
      ?_⟩
    · simpa using hK (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · obtain ⟨i, q, hq, he⟩ := X.exists_of_tubeRadius_lt (hρ ▸ one_lt_two)
      rw [← he]
      exact X.proj_tube_mem_tubeEdge i (hq.trans hρ)
  · obtain ⟨T, hT, hr, hK, -⟩ := hΘ.exists_orbit_wall h hG hw i.pos hpK
      (by rw [X.tubeRadius_tube i (by rw [hq]; norm_num), hq])
    exact ⟨⟨_, hpath ⟨le_rfl, hT.le⟩ hK T ⟨hT.le, le_rfl⟩, X.proj_mem_wallEdge hr⟩,
      _, hself, X.proj_tube_mem_tubeEdge i hq⟩

/-- **Every crossing on the edge is joined to the wall and to a tube.** -/
theorem IsStraightPair.isJoined (h : X.IsStraightPair φ ψ k ε) : X.IsJoined φ ψ := by
  rcases h.sign with rfl | rfl
  · exact h.isJoined_of_one
  · intro x hx hx0
    have h1 := h.symm
    rw [show -(-1 : ℤ) = 1 by norm_num] at h1
    rw [inter_comm (sheet X.side φ) (sheet X.side ψ)] at hx ⊢
    exact h1.isJoined_of_one x hx hx0

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
