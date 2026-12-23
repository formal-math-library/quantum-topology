/-
The times of the motion along a disc that leaves the region of rest.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular

/-!
# Discs that leave the region of rest begin to do so on the edge

Over a pair of planes the time of the motion depends along every disc on the time of the strip
alone.  So a disc that leaves the region of rest has, on either edge, points at which the motion has
just begun.

## Main results

* `SymplecticKhovanov.exists_bend_eq`: the time of the motion along a disc.
* `SymplecticKhovanov.exists_bend_mem_Ioo`: points of the edge at small times of the motion.
-/

open Filter FloerAnalysis HeegaardFloer Metric SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Off the region of rest the motion has begun. -/
theorem bend_pos_of_notMem_restRegion {ζ : PlanePair} (h : ζ ∉ restRegion) : 0 < bend ζ := by
  simp only [restRegion, mem_ofPred_eq, not_or, not_le] at h
  exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith [h.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [h.2.1]))

/-- **The time of the motion along a disc** over the planes depends on the time of the strip
alone. -/
theorem exists_bend_eq {b b' : Bool × Bool} {v : C(closedBall (0 : ℂ) 1, PlanePair)}
    (h : IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) (corners b) (corners b') v) :
    ∃ g : ℝ → ℝ, ∀ q ∈ HeegaardFloer.strip, bend (stripForm v q) = g q.2 := by
  obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := exists_prodMk_planes h
  obtain ⟨g₀, hg₀⟩ := exists_position_eq_time h₀
  obtain ⟨g₁, hg₁⟩ := exists_position_eq_time h₁
  refine ⟨fun t => Real.smoothTransition (2 * g₀ t + 1 / 2) *
    Real.smoothTransition (1 / 2 - 2 * g₁ t), fun q hq => ?_⟩
  have key : stripForm (v₀.prodMk v₁) q = (stripForm v₀ q, stripForm v₁ q) := by
    unfold stripForm diskExtension
    split <;> rfl
  rw [key, bend, hg₀ q hq, hg₁ q hq]

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  {L V : Set M} {x y : M × PlanePair} {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

/-- **A disc that leaves the region of rest** has points on the edge over the first subset at which
the motion has just begun. -/
theorem exists_bend_mem_Ioo (hA : IsSheared J O A)
    (hu : IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u)
    (hne : ∃ z, (u z).2 ∉ restRegion) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, bend (stripForm u (1, t)).2 ∈ Ioo 0 δ := by
  have hxy := snd_ne_of_notMem_restRegion hA hu hne
  obtain ⟨b, hb, -⟩ := restingSet_inter_movingSet.subset hu.left_mem
  obtain ⟨b', hb', -⟩ := restingSet_inter_movingSet.subset hu.right_mem
  have hw := hu.isWhitneyDisk
  have hv := hu
  rw [movingSet_id] at hv
  have hv := isDiscBetween_basePart hA hv
  rw [hb, hb'] at hv hxy
  obtain ⟨g, hg⟩ := exists_bend_eq hv
  have hg (q) (hq : q ∈ HeegaardFloer.strip) : bend (stripForm u q).2 = g q.2 :=
    (congrArg bend (diskExtension_basePart _)).symm.trans (hg q hq)
  have h1 (t : ℝ) : ((1 : ℝ), t) ∈ HeegaardFloer.strip := ⟨right_mem_Icc.2 zero_le_one, mem_univ t⟩
  have hc : Continuous fun p : M × PlanePair => bend p.2 :=
    contMDiff_bend.continuous.comp continuous_snd
  have hcont : Continuous g := by
    refine (hc.comp_continuousOn (StripDisc.continuousOn_stripForm u)).comp_continuous
      (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) h1 |>.congr fun t => hg _ (h1 t)
  -- the motion has begun at some time
  obtain ⟨t₀, ht₀⟩ : ∃ t, 0 < g t := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨⟨τ, s⟩, rfl⟩ := GLUB.surjective_squarePoint z
    rw [GLUB.apply_squarePoint hw, GLUB.squareExtend] at hz
    split_ifs at hz
    · exact (hz (hb ▸ corners_mem_restRegion b)).elim
    · exact (hz (hb' ▸ corners_mem_restRegion b')).elim
    · exact ⟨_, (bend_pos_of_notMem_restRegion hz).trans_eq (hg _ ⟨s.2, mem_univ _⟩)⟩
  set c := min (g t₀) δ / 2
  have hc0 : 0 < c := half_pos (lt_min ht₀ hδ)
  -- at one end it has not begun
  obtain ⟨t₁, ht₁⟩ : ∃ t, g t < c := by
    obtain ⟨hy, hx⟩ := GLUA.stripForm_limits hw
    have h2 : bend x.2 = 0 ∨ bend y.2 = 0 := by
      rw [hb, hb', bend_corners, bend_corners]
      by_contra h
      simp only [not_or, ite_eq_right_iff, not_forall] at h
      exact hxy (congrArg corners (h.1.1.trans h.2.1.symm))
    rcases h2 with h2 | h2
    · obtain ⟨R, hR⟩ := hx _ (hc.continuousAt.eventually (gt_mem_nhds (h2.trans_lt hc0)))
      exact ⟨-R, (hg _ (h1 _)).symm.trans_lt (hR (1, -R) (h1 _) le_rfl)⟩
    · obtain ⟨R, hR⟩ := hy _ (hc.continuousAt.eventually (gt_mem_nhds (h2.trans_lt hc0)))
      exact ⟨R, (hg _ (h1 _)).symm.trans_lt (hR (1, R) (h1 _) le_rfl)⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t₁, ht₁.le⟩
    ⟨t₀, (half_lt_self (lt_min ht₀ hδ)).le.trans (min_le_left _ _)⟩
  refine ⟨t, ?_⟩
  rw [hg _ (h1 t), ht]
  exact ⟨hc0, (half_lt_self (lt_min ht₀ hδ)).trans_le (min_le_right _ _)⟩

end SymplecticKhovanov
