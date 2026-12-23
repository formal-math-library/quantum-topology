/-
The orders of local groups in linear charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Order

/-!
# Orders in linear charts

In a chart in which the moves are linear, the local group at a point consists of the moves which
keep the point.

## Main results

* `FurtherProofs.Orbifold.hasOrderAt_lift_iff`: all points over the same point are alike.
* `FurtherProofs.Orbifold.IsLinearChart.hasOrderAt_iff`: the order of the local group.
-/

open scoped Manifold Topology
open Set Metric Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {q : ℕ}

/-- All points over the same point have the same local group. -/
theorem hasOrderAt_lift_iff {u : Cover I X} :
    HasOrderAt I q (lift (proj u) : Cover I X) ↔ HasOrderAt I q u := by
  have hb : move (base u) (lift (proj u)) = u := move_base u
  have hs := lift_mem_source u
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.apply (e := move (base u)) hs (fun v hv w hw => by
      rw [proj_move _ hv, proj_move _ hw]) fun v hv => (move_mem_regular_iff _ hv).1
    rwa [hb] at h1
  · have ht := (move (base u)).map_source hs
    have h1 := (hb.symm ▸ h : HasOrderAt I q (move (base u) (lift (proj u)))).apply
      (e := (move (base u)).symm) ht (fun v hv w hw => by
        rw [← proj_move (base u) ((move (base u)).map_target hv),
          ← proj_move (base u) ((move (base u)).map_target hw), (move (base u)).right_inv hv,
          (move (base u)).right_inv hw]) fun v hv hr => by
            have h2 := (move_mem_regular_iff _ ((move (base u)).map_target hv)).2 hr
            rwa [(move (base u)).right_inv hv] at h2
    rwa [(move (base u)).left_inv hs] at h1

variable [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

namespace IsLinearChart

variable (h : IsLinearChart T k p r R θ s L)
include h

open scoped Classical in
omit [I.Boundaryless] in
/-- **Small charts about another point**, with the moves which keep it. -/
theorem eventually_translate {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) :
    ∀ᶠ ε in 𝓝[>] 0, IsLinearChart T k (fun z => p (a + z)) (fun x => r x - a) ε θ
      {m ∈ s | L m a = a} L := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ s, L m a ≠ a → 2 * ε < dist (L m a) a :=
    (eventually_all_finset s).2 fun m _ => eventually_imp_distrib_left.2 fun hma =>
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds).eventually_lt_const (dist_pos.2 hma)
  filter_upwards [h1, Ioo_mem_nhdsGT (sub_pos.2 (mem_ball_zero_iff.1 ha))] with ε h2 hε
  have hb {z} (hz : z ∈ ball 0 ε) : a + z ∈ ball 0 R := by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_add_le a z, hε.2]
  have hL {m} (hm : m ∈ s ∧ L m a = a) (z) : L m (a + z) = a + L m z := by rw [map_add, hm.2]
  have hc := (h.toIsFrameChart.translate ha).mono hε.1 hε.2.le
  refine ⟨hc, ⟨?_, fun hm => ?_, fun {m} hm => ?_, ?_, ?_⟩, fun {m} hm z hz => ?_⟩
  · rw [← image_image Subtype.val fun z => p (a + z)]
    exact (T.cover.piece k).isOpenEmbedding'.isOpenMap _ hc.isOpen_image
  · rintro _ ⟨z, hz, rfl⟩
    exact h.isUniformized.subset_source (Finset.mem_filter.1 hm).1 ⟨_, hb hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨L m z, by simpa using hz, ?_⟩
    show (p (a + L m z) : Cover I X) = _
    rw [← hL (Finset.mem_filter.1 hm), h.apply_isometry (Finset.mem_filter.1 hm).1 (hb hz)]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨⟨y, hy, rfl⟩, hyz⟩
    obtain ⟨m, hm, hmy : move m (p (a + z)) = p (a + y)⟩ :=
      h.isUniformized.surjOn ⟨_, hb hz, rfl⟩ ⟨⟨_, hb hy, rfl⟩, hyz⟩
    refine ⟨m, Finset.mem_filter.2 ⟨hm, by_contra fun hma => ?_⟩, hmy⟩
    have h3 : L m (a + z) = a + y := by
      rw [← h.apply_isometry hm (hb hz)] at hmy
      rw [← h.left_inv (L m (a + z)) (by
        simpa only [mem_ball_zero_iff, (L m).norm_map] using hb hz), Subtype.ext hmy,
          h.left_inv _ (hb hy)]
    have h4 := dist_triangle (L m a) (L m (a + z)) a
    rw [(L m).dist_map, h3, dist_self_add_right, dist_self_add_left] at h4
    linarith [h2 m hm hma, mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 hy]
  · rintro _ ⟨z, hz, rfl⟩ hr m hm m' hm'
    exact h.isUniformized.injOn ⟨_, hb hz, rfl⟩ hr (Finset.mem_filter.1 hm).1
      (Finset.mem_filter.1 hm').1
  · rw [← hL (Finset.mem_filter.1 hm), h.apply_isometry (Finset.mem_filter.1 hm).1 (hb hz)]

/-- The order of the local group at the centre of a linear chart. -/
private theorem hasOrderAt_zero_iff : HasOrderAt I q (p 0 : Cover I X) ↔ s.card ∣ q := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  -- small balls
  have h1 (O) (hO : O ∈ 𝓝 (p 0 : Cover I X)) :
      ∃ W, (p 0 : Cover I X) ∈ W ∧ W ⊆ O ∧ IsUniformized W s := by
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 ((h.contMDiffAt_val h0).continuousAt hO)
    obtain ⟨δ, hδ, hδε⟩ := ((h.eventually_translate h0).and (Ioo_mem_nhdsGT hε)).exists
    refine ⟨(fun z => (p (0 + z) : Cover I X)) '' ball 0 δ, ⟨0, mem_ball_self hδε.1, by simp⟩, ?_,
      by simpa using hδ.isUniformized⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hεO (by simpa using ball_subset_ball hδε.2.le hz)
  refine ⟨fun hq => ?_, fun hq O hO => ?_⟩
  · obtain ⟨W, hW, hWR, h2⟩ := hq _ (h.isUniformized.isOpen.mem_nhds ⟨0, h0, rfl⟩)
    obtain ⟨W', hW', hWW, h3⟩ := h1 W hW
    obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (h3.isOpen.mem_nhds hW')
    have h4 := h2 u (hWW hu) hur
    rwa [ncard, le_antisymm ((encard_le_encard (inter_subset_inter_left _ hWR)).trans_eq
      (h.isUniformized.encard_eq (hWR (hWW hu)) hur)) ((h3.encard_eq hu hur).symm.trans_le
        (encard_le_encard (inter_subset_inter_left _ hWW))), ENat.toNat_natCast] at h4
  · obtain ⟨W, h0W, hWO, hW⟩ := h1 O hO
    exact ⟨W, hW.isOpen.mem_nhds h0W, hWO, fun u hu hur => by
      rwa [ncard, hW.encard_eq hu hur, ENat.toNat_natCast]⟩

open scoped Classical in
/-- **The order of the local group** at a point of a linear chart is the number of moves which keep
the point. -/
theorem hasOrderAt_iff {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) :
    HasOrderAt I q (p a : Cover I X) ↔ {m ∈ s | L m a = a}.card ∣ q := by
  obtain ⟨ε, hε⟩ := (h.eventually_translate ha).exists
  simpa using hε.hasOrderAt_zero_iff

end IsLinearChart

end FurtherProofs.Orbifold
