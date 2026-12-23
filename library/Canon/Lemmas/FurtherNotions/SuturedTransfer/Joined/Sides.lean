/-
Trajectories that avoid a compact part of the interior.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.SideLift

/-!
# Trajectories that avoid a compact part of the interior

A trajectory of a height flow that crosses the middle level near the boundary avoids any given
compact part of the interior, and so do, before a certain time, all those that cross it in a compact
set off the circles of the lower side.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isCompact_forall_flow_notMem`: trajectories near the boundary.
* `FurtherNotions.SuturedTransfer.exists_time_forall_flow_notMem`: trajectories off the circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {S : Type*} [TopologicalSpace S]
  {d : ℕ} {ι : S → M} {C C' : Fin d → Circle → S} {a a' : Fin d → M}

omit [CompactSpace M] [T2Space M] in
/-- A compact part of the interior lies strictly between the extreme levels. -/
theorem exists_forall_abs_lt (h : IsHeightFlow v g Θ) {L : Set M} (hL : IsCompact L)
    (hLi : L ⊆ (𝓡∂ 3).interior M) : ∃ c < 1, 0 < c ∧ ∀ q ∈ L, |g q| < c := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun q hq => hq.elim⟩
  obtain ⟨m, hm, hmax⟩ := hL.exists_isMaxOn hne h.contMDiff_height.continuous.abs.continuousOn
  have := h.abs_lt_one m (hLi hm)
  have h0 := abs_nonneg (g m)
  exact ⟨(1 + |g m|) / 2, by linarith, by linarith, fun q hq => by
    have : |g q| ≤ |g m| := hmax hq
    linarith⟩

/-- **Trajectories off the circles** avoid a compact part of the interior before a certain time. -/
theorem exists_time_forall_flow_notMem (H : Slides.IsSideFlow ι C a v g Θ) {E : Set S}
    (hE : IsCompact E) (hEC : ∀ z ∈ E, z ∉ Manifold3.circleSet C) {L : Set M} (hL : IsCompact L)
    (hLi : L ⊆ (𝓡∂ 3).interior M) : ∃ T, ∀ z ∈ E, ∀ t ≤ T, Θ t (ι z) ∉ L := by
  have h := H.flow
  obtain ⟨c, hc1, -, hc⟩ := exists_forall_abs_lt h hL hLi
  refine hE.induction_on (p := fun E => ∃ T, ∀ z ∈ E, ∀ t ≤ T, Θ t (ι z) ∉ L) ⟨0, by simp⟩
    (fun s t hst ⟨T, hT⟩ => ⟨T, fun z hz => hT z (hst hz)⟩)
    (fun s t ⟨T, hT⟩ ⟨T', hT'⟩ => ⟨min T T', fun z hz t ht => hz.elim
      (fun hz => hT z hz t (ht.trans (min_le_left _ _)))
      fun hz => hT' z hz t (ht.trans (min_le_right _ _))⟩) fun z hz => ?_
  obtain ⟨T, hT⟩ := exists_time_lt_of_notMem H (hEC z hz) (c := -c) (by linarith)
  have hopen : IsOpen {z | g (Θ T (ι z)) < -c} :=
    isOpen_lt (h.contMDiff_height.continuous.comp ((h.continuous_time T).comp
      H.isEmbedding.continuous)) continuous_const
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hT), T, fun z hz t ht hm => ?_⟩
  have h1 := (abs_lt.1 (hc _ hm)).1
  have h2 : g (Θ t (ι z)) ≤ g (Θ T (ι z)) := h.monotone_height _ ht
  have h3 : g (Θ T (ι z)) < -c := hz
  linarith

/-- **Trajectories near the boundary** avoid a compact part of the interior. -/
theorem exists_isCompact_forall_flow_notMem (H : Slides.IsSideFlow ι C a v g Θ)
    (H' : Slides.IsSideFlow ι C' a' (fun q => -v q) (fun q => -g q) fun t q => Θ (-t) q) {L : Set M}
    (hL : IsCompact L) (hLi : L ⊆ (𝓡∂ 3).interior M) :
    ∃ K : Set S, IsCompact K ∧ ∀ z ∉ K, ∀ t, Θ t (ι z) ∉ L := by
  have h := H.flow
  have hg := h.contMDiff_height.continuous
  obtain ⟨c, hc1, hc0, hc⟩ := exists_forall_abs_lt h hL hLi
  set U : Set M := interior {q | ∀ t, Θ t q ∉ L}
  have hU : ∀ q ∈ (𝓡∂ 3).boundary M, g q = 0 → q ∈ U := fun q hq hq0 => by
    obtain ⟨t, ht⟩ := exists_time_lt_of_boundary H hq hq0.le (c := -c) (by linarith)
    obtain ⟨t', ht'⟩ := exists_time_lt_of_boundary H' hq (by simp [hq0]) (c := -c) (by linarith)
    obtain ⟨I, V, -, hV, hI, hqV, hIV⟩ := generalized_tube_lemma (isCompact_Icc (a := t) (b := -t'))
      (isCompact_singleton (x := q)) (hL.isClosed.isOpen_compl.preimage h.continuous_flow)
      fun ⟨s, y⟩ ⟨_, hy⟩ hm => by
        obtain rfl : y = q := hy
        have := h.mem_boundary_flow hq s
        rw [← ModelWithCorners.compl_interior] at this
        exact this (hLi hm)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hV.mem_nhds (hqV rfl), ((hg.comp (h.continuous_time t)).tendsto q).eventually
      (eventually_lt_nhds ht), ((hg.comp (h.continuous_time (-t'))).tendsto q).eventually
      (eventually_gt_nhds (show c < g (Θ (-t') q) by linarith))] with y hy h1 h2 s hm
    have h3 := abs_lt.1 (hc _ hm)
    simp only [comp_apply] at h1 h2
    rcases le_total s t with hs | hs
    · linarith [h.monotone_height y hs]
    rcases le_total (-t') s with hs' | hs'
    · linarith [h.monotone_height y hs']
    · exact hIV (mk_mem_prod (hI ⟨hs, hs'⟩) hy) hm
  refine ⟨ι ⁻¹' ({q | g q = 0} ∩ Uᶜ), ?_, fun z hz => ?_⟩
  · rw [H.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset]
    · exact ((isClosed_eq hg continuous_const).inter isOpen_interior.isClosed_compl).isCompact
    · rintro q ⟨hq, hqU⟩
      refine H.range_eq.superset ⟨?_, hq⟩
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hqU (hU q hb hq)
  · have h2 := (H.range_eq.subset (mem_range_self z)).2
    exact interior_subset (by_contra fun hn => hz ⟨h2, hn⟩)

end FurtherNotions.SuturedTransfer
