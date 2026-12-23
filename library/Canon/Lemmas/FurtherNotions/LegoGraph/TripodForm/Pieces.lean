/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Isotopies in all pairs of pants of a marking

A marking of a compact surface has finitely many pairs of pants, so isotopies which move one pair of
pants each can be put together.

## Main results

* `FurtherNotions.LegoGraph.finite_isPants`: there are finitely many pairs of pants.
* `FurtherNotions.LegoGraph.exists_isotopy_of_forall_isPants`: isotopies in all of them at once.
-/

open Set Metric Surface BordismPresentation.Markings
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherNotions.LegoGraph

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- Near each of its points the interior of a manifold is connected: each neighbourhood of a point
contains a connected set of interior points which has all those near the point. -/
theorem exists_isPreconnected_interior (x : S) {O : Set S} (hO : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∃ s ⊆ O \ I.boundary S, IsPreconnected s ∧ W \ I.boundary S ⊆ s := by
  have hO' : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O ∈ 𝓝[range I] extChartAt I x x :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by simpa)))
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1 hO'
  have hint : ∀ y ∈ (extChartAt I x).source,
      y ∉ I.boundary S ↔ extChartAt I x y ∈ interior (range I) := by
    intro y hy
    rw [extChartAt_source] at hy
    rw [← mem_compl_iff, ModelWithCorners.compl_boundary]
    refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H x) hy).trans
      ⟨fun h => OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h, fun h => ?_⟩
    exact OpenPartialHomeomorph.mem_interior_extend_target _ ((chartAt H x).map_source hy) h
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r, ?_,
    (extChartAt I x).symm '' (ball (extChartAt I x x) r ∩ interior (range I)), ?_, ?_, ?_⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := hrO ⟨hv.1, interior_subset hv.2⟩
    refine ⟨hv'.2, (hint _ ((extChartAt I x).map_target hv'.1)).2 ?_⟩
    rw [(extChartAt I x).right_inv hv'.1]
    exact hv.2
  · refine (((convex_ball _ r).inter I.convex_range.interior).isPreconnected).image _ ?_
    exact (continuousOn_extChartAt_symm x).mono fun v hv => (hrO ⟨hv.1, interior_subset hv.2⟩).1
  · rintro y ⟨⟨hy, hyr⟩, hyb⟩
    exact ⟨_, ⟨hyr, (hint y hy).1 hyb⟩, (extChartAt I x).left_inv hy⟩

end Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Surface.Marking X}

/-- **A marking has finitely many pairs of pants.** -/
theorem finite_isPants (M : Surface.Marking X) : {P | IsPants M P}.Finite := by
  have := X.compactSpace
  have := X.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have := locallyConnectedSpace I S
  have hopen := isOpen_region M (Subset.refl M.curves)
  refine (finite_componentsIn (A := region I M.curves) fun x => ?_).subset
    fun P ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩
  by_cases hx : x ∈ region I M.curves
  · exact ⟨_, connectedComponentIn_mem_nhds (hopen.mem_nhds hx),
      {connectedComponentIn (region I M.curves) x}, finite_singleton _,
      by rintro s rfl; exact ⟨isPreconnected_connectedComponentIn,
        connectedComponentIn_subset _ _⟩, fun y hy => ⟨_, rfl, hy.2⟩⟩
  by_cases hxb : x ∈ I.boundary S
  · have hcl : IsClosed (⋃₀ M.curves) := by
      rw [sUnion_eq_biUnion]
      exact M.finite_curves.isClosed_biUnion fun c hc => isClosed_curve M hc
    obtain ⟨W, hW, s, hs, hsc, hWs⟩ := exists_isPreconnected_interior (I := I) x
      (hcl.isOpen_compl.mem_nhds fun ⟨c, hc, hxc⟩ =>
        disjoint_left.1 (M.disjoint_boundary c hc) hxc hxb)
    refine ⟨W, hW, {s}, finite_singleton _, ?_, fun y hy => ⟨s, rfl, hWs ⟨hy.2, ?_⟩⟩⟩
    · rintro _ rfl
      exact ⟨hsc, fun y hy => mem_region.2 ⟨(hs hy).2, fun c hc hyc => (hs hy).1 ⟨c, hc, hyc⟩⟩⟩
    · exact (mem_region.1 hy.1).1
  · obtain ⟨c, hc, hxc⟩ : ∃ c ∈ M.curves, x ∈ c := by
      by_contra h
      exact hx (mem_region.2 ⟨hxb, fun c hc hxc => h ⟨c, hc, hxc⟩⟩)
    obtain ⟨W, hW, P, P', hP, hP', hWP⟩ := exists_nhds_two_pants hc hxc
    refine ⟨W, hW, {P, P'}, (finite_singleton _).insert _, ?_, fun y hy => ?_⟩
    · rintro _ (rfl | rfl)
      exacts [⟨(isConnected_of_isCutComponent hP).isPreconnected, subset_region hP⟩,
        ⟨(isConnected_of_isCutComponent hP').isPreconnected, subset_region hP'⟩]
    · rw [sUnion_pair]
      exact hWP ⟨hy.2, (mem_region.1 hy.1).2 c hc⟩

variable [FiniteDimensional ℝ E]

/-- **Isotopies in the pairs of pants together.**  For each pair of pants let an isotopy which fixes
its complement carry the sets of `F` which meet it to those of `G`.  If each of these sets meets
exactly one pair of pants, an isotopy which fixes the curves and the boundary carries `F` to `G`. -/
theorem exists_isotopy_of_forall_isPants {F G : Set (Set S)}
    (hF : ∀ A ∈ F, ∃ P, IsPants M P ∧ (A ∩ P).Nonempty ∧ A ⊆ P ∪ (region I M.curves)ᶜ)
    (hG : ∀ A ∈ G, (A ∩ region I M.curves).Nonempty)
    (h : ∀ P, IsPants M P → ∃ k : homeoGroup X.orientation (∅ : Set S), IsIsotopy k ∧
      (∀ x ∉ P, (k : S ≃ₜ S) x = x) ∧
        (fun A => (k : S ≃ₜ S) '' A) '' seamsIn F P = seamsIn G P) :
    ∃ k : homeoGroup X.orientation (∅ : Set S), IsIsotopy k ∧
      (∀ x ∉ region I M.curves, (k : S ≃ₜ S) x = x) ∧ (fun A => (k : S ≃ₜ S) '' A) '' F = G := by
  choose! k hk hk0 hk1 using h
  have hmaps : ∀ P, IsPants M P → ∀ x ∈ P, (k P : S ≃ₜ S) x ∈ P := fun P hP x hx => by
    by_contra h
    have e := (k P : S ≃ₜ S).injective (hk0 P hP _ h)
    exact h (by rwa [e])
  obtain ⟨u, hu, hu0, hu1⟩ : ∃ u : homeoGroup X.orientation (∅ : Set S), IsIsotopy u ∧
      (∀ x, (∀ P, IsPants M P → x ∉ P) → (u : S ≃ₜ S) x = x) ∧
        ∀ P, IsPants M P → ∀ x ∈ P, (u : S ≃ₜ S) x = (k P : S ≃ₜ S) x := by
    suffices key : ∀ Q : Set (Set S), Q.Finite → Q ⊆ {P | IsPants M P} →
        ∃ u : homeoGroup X.orientation (∅ : Set S), IsIsotopy u ∧
          (∀ x, (∀ P ∈ Q, x ∉ P) → (u : S ≃ₜ S) x = x) ∧
            ∀ P ∈ Q, ∀ x ∈ P, (u : S ≃ₜ S) x = (k P : S ≃ₜ S) x from
      key _ (finite_isPants M) Subset.rfl
    intro Q hQ
    induction Q, hQ using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨1, Homeomorph.IsotopicThrough.refl (one_mem _), fun _ _ => rfl,
        fun P hP => absurd hP (notMem_empty P)⟩
    | @insert P Q hPQ _ ih =>
      intro hQ
      obtain ⟨u, hu, hu0, hu1⟩ := ih ((subset_insert P Q).trans hQ)
      have hP : IsPants M P := hQ (mem_insert P Q)
      have hdisj : ∀ P' ∈ Q, ∀ x ∈ P, x ∉ P' := fun P' hP' x hx hx' =>
        (eq_or_disjoint hP (hQ (mem_insert_of_mem P hP'))).elim (fun e => hPQ (e ▸ hP'))
          fun h => disjoint_left.1 h hx' hx
      have hmul : ∀ x, ((u * k P : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) x =
          (u : S ≃ₜ S) ((k P : S ≃ₜ S) x) := fun _ => rfl
      refine ⟨u * k P, hu.mul_one (hk P hP), fun x hx => ?_, fun P' hP' x hx => ?_⟩
      · rw [hmul, hk0 P hP x (hx P (mem_insert P Q)),
          hu0 x fun P' hP' => hx P' (mem_insert_of_mem P hP')]
      · rcases hP' with rfl | hP'
        · rw [hmul, hu0 _ fun P' hP' => hdisj P' hP' _ (hmaps _ hP x hx)]
        · rw [hmul, hk0 P hP x fun h => hdisj P' hP' x h hx, hu1 P' hP' x hx]
  have huP : ∀ P, IsPants M P → ∀ A ⊆ P ∪ (region I M.curves)ᶜ,
      (u : S ≃ₜ S) '' A = (k P : S ≃ₜ S) '' A := fun P hP A hA => image_congr fun x hx => by
    rcases hA hx with h | h
    · exact hu1 P hP x h
    · rw [hu0 x fun P' hP' h' => h (subset_region hP' h'),
        hk0 P hP x fun h' => h (subset_region hP h')]
  refine ⟨u, hu, fun x hx => hu0 x fun P hP h => hx (subset_region hP h), subset_antisymm ?_ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨P, hP, hne, hAP⟩ := hF A hA
    have h : (k P : S ≃ₜ S) '' A ∈ seamsIn G P := hk1 P hP ▸ mem_image_of_mem _ ⟨hA, hne⟩
    beta_reduce
    rw [huP P hP A hAP]
    exact h.1
  · intro B hB
    obtain ⟨x, hxB, hx⟩ := hG B hB
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hx
    obtain ⟨A, hA, rfl⟩ : B ∈ (fun A => (k P : S ≃ₜ S) '' A) '' seamsIn F P :=
      (hk1 P hP).symm ▸ ⟨hB, x, hxB, hxP⟩
    refine ⟨A, hA.1, huP P hP A ?_⟩
    obtain ⟨P', hP', -, hAP⟩ := hF A hA.1
    obtain ⟨y, hyA, hyP⟩ := hA.2
    rcases eq_or_disjoint hP hP' with rfl | h
    · exact hAP
    · exact (disjoint_left.1 h ((hAP hyA).resolve_right fun h => h (subset_region hP hyP)) hyP).elim

end FurtherNotions.LegoGraph
