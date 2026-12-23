/-
A closed component of the bottom of a height flow leaves a region of the middle level closed.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.Slides.SideRetraction

/-!
# Closed components of the bottom

Let a part of the boundary lie at the bottom of a height flow and be both closed and open in the
boundary.  The lowest levels near it are closed surfaces.  Some points of the middle level descend
to them, and the region of such a point, in the middle level cut along the circles, does not reach
the boundary.

## Main results

* `FurtherTheory.SuturedDiagram.exists_region_of_bottom`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FurtherTheory.SuturedDiagram

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {c : Fin d → Circle → S} {a : Fin d → M}

/-- **A closed component of the bottom leaves a region closed.**  If a non-empty part of the
bottom is closed and open in the boundary, the middle level without the circles has a component
that does not reach the boundary. -/
theorem exists_region_of_bottom (H : Slides.IsSideFlow ι c a v g Θ)
    (hsad : ∀ i, v (a i) = 0 ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ) {K : Set M} (hK : IsClosed K)
    (hK' : IsClosed ((𝓡∂ 3).boundary M \ K)) (hne : K.Nonempty) (hbot : ∀ q ∈ K, g q = -1) :
    ∃ p ∉ ⋃ i, range (c i), Disjoint (closure (ι '' connectedComponentIn (⋃ i, range (c i))ᶜ p))
      ((𝓡∂ 3).boundary M) := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  have hbd : ∀ q, q ∉ (𝓡∂ 3).boundary M ↔ q ∈ (𝓡∂ 3).interior M := fun q => by
    rw [← ModelWithCorners.compl_boundary]; rfl
  -- disjoint neighbourhoods of the part and of the rest of the boundary
  obtain ⟨O₁, O₂, hO₁, hO₂, hKO₁, hKO₂, hO⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK.isCompact hK'.isCompact disjoint_sdiff_self_right
  have hbO : (𝓡∂ 3).boundary M ⊆ O₁ ∪ O₂ := fun q hq => by
    by_cases hqK : q ∈ K
    exacts [Or.inl (hKO₁ hqK), Or.inr (hKO₂ ⟨hq, hqK⟩)]
  -- a low level inside them
  have hKR : IsCompact (O₁ ∪ O₂)ᶜ := (hO₁.union hO₂).isClosed_compl.isCompact
  obtain ⟨ℓ, ⟨hℓ0, hℓa, hℓO⟩, hℓ1⟩ : ∃ ℓ : ℝ, (ℓ < 0 ∧ (∀ i, ℓ < g (a i)) ∧
      ∀ q ∈ (O₁ ∪ O₂)ᶜ, ℓ < g q) ∧ -1 < ℓ := by
    refine ((Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
      (Filter.Eventually.and (nhdsWithin_le_nhds (eventually_all.2 fun i =>
        Iio_mem_nhds (abs_lt.1 (h.abs_lt_one _ (H.mem_interior i))).1)) (nhdsWithin_le_nhds
          (hKR.eventually_forall_of_forall_eventually fun q hq => ?_)))).and
            self_mem_nhdsWithin : ∀ᶠ ℓ in 𝓝[>] (-1 : ℝ), _).exists
    exact continuousAt_fst.eventually_lt (hgc.comp continuous_snd).continuousAt
      (abs_lt.1 (h.abs_lt_one q ((hbd q).1 fun hb => hq (hbO hb)))).1
  have hlow : ∀ q, g q ≤ ℓ → q ∈ O₁ ∪ O₂ := fun q hq => by_contra fun hn => (hℓO q hn).not_ge hq
  have hzero : ∀ q, v q = 0 → -1 < g q → g q ≤ 0 → ℓ < g q ∧ g q < 0 := fun q h0 h1 h2 => by
    obtain ⟨i, rfl⟩ := H.mem_range q h0 h1 h2
    exact ⟨hℓa i, H.height_neg i⟩
  have hneℓ : ∀ q, g q = ℓ → v q ≠ 0 := fun q hq h0 =>
    (hzero q h0 (hq ▸ hℓ1) (hq.trans_le hℓ0.le)).1.ne' hq
  have hne0 : ∀ q, g q = 0 → v q ≠ 0 := fun q hq h0 =>
    (hzero q h0 (by linarith) hq.le).2.ne hq
  -- a point of the level near the part
  obtain ⟨y₁, hy₁i, hy₁g, hy₁O⟩ : ∃ y ∈ (𝓡∂ 3).interior M, g y = ℓ ∧ y ∈ O₁ := by
    obtain ⟨x, hx⟩ := hne
    have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨y, ⟨hyO, hyℓ⟩, hyi⟩ := ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty
      (O₁ ∩ {q | g q < ℓ}) (hO₁.inter (isOpen_lt hgc continuous_const))
      ⟨x, hKO₁ hx, by show g x < ℓ; rwa [hbot x hx]⟩
    have hy1 : -1 < g y := (abs_lt.1 (h.abs_lt_one y hyi)).1
    have hyℓ' : g y < ℓ := hyℓ
    obtain ⟨t, ht⟩ := h.exists_time_of_slab (lo := g y) (hi := ℓ) (q := y) (c := ℓ)
      (fun x hx h0 => (hzero x h0 (hy1.trans_le hx.1) (hx.2.trans hℓ0.le)).1.not_ge hx.2)
      ⟨le_rfl, hyℓ'.le⟩ ⟨hyℓ'.le, le_rfl⟩
    refine ⟨Θ t y, (h.mem_interior_iff t y).2 hyi, ht, ?_⟩
    have ht0 : 0 ≤ t := by
      by_contra hneg
      have h1 := h.monotone_height y (not_le.1 hneg).le
      simp only [ht, h.map_zero] at h1
      exact h1.not_gt hyℓ'
    have hsub : (fun s => Θ s y) '' Icc 0 t ⊆ O₁ :=
      (isPreconnected_Icc.image _ (h.continuous_orbit y).continuousOn).subset_left_of_subset_union
        hO₁ hO₂ hO (by
          rintro _ ⟨s, hs, rfl⟩
          exact hlow _ ((h.monotone_height y hs.2).trans_eq ht))
        ⟨y, ⟨0, left_mem_Icc.2 ht0, h.map_zero y⟩, hyO⟩
    exact hsub ⟨t, right_mem_Icc.2 ht0, rfl⟩
  -- another one, whose orbit does not tend to a zero
  set F := {q | v q ≠ 0 ∧ g q = ℓ ∧ ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i))}
  have hF : F.Finite := by
    refine (finite_iUnion fun i => ?_).subset (fun q hq => mem_iUnion.2 (hq.2.2.imp fun i hi =>
      (⟨hq.1, hq.2.1, hi⟩ : q ∈ {q | v q ≠ 0 ∧ g q = ℓ ∧
        Tendsto (fun t => Θ t q) atTop (𝓝 (a i))})))
    obtain ⟨h0, k, Φ, hΦ⟩ := hsad i
    exact (hΦ.finite_descending_level h h0 ℓ).1
  obtain ⟨y, hyi, hyg, hyO, hyF⟩ : ∃ y ∈ (𝓡∂ 3).interior M, g y = ℓ ∧ y ∈ O₁ ∧ y ∉ F := by
    obtain ⟨Φ, hyΦ, hΦi, -, -, hΦg⟩ := exists_levelChart h.contMDiff_height hy₁i fun h0 => by
      have := h.mfderiv_pos y₁ (hneℓ y₁ hy₁g)
      rw [h0] at this
      exact lt_irrefl (0 : ℝ) this
    have hu : (ℓ, (Φ y₁).2) = Φ y₁ := Prod.ext ((hΦg y₁ hyΦ).trans hy₁g).symm rfl
    have hut : (ℓ, (Φ y₁).2) ∈ Φ.target := hu ▸ Φ.map_source hyΦ
    have hN : ∀ᶠ z in 𝓝 (Φ y₁).2, (ℓ, z) ∈ Φ.target ∧ Φ.symm (ℓ, z) ∈ O₁ := by
      have hc : Tendsto (fun z : ℂ => (ℓ, z)) (𝓝 (Φ y₁).2) (𝓝 (ℓ, (Φ y₁).2)) :=
        (Continuous.prodMk_right ℓ).tendsto _
      refine (hc.eventually (Φ.open_target.mem_nhds hut)).and (hc.eventually
        ((Φ.continuousAt_symm hut).preimage_mem_nhds (hO₁.mem_nhds ?_)))
      rwa [hu, Φ.left_inv hyΦ]
    obtain ⟨z, ⟨hzt, hzO⟩, hzF⟩ : ({z | (ℓ, z) ∈ Φ.target ∧ Φ.symm (ℓ, z) ∈ O₁} \
        {z | (ℓ, z) ∈ Φ.target ∧ Φ.symm (ℓ, z) ∈ F}).Nonempty := by
      refine ((infinite_of_mem_nhds _ hN).sdiff (Set.Finite.of_finite_image
        (f := fun z => Φ.symm (ℓ, z)) (hF.subset ?_) fun z hz z' hz' he => ?_)).nonempty
      · rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      · exact congrArg Prod.snd (Φ.symm.injOn hz.1 hz'.1 he)
    exact ⟨Φ.symm (ℓ, z), hΦi (Φ.map_target hzt), by
      rw [← hΦg _ (Φ.map_target hzt), Φ.right_inv hzt], hzO, fun hf => hzF ⟨hzt, hf⟩⟩
  -- the point of the middle level above it
  obtain ⟨t, ht⟩ : ∃ t, g (Θ t y) = 0 := by
    rcases h.neg.exists_time_or_tendsto_atBot (c := 0) (q := y)
      (neg_ne_zero.2 (hneℓ y hyg)) (by rw [hyg]; linarith) ((finite_range a).subset fun x hx =>
        H.mem_range x (neg_eq_zero.1 hx.1) (by have := hx.2.2; rw [hyg] at this; linarith)
          (by linarith [hx.2.1])) with ⟨t, ht⟩ | ⟨x, hx0, hxg, hxt⟩
    · exact ⟨-t, neg_eq_zero.1 ht⟩
    · obtain ⟨i, rfl⟩ := H.mem_range x (neg_eq_zero.1 hx0)
        (by have := hxg.2; rw [hyg] at this; linarith) (by linarith [hxg.1])
      refine absurd ⟨hneℓ y hyg, hyg, i, ?_⟩ hyF
      simpa [comp_def] using hxt.comp tendsto_neg_atTop_atBot
  obtain ⟨p, hp⟩ : Θ t y ∈ range ι := H.range_eq.symm.subset ⟨(h.mem_interior_iff t y).2 hyi, ht⟩
  have hout : ∀ x : S, x ∉ ⋃ i, range (c i) → ∃ s, g (Θ s (ι x)) = ℓ := fun x hx => by
    obtain ⟨hxi, hx0⟩ := H.range_eq.subset (mem_range_self x)
    rcases h.exists_time_or_tendsto_atBot (c := ℓ) (hne0 _ hx0) (by linarith)
      ((finite_range a).subset fun q hq => H.mem_range q hq.1 (hℓ1.trans_le hq.2.1)
        (hq.2.2.trans_eq hx0)) with hs | ⟨q, hq0, hqg, hqt⟩
    · exact hs
    · obtain ⟨i, rfl⟩ := H.mem_range q hq0 (hℓ1.trans_le hqg.1) (hqg.2.trans_eq hx0)
      obtain ⟨x', hx', he⟩ := (H.image_range i).symm.subset ⟨hxi, hx0, hqt⟩
      exact absurd (mem_iUnion.2 ⟨i, H.isEmbedding.injective he ▸ hx'⟩) hx
  have hpc : p ∉ ⋃ i, range (c i) := fun hmem => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    obtain ⟨-, -, hlim⟩ := (H.image_range i).subset (mem_image_of_mem ι hi)
    rw [hp] at hlim
    have h1 := (h.monotone_height (Θ t y)).le_of_tendsto ((hgc.tendsto (a i)).comp hlim) (-t)
    rw [h.flow_neg_flow, hyg] at h1
    exact (hℓa i).not_ge h1
  -- the region of that point descends to the level near the part
  set π : M → M := fun q => Θ (levelTime g Θ ℓ q) q
  set U := connectedComponentIn (⋃ i, range (c i))ᶜ p
  have hUc : ∀ x ∈ U, x ∉ ⋃ i, range (c i) := fun x hx => connectedComponentIn_subset _ _ hx
  have hπ : π '' (ι '' U) ⊆ O₁ := by
    refine ((isPreconnected_connectedComponentIn.image _
      H.isEmbedding.continuous.continuousOn).image _ ?_).subset_left_of_subset_union hO₁ hO₂ hO
      ?_ ⟨y, ⟨ι p, mem_image_of_mem ι (mem_connectedComponentIn hpc), ?_⟩, hyO⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.continuousAt_flow_levelTime (hne0 _ (H.range_eq.subset (mem_range_self x)).2)
        (hout x (hUc x hx))).continuousWithinAt
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hlow _ (IsHeightFlow.apply_levelTime (hout x (hUc x hx))).le
    · have h1 : levelTime g Θ ℓ (Θ t y) = -t :=
        h.levelTime_eq (h.field_flow_ne_zero (hneℓ y hyg) _) (by rw [h.flow_neg_flow]; exact hyg)
      simp only [π, hp, h1]
      exact h.flow_neg_flow _ _
  refine ⟨p, hpc, disjoint_left.2 fun q hq hqb => ?_⟩
  have hq0 : g q = 0 := closure_minimal
    (by rintro _ ⟨x, -, rfl⟩; exact (H.range_eq.subset (mem_range_self x)).2)
    (isClosed_eq hgc continuous_const) hq
  -- a boundary point of the region would descend to the boundary near the part
  have hqt : ∃ s, g (Θ s q) = ℓ := by
    rcases h.exists_time_or_tendsto_atBot (c := ℓ) (hne0 _ hq0) (by linarith)
      ((finite_range a).subset fun x hx => H.mem_range x hx.1 (hℓ1.trans_le hx.2.1)
        (hx.2.2.trans_eq hq0)) with hs | ⟨x, hx0, hxg, hxt⟩
    · exact hs
    · obtain ⟨i, rfl⟩ := H.mem_range x hx0 (hℓ1.trans_le hxg.1) (hxg.2.trans_eq hq0)
      obtain ⟨s, hs⟩ := (hxt.eventually
        ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
      exact absurd hqb ((hbd q).2 ((h.mem_interior_iff s q).1 hs))
  have hπq : π q ∈ closure O₁ := closure_mono hπ (ContinuousWithinAt.mem_closure_image
    (h.continuousAt_flow_levelTime (hne0 q hq0) hqt).continuousWithinAt hq)
  have hπb : π q ∈ (𝓡∂ 3).boundary M := by
    by_contra hn
    exact (hbd q).2 ((h.mem_interior_iff _ q).1 ((hbd _).1 hn)) hqb
  have hπg : g (π q) = ℓ := IsHeightFlow.apply_levelTime hqt
  by_cases hπK : π q ∈ K
  · exact hℓ1.ne ((hbot _ hπK).symm.trans hπg)
  · exact disjoint_left.1 (hO.symm.closure_right hO₂) (hKO₂ ⟨hπb, hπK⟩) hπq

end FurtherTheory.SuturedDiagram

end
