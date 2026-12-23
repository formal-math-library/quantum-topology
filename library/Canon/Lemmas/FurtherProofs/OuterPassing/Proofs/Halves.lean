/-
Free points off a disc in two diagrams that agree outside it.
-/
import Canon.Lemmas.FloerLinks.RootValue.Flow
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique
import Canon.Lemmas.FurtherProofs.OuterPassing.Ladders

/-!
# Halves of crossing segments outside a disc

Either half of a segment of a crossing is free up to the crossing point.  So in two diagrams that
agree outside a disc a free point off the disc is joined, in both by one path, to a plain point of
both on a segment of their resolutions that leaves the disc.

## Main results

* `FloerLinks.OuterPassing.joinedIn_half`: halves are free.
* `FloerLinks.OuterPassing.exists_plain_of_free`: the common plain point.
* `FloerLinks.OuterPassing.exists_free_of_corner`: a common free point off the disc.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching FloerLinks.RootValue

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- A point of a segment in its parameter. -/
private theorem lineMap_mem {D : DrawnDiagram} (f : Fin D.numEdges) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (D.tail f) (D.head f) s ∈ segment ℝ (D.tail f) (D.head f) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- **Halves are free.**  Two points on one side of the crossing point of a crossing segment are
joined along it among the free points. -/
theorem joinedIn_half (hD : CrossingsApart D) {c : Fin D.numCrossings} {f : Fin D.numEdges}
    (hf : f = D.overEdge c ∨ f = D.underEdge c) {t : ℝ}
    (ht : Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail f) (D.head f) t)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hside : a < t ∧ b < t ∨ t < a ∧ t < b) :
    JoinedIn (freeSupport D) (AffineMap.lineMap (D.tail f) (D.head f) a)
      (AffineMap.lineMap (D.tail f) (D.head f) b) := by
  refine JoinedIn.ofLine
    (f := fun s => AffineMap.lineMap (D.tail f) (D.head f) (a + s * (b - a))) (by fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨s, hs, rfl⟩
  have hmem : a + s * (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, hb.1, hs.1, hs.2], by nlinarith [ha.2, hb.2, hs.1, hs.2]⟩
  have hne : a + s * (b - a) ≠ t := by
    intro e
    rcases le_total a b with hab | hab
    · have k₁ := mul_nonneg hs.1 (sub_nonneg.2 hab)
      have k₂ := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hab)
      rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
    · have k₁ := mul_nonneg hs.1 (sub_nonneg.2 hab)
      have k₂ := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hab)
      rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  refine ⟨mem_iUnion.2 ⟨f, lineMap_mem f hmem⟩, fun d hd => hne ?_⟩
  obtain rfl : c = d := crossing_eq_of_mem hD hf (.inl rfl) (lineMap_mem f hmem) hd.1
  exact AffineMap.lineMap_injective ℝ (D.tail_ne_head f) (Placement.crossPoint_unique hd ht)

/-- The corresponding crossing segment of a crossing with the same four ends. -/
theorem exists_segment_of_ends {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h₁ : D.tail (D.overEdge c) = D'.tail (D'.overEdge c'))
    (h₂ : D.head (D.overEdge c) = D'.head (D'.overEdge c'))
    (h₃ : D.tail (D.underEdge c) = D'.tail (D'.underEdge c'))
    (h₄ : D.head (D.underEdge c) = D'.head (D'.underEdge c')) {f : Fin D.numEdges}
    (hf : f = D.overEdge c ∨ f = D.underEdge c) :
    ∃ f', (f' = D'.overEdge c' ∨ f' = D'.underEdge c') ∧ D'.tail f' = D.tail f ∧
      D'.head f' = D.head f ∧ ∀ p, Placement.IsCrossPoint D c p → Placement.IsCrossPoint D' c' p := by
  have hx : ∀ p, Placement.IsCrossPoint D c p → Placement.IsCrossPoint D' c' p := fun p hp => by
    unfold Placement.IsCrossPoint at hp ⊢
    rwa [← h₁, ← h₂, ← h₃, ← h₄]
  rcases hf with rfl | rfl
  exacts [⟨_, .inl rfl, h₁.symm, h₂.symm, hx⟩, ⟨_, .inr rfl, h₃.symm, h₄.symm, hx⟩]

variable (h : AgreeOutside D D' U m)

include h

/-- A segment that is not in the disc is one of the other diagram, plain if it was. -/
theorem exists_outer_segment {e : Fin D.numEdges} (he : ¬ InDisc D U e) :
    ∃ e', ¬ InDisc D' U e' ∧ D'.tail e' = D.tail e ∧ D'.head e' = D.head e ∧
      (D.IsPlain e → D'.IsPlain e') := by
  obtain ⟨-, -, -, -, -, hD, hD', hseg, hcross⟩ := h
  have hmem : (D.tail e, D.head e) ∈
      {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} := ⟨e, he, rfl⟩
  rw [hseg] at hmem
  obtain ⟨e', hn, he'⟩ := hmem
  obtain ⟨ht, hh⟩ := Prod.mk.inj he'
  refine ⟨e', hn, ht.symm, hh.symm, fun hplain c' => ?_⟩
  by_cases hc' : (c' : ℕ) < m
  · obtain ⟨q₁, -, q₃, -⟩ := hcross ⟨c', lt_of_lt_of_le hc' hD.1⟩ c' rfl hc'
    exact ⟨fun q => (hplain _).1 (D.tail_injective (by rw [ht, ← q, q₁])),
      fun q => (hplain _).2 (D.tail_injective (by rw [ht, ← q, q₃]))⟩
  · obtain ⟨ho, hu⟩ := hD'.2.2.2 c' (not_lt.1 hc')
    exact ⟨fun q => hn (q ▸ ho), fun q => hn (q ▸ hu)⟩

/-- A corner of a crossing outside the disc lies on a piece of its ladder that leaves the disc. -/
theorem exists_leaving_at_corner {c : Fin D.numCrossings} (hc : (c : ℕ) < m) {p : ℝ × ℝ}
    (hp : p ∈ TraceMatching.corners D c) (r : D.State) :
    ∃ a, LeavesDisc U (D.resolution r) a ∧
      p ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) := by
  obtain ⟨k, hk, rfl⟩ := exists_node_of_mem_corners hp
  obtain ⟨hU, -, hint, hu, -, hD, -, -, -⟩ := h
  have out : ∀ l : Fin 8, 4 ≤ l → D.node c l ∉ U := fun l hl =>
    notMem_of_mem_interior hU.convex hint (hD.2.2.1 c hc) (node_mem_interior c hl)
  have pres : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 7 →
      D.pieceThickness r (.inr (c, j)) ≠ 0 := by
    rintro j (rfl | rfl | rfl | rfl) <;> rw [TraceMatching.pieceThickness_inr hu] <;>
      rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;> simp [h, ladderLabel]
  have key : ∀ j : Fin 8, (j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 7) →
      (k = ladderSource j ∧ 4 ≤ ladderTarget j ∨ k = ladderTarget j ∧ 4 ≤ ladderSource j) →
      ∃ a, LeavesDisc U (D.resolution r) a ∧
        D.node c k ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) := by
    intro j hj hkj
    obtain ⟨a, ha₁, ha₂⟩ := exists_segment_rail (pres j hj)
    refine ⟨a, ?_, ?_⟩
    · rw [LeavesDisc, ha₁, ha₂]
      exact hkj.symm.imp (fun q => out _ q.2) fun q => out _ q.2
    · rw [ha₁, ha₂]
      exact node_mem_rail c (hkj.imp And.left And.left)
  fin_cases k
  · exact key 0 (by decide) (by decide)
  · exact key 1 (by decide) (by decide)
  · exact key 6 (by decide) (by decide)
  · exact key 7 (by decide) (by decide)
  all_goals exact absurd hk (by decide)

/-- **The common plain point.**  A free point off the disc is joined in both diagrams to one
plain point of both, which lies on a leaving segment of every resolution. -/
theorem exists_plain_of_free (hD : CrossingsApart D) (hD' : CrossingsApart D') {z : ℝ × ℝ}
    (hz : z ∈ freeSupport D) (hzU : z ∉ U) :
    ∃ p, p ∈ plainSupport D ∧ p ∈ plainSupport D' ∧ JoinedIn (freeSupport D) z p ∧
      JoinedIn (freeSupport D') z p ∧ ∀ r : D.State, ∃ a, LeavesDisc U (D.resolution r) a ∧
        p ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) := by
  obtain ⟨f, hzf⟩ := mem_iUnion.1 hz.1
  have hout : ¬ InDisc D U f := fun hin => hzU (h.1.convex.segment_subset hin.1 hin.2 hzf)
  obtain ⟨f', -, ft, fh, fplain⟩ := exists_outer_segment h hout
  by_cases hp : D.IsPlain f
  · have hzD : z ∈ plainSupport D := mem_iUnion₂.2 ⟨f, hp, hzf⟩
    have hzD' : z ∈ plainSupport D' := mem_iUnion₂.2 ⟨f', fplain hp, by rwa [ft, fh]⟩
    refine ⟨z, hzD, hzD', .refl hz, .refl (plainSupport_subset_freeSupport hzD'), fun r => ?_⟩
    obtain ⟨a, h₁, h₂⟩ := exists_segment_plain (r := r) hp
    refine ⟨a, ?_, by rwa [h₁, h₂]⟩
    rw [LeavesDisc, h₁, h₂]
    exact not_and_or.1 hout
  obtain ⟨c, hf⟩ := exists_crossing_of_not_isPlain hp
  have hc : (c : ℕ) < m := by
    by_contra hge
    obtain ⟨ho, hu⟩ := h.2.2.2.2.2.1.2.2.2 c (not_lt.1 hge)
    rcases hf with rfl | rfl
    exacts [hout ho, hout hu]
  obtain ⟨t, ht⟩ := exists_crossParam hD
  obtain ⟨htI, htc⟩ := ht c f hf
  rw [segment_eq_image_lineMap] at hzf
  obtain ⟨s, hs, rfl⟩ := hzf
  have hst : s ≠ t f := fun e => hz.2 c (e ▸ htc)
  obtain ⟨q₁, q₂, q₃, q₄⟩ := h.2.2.2.2.2.2.2.2 c ⟨c, lt_of_lt_of_le hc h.2.2.2.2.2.2.1.1⟩ rfl hc
  obtain ⟨g, hg, gt, gh, gx⟩ := exists_segment_of_ends q₁ q₂ q₃ q₄ hf
  obtain ⟨pt, ph⟩ := tail_head_mem_plainSupport hD hf
  obtain ⟨pt', ph'⟩ := tail_head_mem_plainSupport hD' hg
  have hcor : D.tail f ∈ TraceMatching.corners D c ∧ D.head f ∈ TraceMatching.corners D c := by
    rcases hf with rfl | rfl <;> simp [TraceMatching.corners]
  have htc' := gx _ htc
  rw [← gt, ← gh] at htc'
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · refine ⟨D.tail f, pt, gt ▸ pt', ?_, ?_, exists_leaving_at_corner h hc hcor.1⟩
    · have := joinedIn_half hD hf htc hs ⟨le_rfl, zero_le_one⟩ (.inl ⟨hlt, htI.1⟩)
      rwa [AffineMap.lineMap_apply_zero] at this
    · have := joinedIn_half hD' hg htc' hs ⟨le_rfl, zero_le_one⟩ (.inl ⟨hlt, htI.1⟩)
      rwa [AffineMap.lineMap_apply_zero, gt, gh] at this
  · refine ⟨D.head f, ph, gh ▸ ph', ?_, ?_, exists_leaving_at_corner h hc hcor.2⟩
    · have := joinedIn_half hD hf htc hs ⟨zero_le_one, le_rfl⟩ (.inr ⟨hlt, htI.2⟩)
      rwa [AffineMap.lineMap_apply_one] at this
    · have := joinedIn_half hD' hg htc' hs ⟨zero_le_one, le_rfl⟩ (.inr ⟨hlt, htI.2⟩)
      rwa [AffineMap.lineMap_apply_one, gt, gh] at this

/-- **A common free point off the disc.**  A corner of a crossing outside the disc is plain in
both diagrams and joined in both to one point off the disc. -/
theorem exists_free_of_corner (hD : CrossingsApart D) (hD' : CrossingsApart D')
    {c : Fin D.numCrossings} (hc : (c : ℕ) < m) {u : ℝ × ℝ}
    (hu : u ∈ TraceMatching.corners D c) :
    u ∈ plainSupport D ∧ u ∈ plainSupport D' ∧
      ∃ y ∉ U, JoinedIn (freeSupport D) u y ∧ JoinedIn (freeSupport D') u y := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -, hcross⟩ := h
  obtain ⟨f, hf, huf⟩ := exists_end_of_mem_corners hu
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c ⟨c, lt_of_lt_of_le hc hfit'.1⟩ rfl hc
  obtain ⟨g, hg, gt, gh, gx⟩ := exists_segment_of_ends q₁ q₂ q₃ q₄ hf
  obtain ⟨pt, ph⟩ := tail_head_mem_plainSupport hD hf
  obtain ⟨pt', ph'⟩ := tail_head_mem_plainSupport hD' hg
  rw [gt] at pt'
  rw [gh] at ph'
  obtain ⟨t, ht⟩ := exists_crossParam hD
  obtain ⟨htI, htc⟩ := ht c f hf
  have htc' := gx _ htc
  rw [← gt, ← gh] at htc'
  have hsub : segment ℝ (D.tail f) (D.head f) ⊆ convexHull ℝ (FoamCat.corners D c) := by
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_)
      (subset_convexHull ℝ _ ?_) <;> rcases hf with rfl | rfl <;> simp [FoamCat.corners]
  -- on either side a point off the disc
  have off : ∀ s s' : ℝ, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → s ≠ s' →
      AffineMap.lineMap (D.tail f) (D.head f) s ∈ U →
      AffineMap.lineMap (D.tail f) (D.head f) s' ∉ U := by
    intro s s' hs hs' hne h₁ h₂
    have hmid : (1 / 2 : ℝ) • AffineMap.lineMap (D.tail f) (D.head f) s +
        (1 / 2 : ℝ) • AffineMap.lineMap (D.tail f) (D.head f) s' ∈ interior U :=
      hU h₁ h₂ (fun e => hne (AffineMap.lineMap_injective ℝ (D.tail_ne_head f) e))
        (by norm_num) (by norm_num) (by norm_num)
    exact (hfit.2.2.1 c hc).le ⟨hsub ((convex_segment _ _) (lineMap_mem f hs) (lineMap_mem f hs')
      (by norm_num) (by norm_num) (by norm_num)), hmid⟩
  have joins : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (a < t f ∧ b < t f ∨ t f < a ∧ t f < b) →
      JoinedIn (freeSupport D) (AffineMap.lineMap (D.tail f) (D.head f) a)
          (AffineMap.lineMap (D.tail f) (D.head f) b) ∧
        JoinedIn (freeSupport D') (AffineMap.lineMap (D.tail f) (D.head f) a)
          (AffineMap.lineMap (D.tail f) (D.head f) b) := fun a b ha hb hside =>
    ⟨joinedIn_half hD hf htc ha hb hside, by
      have := joinedIn_half hD' hg htc' ha hb hside
      rwa [gt, gh] at this⟩
  have finish : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≠ b →
      (a < t f ∧ b < t f ∨ t f < a ∧ t f < b) →
      AffineMap.lineMap (D.tail f) (D.head f) a = u →
      ∃ y ∉ U, JoinedIn (freeSupport D) u y ∧ JoinedIn (freeSupport D') u y := by
    intro a b ha hb hne hside hau
    subst hau
    by_cases hin : AffineMap.lineMap (D.tail f) (D.head f) a ∈ U
    · exact ⟨_, off a b ha hb hne hin, joins a b ha hb hside⟩
    · exact ⟨_, hin, joins a a ha ha (hside.imp (fun q => ⟨q.1, q.1⟩) fun q => ⟨q.1, q.1⟩)⟩
  rcases huf with rfl | rfl
  · exact ⟨pt, pt', finish 0 (t f / 2) ⟨le_rfl, zero_le_one⟩
      ⟨by linarith [htI.1], by linarith [htI.2]⟩ (by linarith [htI.1])
      (.inl ⟨htI.1, by linarith [htI.1]⟩) (AffineMap.lineMap_apply_zero _ _)⟩
  · exact ⟨ph, ph', finish 1 ((1 + t f) / 2) ⟨zero_le_one, le_rfl⟩
      ⟨by linarith [htI.1], by linarith [htI.2]⟩ (by linarith [htI.2])
      (.inr ⟨htI.2, by linarith [htI.2]⟩) (AffineMap.lineMap_apply_one _ _)⟩

end FloerLinks.OuterPassing

end
