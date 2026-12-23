/-
The ladders inside the crossings of a resolution.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Corners
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces

/-!
# Ladders in a resolution

A resolution of an uncoloured diagram consists of the plain segments and, inside each crossing, a
ladder.  Ladders of crossings drawn apart are disjoint and meet the plain segments at their
corners only; the web has vertices only at the ends of the thick middles of ladders.

## Main definitions

* `FloerLinks.TraceMatching.ladder`: the points of the ladder at a crossing.

## Main results

* `FloerLinks.TraceMatching.mem_webSupport_resolution_iff`: the points of a resolution.
* `FloerLinks.TraceMatching.exists_node_of_isVertex`: where the vertices are.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

variable {D : DrawnDiagram} {r : D.State} {c : Fin D.numCrossings}

/-- The points of one piece of a ladder. -/
def rail (D : DrawnDiagram) (c : Fin D.numCrossings) (i : Fin 8) : Set (ℝ × ℝ) :=
  segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i))

/-- The points of the ladder at a crossing in a resolution. -/
def ladder (D : DrawnDiagram) (r : D.State) (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  ⋃ i ∈ {j | D.pieceThickness r (.inr (c, j)) ≠ 0}, rail D c i

/-- A present piece lies in the ladder. -/
theorem rail_subset_ladder {i : Fin 8} (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) :
    rail D c i ⊆ ladder D r c :=
  fun _ h => mem_biUnion (show i ∈ {_j | _} from hi) h

/-- A ladder is closed. -/
theorem isClosed_ladder : IsClosed (ladder D r c) := (toFinite _).isClosed_biUnion fun i _ => by
  rw [rail, segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- The pieces of an uncoloured ladder. -/
theorem pieceThickness_inr (hu : D.IsUncoloured) (i : Fin 8) :
    D.pieceThickness r (.inr (c, i)) = ladderLabel 1 1 (r c : ℕ) i := by
  simp [DrawnDiagram.pieceThickness, DrawnDiagram.rung, DrawnDiagram.leftColour,
    DrawnDiagram.rightColour, hu _]

/-- An uncoloured crossing has two ladders. -/
theorem state_eq_zero_or_one (hu : D.IsUncoloured) : (r c : ℕ) = 0 ∨ (r c : ℕ) = 1 := by
  have := (r c).isLt
  simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hu _] at this
  omega

/-- A plain segment is a segment of every resolution. -/
theorem exists_segment_plain {e : Fin D.numEdges} (he : D.IsPlain e) :
    ∃ i, (D.resolution r).tail i = D.tail e ∧ (D.resolution r).head i = D.head e := by
  obtain ⟨i, h₁, h₂, -⟩ := ResolutionPieces.exists_segment D r (.inl e)
    (by simp [DrawnDiagram.pieceThickness, he, (D.colour_pos e).ne'])
  exact ⟨i, h₁, h₂⟩

/-- A present piece of a ladder is a segment of the resolution. -/
theorem exists_segment_rail {i : Fin 8} (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) :
    ∃ e, (D.resolution r).tail e = D.node c (ladderSource i) ∧
      (D.resolution r).head e = D.node c (ladderTarget i) := by
  obtain ⟨e, h₁, h₂, -⟩ := ResolutionPieces.exists_segment D r (.inr (c, i)) hi
  exact ⟨e, h₁, h₂⟩

/-- **The points of a resolution**: plain segments and ladders. -/
theorem mem_webSupport_resolution_iff {z : ℝ × ℝ} :
    z ∈ webSupport (D.resolution r) ↔ z ∈ plainSupport D ∨ ∃ c, z ∈ ladder D r c := by
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have hne := D.pieceThickness_pieceAt r i
    change z ∈ segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) at hi
    revert hne hi
    rcases D.pieceAt r i with e | ⟨c, j⟩ <;> intro hne hi
    · exact .inl (mem_iUnion₂.2 ⟨e, D.isPlain_of_present r hne, hi⟩)
    · exact .inr ⟨c, rail_subset_ladder hne hi⟩
  · rintro (h | ⟨c, h⟩)
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 h
      obtain ⟨i, h₁, h₂⟩ := exists_segment_plain (r := r) he
      exact mem_iUnion.2 ⟨i, by rwa [h₁, h₂]⟩
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 h
      obtain ⟨e, h₁, h₂⟩ := exists_segment_rail hi
      exact mem_iUnion.2 ⟨e, by rw [h₁, h₂]; exact hz⟩

/-- The corners of a crossing. -/
def corners (D : DrawnDiagram) (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c), D.head (D.underEdge c)}

/-- A corner is an end of a segment of the crossing. -/
theorem exists_end_of_mem_corners {z : ℝ × ℝ} (hz : z ∈ corners D c) :
    ∃ f, (f = D.overEdge c ∨ f = D.underEdge c) ∧ (z = D.tail f ∨ z = D.head f) := by
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨_, .inl rfl, .inl rfl⟩, ⟨_, .inl rfl, .inr rfl⟩, ⟨_, .inr rfl, .inl rfl⟩,
    ⟨_, .inr rfl, .inr rfl⟩]

/-- A ladder lies in the quadrilateral of its crossing. -/
theorem ladder_subset_hull : ladder D r c ⊆ convexHull ℝ (corners D c) :=
  iUnion₂_subset fun _ _ =>
    (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _)

/-- Plain segments meet a ladder at corners only. -/
theorem mem_corners_of_mem_plainSupport {z : ℝ × ℝ} (hz : z ∈ ladder D r c)
    (hp : z ∈ plainSupport D) : z ∈ corners D c := by
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hp
  exact (D.quad_edge c e (Ne.symm (he c).1) (Ne.symm (he c).2) ⟨ladder_subset_hull hz, hze⟩).1

/-- Different ladders are disjoint. -/
theorem eq_of_mem_ladder (hD : CrossingsApart D) {c' : Fin D.numCrossings} {z : ℝ × ℝ}
    (hz : z ∈ ladder D r c) (hz' : z ∈ ladder D r c') : c = c' := by
  by_contra hne
  obtain ⟨h, h'⟩ := D.quad_quad c c' hne ⟨ladder_subset_hull hz, ladder_subset_hull hz'⟩
  obtain ⟨f, hf, hzf⟩ := exists_end_of_mem_corners h
  obtain ⟨f', hf', hzf'⟩ := exists_end_of_mem_corners h'
  have key : ∀ {g}, (z = D.tail g ∨ z = D.head g) → z ∈ segment ℝ (D.tail g) (D.head g) := by
    rintro g (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  exact hne (crossing_eq_of_mem hD hf hf' (key hzf) (key hzf'))

/-- The first four nodes of a ladder are the corners. -/
theorem node_mem_corners (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    D.node c k ∈ corners D c := by
  rw [corners, ← D.corner_set c]
  revert hk
  fin_cases k <;> intro hk <;>
    first
      | exact absurd hk (by decide)
      | simp [DrawnDiagram.node, ladderNode]

/-- A corner is a plain point. -/
theorem node_mem_plainSupport (hD : CrossingsApart D) {k : Fin 8} (hk : k < 4) :
    D.node c k ∈ plainSupport D := by
  obtain ⟨f, hf, hzf⟩ := exists_end_of_mem_corners (node_mem_corners c hk)
  obtain ⟨h₁, h₂⟩ := tail_head_mem_plainSupport hD hf
  rcases hzf with h | h <;> rw [h] <;> assumption

open Classical in
/-- **The vertices of a resolution** are the ends of the thick middles. -/
theorem exists_node_of_isVertex (hu : D.IsUncoloured) {p : ℝ × ℝ}
    (hp : (D.resolution r).IsVertex p) :
    ∃ c, (r c : ℕ) = 1 ∧ (p = D.node c 4 ∨ p = D.node c 7) := by
  have hcard : D.endWeight r D.pieceHead (fun n => min n 1) p +
      D.endWeight r D.pieceTail (fun n => min n 1) p = 3 := by
    have e : ∀ f : D.Piece → ℝ × ℝ,
        (∑ i, if f (D.pieceAt r i) = p then 1 else 0) =
          D.endWeight r f (fun n => min n 1) p := fun f => by
      rw [D.sum_pieceAt r fun x => if f x = p then 1 else 0]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D.pieceThickness r x = 0
      · simp [h]
      · simp [h, Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 h)]
    rw [← e, ← e, ← Finset.sum_add_distrib, ← (hp : _ = 3), Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := D.pieceTail_ne_pieceHead (D.pieceAt r i)
    simp only [DrawnDiagram.resolution]
    split_ifs <;> simp_all
  by_cases hin : ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p
  · obtain ⟨c, k, hk, rfl⟩ := hin
    rw [D.endWeight_inside r (by simp) c hk ladderTarget D.pieceHead (fun _ _ => rfl)
        (fun _ => .inr rfl),
      D.endWeight_inside r (by simp) c hk ladderSource D.pieceTail (fun _ _ => rfl)
        (fun _ => .inl rfl)] at hcard
    rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;>
      simp only [DrawnDiagram.rung, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hu _, h,
        Fin.sum_univ_eight] at hcard <;>
      revert hcard <;> fin_cases k <;>
      first
        | exact absurd hk (by decide)
        | (intro hcard
           first
             | exact ⟨c, h, .inl rfl⟩
             | exact ⟨c, h, .inr rfl⟩
             | (exfalso; simp [ladderTarget, ladderSource, ladderLabel] at hcard))
  · simp only [not_exists, not_and] at hin
    exfalso
    rw [(D.endWeight_outside r (g := fun n => min n 1) rfl hin).1,
      (D.endWeight_outside r (g := fun n => min n 1) rfl hin).2] at hcard
    have hle : ∀ (f : Fin D.numEdges → ℝ × ℝ), (∀ a b, f a = p → f b = p → a = b) →
        (∑ e, if f e = p then min (D.colour e) 1 else 0) ≤ 1 := by
      intro f hf
      simp only [hu _, min_self]
      rw [← Finset.card_filter]
      exact Finset.card_le_one.2 fun a ha b hb =>
        hf a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have h₁ := hle D.head fun a b ha hb => by
      obtain ⟨q, hq, -⟩ := D.existsUnique_next a
      exact (D.existsUnique_prev q).unique hq.symm ((hb.trans ha.symm).trans hq.symm)
    have h₂ := hle D.tail fun a b ha hb => by
      obtain ⟨q, hq, -⟩ := D.existsUnique_prev a
      exact (D.existsUnique_next q).unique hq.symm ((hb.trans ha.symm).trans hq.symm)
    omega

/-- Plain points are no vertices. -/
theorem not_isVertex_of_mem_plainSupport (hu : D.IsUncoloured) {z : ℝ × ℝ}
    (hz : z ∈ plainSupport D) : ¬ (D.resolution r).IsVertex z := by
  intro hv
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
  obtain ⟨c, k, hk, rfl⟩ : ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ z = D.node c k := by
    obtain ⟨c, -, h | h⟩ := exists_node_of_isVertex hu hv
    exacts [⟨c, 4, le_rfl, h⟩, ⟨c, 7, by decide, h⟩]
  obtain ⟨f, -, hf⟩ := exists_end_of_mem_corners
    (D.quad_edge c e (Ne.symm (he c).1) (Ne.symm (he c).2) ⟨D.node_mem_hull c k, hze⟩).1
  exact hf.elim (D.inner_ne_end c hk f).1 (D.inner_ne_end c hk f).2

end FloerLinks.TraceMatching
