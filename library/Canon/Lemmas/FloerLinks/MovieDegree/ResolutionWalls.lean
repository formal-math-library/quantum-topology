/-
Lemmas only: the resolutions of an uncoloured diagram outside a disc without crossings.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.QuadInterior
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FloerLinks.MovieDegree.WebDegree

/-!
# Resolutions outside a disc

In a resolution of an uncoloured diagram whose crossings are outside a disc, the thick segments are
off the disc and apart.  The thin segments outside the disc count like the segments of the diagram:
each crossing has four inner nodes and six thin pieces in place of two strands.

## Main results

* `FoamCat.hasSeparateThick_resolution`: the thick segments.
* `FoamCat.exists_outerEdge_of_mem`: a contact with the disc is one of the diagram.
* `FoamCat.wallCount_eq`: the count.
* `FoamCat.degree_eq_of_isRealizedBy`: the degree of a foam that is a flat piece in the disc.
-/

open GlFoam hiding Space
open GlFoam.Triangulation Set AlgebraicTopology HandleCalculus FloerLinks.Trace

noncomputable section

namespace FoamCat

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- The labels of an uncoloured ladder, piece by piece. -/
theorem exists_ladder_labels (hcol : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) :
    ∃ s, s ≤ 1 ∧ ∀ i : Fin 8,
      D.pieceThickness r (.inr (c, i)) = ![1, 1, 1 + s, 1 - s, s, 1 + s - 1, 1, 1] i :=
  ⟨r c, by simpa [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hcol _] using
    Nat.lt_succ_iff.1 (r c).isLt, fun i => pieceThickness_ladder hcol r c i⟩

/-- A segment of the diagram in a resolution has thickness one. -/
theorem pieceThickness_segment (hcol : D.IsUncoloured) (r : D.State) {e : Fin D.numEdges}
    (he : D.IsPlain e) : D.pieceThickness r (.inl e) = 1 := by
  simp [DrawnDiagram.pieceThickness, he, hcol e]

/-- Every piece that is present is a segment of the resolution. -/
theorem exists_pieceAt_eq (r : D.State) {x : D.Piece} (h : D.pieceThickness r x ≠ 0) :
    ∃ i : Fin (D.resolution r).numEdges, D.pieceAt r i = x := by
  have hmem : D.pieceNumber x ∈ D.present r :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (D.present r) rfl] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, (congrArg D.pieceNumber.symm hi).trans (D.pieceNumber.symm_apply_apply x)⟩

/-- The segment through a corner in a resolution. -/
theorem exists_piece_at_node (hcol : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings)
    (k : Fin 8) : ∃ j : Fin 8, D.pieceThickness r (.inr (c, j)) = 1 ∧
      (ladderSource j = k ∨ ladderTarget j = k) := by
  obtain ⟨s, -, hs⟩ := exists_ladder_labels hcol r c
  refine ⟨![0, 1, 6, 7, 0, 1, 6, 7] k, ?_, by revert k; decide⟩
  rw [hs]
  fin_cases k <;> rfl

/-- The two strands and the corners. -/
theorem exists_strand_of_corner (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    ∃ g, (g = D.leftStrand c ∨ g = D.rightStrand c) ∧
      (D.node c k = D.tail g ∨ D.node c k = D.head g) := by
  fin_cases k
  · exact ⟨_, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨_, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨_, Or.inr rfl, Or.inr rfl⟩
  all_goals exact absurd hk (by decide)

/-- Every piece of a ladder has an inner node at an end. -/
theorem inner_end (i : Fin 8) : 4 ≤ ladderSource i ∨ 4 ≤ ladderTarget i := by
  revert i
  decide

variable (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
  (hcorn : ∀ c : Fin D.numCrossings, convexHull ℝ (corners D c) ∩ interior U = ∅)
include hU hne hcorn

/-- The inner nodes are off the disc. -/
theorem node_notMem (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) : D.node c k ∉ U :=
  notMem_of_mem_interior hU.convex hne (hcorn c) (node_mem_interior c hk)

/-- The points inside a piece of a ladder are off the disc. -/
theorem openSegment_piece_notMem (c : Fin D.numCrossings) (i : Fin 8) {p : ℝ × ℝ}
    (hp : p ∈ openSegment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i))) : p ∉ U := by
  refine notMem_of_mem_interior hU.convex hne (hcorn c) ?_
  have hmem : ∀ k, D.node c k ∈ convexHull ℝ (corners D c) := fun k => D.node_mem_hull c k
  have hc : Convex ℝ (convexHull ℝ (corners D c)) := convex_convexHull ℝ _
  rcases inner_end i with h | h
  · exact hc.openSegment_interior_self_subset_interior (node_mem_interior c h) (hmem _) hp
  · rw [openSegment_symm] at hp
    exact hc.openSegment_interior_self_subset_interior (node_mem_interior c h) (hmem _) hp

/-- The points inside a strand are off the disc. -/
theorem openSegment_strand_notMem (c : Fin D.numCrossings) {g : Fin D.numEdges}
    (hg : g = D.leftStrand c ∨ g = D.rightStrand c) {p : ℝ × ℝ}
    (hp : p ∈ openSegment ℝ (D.tail g) (D.head g)) : p ∉ U :=
  notMem_of_mem_interior hU.convex hne (hcorn c) (mem_interior_of_strand c hg hp)

/-- A strand is not in the disc. -/
theorem not_inDisc_strand (c : Fin D.numCrossings) {g : Fin D.numEdges}
    (hg : g = D.leftStrand c ∨ g = D.rightStrand c) : ¬InDisc D U g := fun h => by
  have hmid : AffineMap.lineMap (D.tail g) (D.head g) (1 / 2 : ℝ) ∈
      openSegment ℝ (D.tail g) (D.head g) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, rfl⟩
  exact openSegment_strand_notMem hU hne hcorn c hg hmid
    (hU.convex.segment_subset h.1 h.2 (openSegment_subset_segment ℝ _ _ hmid))

/-- The thick segments are off the disc and apart, with thin segments at their ends. -/
theorem hasSeparateThick_resolution (hcol : D.IsUncoloured) (r : D.State) :
    HasSeparateThick (D.resolution r) U := by
  have hthick : ∀ e, (D.resolution r).thickness e = 2 → ∃ c, D.pieceAt r e = .inr (c, 2) := by
    intro e he
    replace he : D.pieceThickness r (D.pieceAt r e) = 2 := he
    rcases h : D.pieceAt r e with g | ⟨c, i⟩ <;> rw [h] at he
    · have := pieceThickness_segment hcol r (D.isPlain_of_present r (by rw [he]; decide))
      omega
    · obtain ⟨s, hs, hlab⟩ := exists_ladder_labels hcol r c
      rw [hlab] at he
      fin_cases i <;> simp at he <;> first | omega | exact ⟨c, rfl⟩
  refine ⟨fun e he => ?_, fun e e' he he' hne' => ?_, fun e he p hp => ?_⟩
  · obtain ⟨c, hc⟩ := hthick e he
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨hp, hpU⟩
    change p ∈ segment ℝ (D.pieceTail (D.pieceAt r e)) (D.pieceHead (D.pieceAt r e)) at hp
    rw [hc, ← insert_endpoints_openSegment] at hp
    rcases hp with rfl | rfl | hp
    · exact node_notMem hU hne hcorn c (k := ladderSource 2) (by decide) hpU
    · exact node_notMem hU hne hcorn c (k := ladderTarget 2) (by decide) hpU
    · exact openSegment_piece_notMem hU hne hcorn c 2 hp hpU
  · obtain ⟨c, hc⟩ := hthick e he
    obtain ⟨c', hc'⟩ := hthick e' he'
    have hcc : c ≠ c' := by
      rintro rfl
      exact hne' (D.pieceAt_injective r (hc.trans hc'.symm))
    refine Set.disjoint_left.2 fun p hp hp' => hcc ?_
    simp only [DrawnDiagram.resolution, hc, hc', mem_insert_iff, mem_singleton_iff] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with h | h
    · exact (D.inner_inj (k := ladderSource 2) (k' := ladderSource 2) (by decide) h).1
    · exact (D.inner_inj (k := ladderSource 2) (k' := ladderTarget 2) (by decide) h).1
    · exact (D.inner_inj (k := ladderTarget 2) (k' := ladderSource 2) (by decide) h).1
    · exact (D.inner_inj (k := ladderTarget 2) (k' := ladderTarget 2) (by decide) h).1
  · obtain ⟨c, hc⟩ := hthick e he
    obtain ⟨k, rfl⟩ : ∃ k, D.node c k = p := by
      simp only [DrawnDiagram.resolution, hc, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      exacts [⟨ladderSource 2, rfl⟩, ⟨ladderTarget 2, rfl⟩]
    obtain ⟨j, hj, hjk⟩ := exists_piece_at_node hcol r c k
    obtain ⟨i, hi⟩ := exists_pieceAt_eq r (x := .inr (c, j)) (by rw [hj]; decide)
    refine ⟨i, (congrArg (D.pieceThickness r) hi).trans hj, ?_⟩
    show D.pieceTail (D.pieceAt r i) = _ ∨ D.pieceHead (D.pieceAt r i) = _
    rw [hi]
    exact hjk.imp (congrArg (D.node c)) (congrArg (D.node c))

/-- A point of the disc on an outer thin segment of a resolution is on an outer segment of the
diagram. -/
theorem exists_outerEdge_of_mem (r : D.State) {i : Fin (D.resolution r).numEdges}
    (hi : i ∈ thinOuter (D.resolution r) U) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ ((D.resolution r).tail i) ((D.resolution r).head i)) (hpU : p ∈ U) :
    ∃ g ∈ outerEdges D U, p ∈ segment ℝ (D.tail g) (D.head g) := by
  classical
  obtain ⟨-, hout⟩ := (Finset.mem_filter.1 hi).2
  change p ∈ segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) at hp
  change ¬(D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U) at hout
  rcases h : D.pieceAt r i with g | ⟨c, j⟩ <;> rw [h] at hp hout
  · exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hout⟩, hp⟩
  · obtain ⟨k, rfl⟩ : ∃ k, D.node c k = p := by
      rw [← insert_endpoints_openSegment] at hp
      rcases hp with rfl | rfl | hp
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩, absurd hpU (openSegment_piece_notMem hU hne hcorn c j hp)]
    have hk : k < 4 := lt_of_not_ge fun h => node_notMem hU hne hcorn c h hpU
    obtain ⟨g, hg, he⟩ := exists_strand_of_corner c hk
    refine ⟨g, Finset.mem_filter.2
      ⟨Finset.mem_univ _, not_inDisc_strand hU hne hcorn c hg⟩, ?_⟩
    rcases he with he | he <;> rw [he]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- Six thin pieces for two strands. -/
theorem card_thinOuter (hcol : D.IsUncoloured) (r : D.State) :
    (thinOuter (D.resolution r) U).card = (outerEdges D U).card + 4 * D.numCrossings := by
  classical
  let F : D.Piece → ℕ := fun x =>
    if D.pieceThickness r x = 1 ∧ ¬(D.pieceTail x ∈ U ∧ D.pieceHead x ∈ U) then 1 else 0
  let G : Fin D.numEdges → ℕ := fun g => if ¬InDisc D U g then 1 else 0
  have h1 : (thinOuter (D.resolution r) U).card = ∑ i, F (D.pieceAt r i) := by
    rw [thinOuter, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => rfl
  have h2 : (outerEdges D U).card = ∑ g, G g := by
    rw [outerEdges, Finset.card_filter]
  rw [h1, D.sum_pieceAt r F, Fintype.sum_sum_type, h2, D.sum_strands G, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : D.IsPlain g
    · simp [F, G, InDisc, hg, pieceThickness_segment hcol r hg, DrawnDiagram.pieceTail,
        DrawnDiagram.pieceHead]
    · simp [DrawnDiagram.pieceThickness, hg]
  · have hG : ∀ c g, (g = D.leftStrand c ∨ g = D.rightStrand c) → G g = 1 := fun c g hg =>
      if_pos (not_inDisc_strand hU hne hcorn c hg)
    have h6 : ∀ c, ∑ j, (if D.pieceThickness r (.inr (c, j)) ≠ 0 then F (.inr (c, j)) else 0) =
        6 := by
      intro c
      obtain ⟨s, hs, hlab⟩ := exists_ladder_labels hcol r c
      have hout : ∀ j, D.pieceTail (.inr (c, j)) ∈ U → D.pieceHead (.inr (c, j)) ∉ U :=
        fun j h h' => (inner_end j).elim (node_notMem hU hne hcorn c · h)
          (node_notMem hU hne hcorn c · h')
      have hF : ∀ j, F (.inr (c, j)) = if D.pieceThickness r (.inr (c, j)) = 1 then 1 else 0 :=
        fun j => if_congr (and_iff_left fun h => hout j h.1 h.2) rfl rfl
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;>
        simp [hF, hlab, Fin.sum_univ_eight]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun c _ => h6 c,
      Finset.sum_congr rfl fun c _ => (congrArg₂ (· + ·) (hG c _ (Or.inl rfl))
        (hG c _ (Or.inr rfl)) : G (D.leftStrand c) + G (D.rightStrand c) = 1 + 1)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-- The contacts between the ends are those of the diagram. -/
theorem card_segmentTouches (hcol : D.IsUncoloured) (r : D.State) :
    (segmentTouches (D.resolution r) (thinOuter (D.resolution r) U) U).card =
      (touchedEdges D U).card := by
  classical
  let F : D.Piece → ℕ := fun x =>
    if (D.pieceThickness r x = 1 ∧ ¬(D.pieceTail x ∈ U ∧ D.pieceHead x ∈ U)) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (D.pieceTail x) (D.pieceHead x) s ∈ U then 1 else 0
  let G : Fin D.numEdges → ℕ := fun g =>
    if ¬InDisc D U g ∧ ∃ s ∈ Ioo (0 : ℝ) 1, segmentPoint D g s ∈ U then 1 else 0
  have h1 : (segmentTouches (D.resolution r) (thinOuter (D.resolution r) U) U).card =
      ∑ i, F (D.pieceAt r i) := by
    rw [segmentTouches, thinOuter, Finset.filter_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => rfl
  have h2 : (touchedEdges D U).card = ∑ g, G g := by
    rw [touchedEdges, outerEdges, Finset.filter_filter, Finset.card_filter]
  have hopen : ∀ {a b : ℝ × ℝ} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      AffineMap.lineMap a b s ∈ openSegment ℝ a b := fun hs => by
    rw [openSegment_eq_image_lineMap]
    exact ⟨_, hs, rfl⟩
  rw [h1, D.sum_pieceAt r F, Fintype.sum_sum_type, h2, D.sum_strands G]
  congr 1
  · refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : D.IsPlain g
    · simp [F, G, InDisc, segmentPoint, hg, pieceThickness_segment hcol r hg,
        DrawnDiagram.pieceTail, DrawnDiagram.pieceHead]
    · simp [DrawnDiagram.pieceThickness, hg]
  · have hF : ∀ x : Fin D.numCrossings × Fin 8, F (.inr x) = 0 := fun ⟨c, j⟩ =>
      if_neg fun ⟨_, s, hs, h⟩ => openSegment_piece_notMem hU hne hcorn c j (hopen hs) h
    have hG : ∀ c g, (g = D.leftStrand c ∨ g = D.rightStrand c) → G g = 0 := fun c g hg =>
      if_neg fun ⟨_, s, hs, h⟩ => openSegment_strand_notMem hU hne hcorn c hg (hopen hs) h
    simp [hF, hG _ _ (Or.inl rfl), hG _ _ (Or.inr rfl)]

/-- The inner nodes are the ends that the resolution adds. -/
theorem card_segmentEnds (hcol : D.IsUncoloured) (r : D.State) :
    (segmentEnds (D.resolution r) (thinOuter (D.resolution r) U) U).card =
      (endKnots D U).card + 4 * D.numCrossings := by
  classical
  set A := thinOuter (D.resolution r) U
  let inner : Finset (ℝ × ℝ) :=
    ((Finset.univ : Finset (Fin D.numCrossings)) ×ˢ Finset.univ.filter (4 ≤ · : Fin 8 → Prop)).image
      fun x => D.node x.1 x.2
  have hinner : inner.card = 4 * D.numCrossings := by
    rw [Finset.card_image_of_injOn, Finset.card_product,
      show (Finset.univ.filter (4 ≤ · : Fin 8 → Prop)).card = 4 by decide, Finset.card_univ,
      Fintype.card_fin, mul_comm]
    rintro ⟨c, k⟩ hx ⟨c', k'⟩ - h
    obtain ⟨-, hk⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hx).2
    obtain ⟨rfl, rfl⟩ := D.inner_inj hk h
    rfl
  have hknot : ∀ {q : ℝ × ℝ}, q ∈ endKnots D U ↔
      q ∉ U ∧ ∃ g, ¬InDisc D U g ∧ (q = D.tail g ∨ q = D.head g) := fun {q} => by
    simp only [endKnots, outerEdges, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hq⟩ => ⟨hq, h.elim (fun ⟨g, hg, e⟩ => ⟨g, hg, Or.inl e.symm⟩)
        (fun ⟨g, hg, e⟩ => ⟨g, hg, Or.inr e.symm⟩)⟩,
      fun ⟨hq, g, hg, e⟩ => ⟨e.imp (fun e => ⟨g, hg, e.symm⟩) (fun e => ⟨g, hg, e.symm⟩), hq⟩⟩
  have hdisj : Disjoint (endKnots D U) inner := by
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨-, g, -, he⟩ := hknot.1 hq
    obtain ⟨⟨c, k⟩, hck, rfl⟩ := Finset.mem_image.1 hq'
    have hk : 4 ≤ k := (Finset.mem_filter.1 (Finset.mem_product.1 hck).2).2
    exact he.elim (D.inner_ne_end c hk g).1 (D.inner_ne_end c hk g).2
  have hends : ∀ {q : ℝ × ℝ}, q ∈ segmentEnds (D.resolution r) A U ↔
      q ∉ U ∧ ∃ i, i ∈ A ∧ (q = D.pieceTail (D.pieceAt r i) ∨ q = D.pieceHead (D.pieceAt r i)) :=
    fun {q} => by
    simp only [segmentEnds, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    exact ⟨fun ⟨h, hq⟩ => ⟨hq, h.elim (fun ⟨g, hg, e⟩ => ⟨g, hg, Or.inl e.symm⟩)
        (fun ⟨g, hg, e⟩ => ⟨g, hg, Or.inr e.symm⟩)⟩,
      fun ⟨hq, g, hg, e⟩ => ⟨e.imp (fun e => ⟨g, hg, e.symm⟩) (fun e => ⟨g, hg, e.symm⟩), hq⟩⟩
  have hnode : ∀ (c : Fin D.numCrossings) (k : Fin 8), D.node c k ∉ U →
      D.node c k ∈ segmentEnds (D.resolution r) A U := fun c k hk => by
    obtain ⟨j, hj, hjk⟩ := exists_piece_at_node hcol r c k
    obtain ⟨i, hi⟩ := exists_pieceAt_eq r (x := .inr (c, j)) (by rw [hj]; decide)
    refine hends.2 ⟨hk, i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (congrArg (D.pieceThickness r) hi).trans hj, fun h => ?_⟩, ?_⟩
    · change D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U at h
      rw [hi] at h
      rcases hjk with h' | h' <;> [exact hk (h' ▸ h.1); exact hk (h' ▸ h.2)]
    · rw [hi]
      exact hjk.imp (fun h => (congrArg (D.node c) h).symm) (fun h => (congrArg (D.node c) h).symm)
  have hset : segmentEnds (D.resolution r) A U = endKnots D U ∪ inner := by
    ext q
    rw [Finset.mem_union]
    constructor
    · intro hq
      obtain ⟨hqU, i, hiA, he⟩ := hends.1 hq
      obtain ⟨-, hout⟩ := (Finset.mem_filter.1 hiA).2
      change ¬(D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U) at hout
      rcases h : D.pieceAt r i with g | ⟨c, j⟩ <;> rw [h] at he hout
      · exact Or.inl (hknot.2 ⟨hqU, g, hout, he⟩)
      · obtain ⟨k, rfl⟩ : ∃ k, D.node c k = q := by
          rcases he with rfl | rfl <;> exact ⟨_, rfl⟩
        rcases lt_or_ge k 4 with hk | hk
        · obtain ⟨g, hg, he⟩ := exists_strand_of_corner c hk
          exact Or.inl (hknot.2 ⟨hqU, g, not_inDisc_strand hU hne hcorn c hg, he⟩)
        · exact Or.inr (Finset.mem_image.2 ⟨(c, k), Finset.mem_product.2
            ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩)
    · rintro (hq | hq)
      · obtain ⟨hqU, g, hg, he⟩ := hknot.1 hq
        by_cases hplain : D.IsPlain g
        · obtain ⟨i, hi⟩ := exists_pieceAt_eq r (x := .inl g)
            (by rw [pieceThickness_segment hcol r hplain]; decide)
          refine hends.2 ⟨hqU, i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (congrArg (D.pieceThickness r) hi).trans (pieceThickness_segment hcol r hplain),
            fun h => hg ?_⟩, by rw [hi]; exact he⟩
          change D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U at h
          rwa [hi] at h
        · simp only [D.isPlain_iff, not_forall, not_not] at hplain
          obtain ⟨x, rfl⟩ := hplain
          obtain ⟨c, k, rfl⟩ : ∃ c k, D.node c k = q := by
            rcases x with c | c <;> rcases he with rfl | rfl
            exacts [⟨c, 0, rfl⟩, ⟨c, 2, rfl⟩, ⟨c, 1, rfl⟩, ⟨c, 3, rfl⟩]
          exact hnode c k hqU
      · obtain ⟨⟨c, k⟩, hck, rfl⟩ := Finset.mem_image.1 hq
        exact hnode c k (node_notMem hU hne hcorn c
          (Finset.mem_filter.1 (Finset.mem_product.1 hck).2).2)
  rw [hset, Finset.card_union_of_disjoint hdisj, hinner]

/-- The thin outer segments of a resolution count like the outer segments of the diagram. -/
theorem wallCount_eq (hcol : D.IsUncoloured) (r : D.State) :
    ((segmentEnds (D.resolution r) (thinOuter (D.resolution r) U) U).card : ℤ) -
        (thinOuter (D.resolution r) U).card -
        (segmentTouches (D.resolution r) (thinOuter (D.resolution r) U) U).card =
      (endKnots D U).card - (outerEdges D U).card - (touchedEdges D U).card := by
  rw [card_segmentEnds hU hne hcorn hcol r, card_thinOuter hU hne hcorn hcol r,
    card_segmentTouches hU hne hcorn hcol r]
  push_cast
  ring

omit hU hne hcorn in
/-- The points of a piece are those of the triangles over the disc of a foam that realises it. -/
theorem LocalTerm.IsRealizedBy.support_eq {N : ℕ} {T : LocalTerm N} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) :
    T.support = ⋃ t, ⋃ (_ : ∀ i, (W.vertex t i).1 ∈ U), convexHull ℝ (range (W.vertex t)) := by
  rw [LocalTerm.support, h.1]
  refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset fun t ht => ?_)
  · rintro p ⟨t, r, ht, hp, -⟩
    refine subset_iUnion₂_of_subset t ht (convexHull_mono ?_)
    rw [hp]
    exact range_comp_subset_range (· + r) (W.vertex t)
  · exact subset_iUnion₂_of_subset (W.vertex t, W.thickness (W.toFoam.facet t))
      ⟨t, 0, ht, by simp, rfl⟩ subset_rfl

omit hU hne hcorn in
/-- A piece that some foam realises has an Euler characteristic. -/
theorem LocalTerm.IsRealizedBy.exists_hasFiniteEuler {N : ℕ} {T : LocalTerm N} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) :
    IsCompact T.support ∧ ∃ a, HasFiniteEuler T.support a := by
  classical
  have heq : T.support = ⋃ t ∈ Finset.univ.filter (fun t => ∀ i, (W.vertex t i).1 ∈ U),
      convexHull ℝ (range (W.vertex t)) := by
    rw [h.support_eq]
    simp
  have fT := (IsSpatial.of_isEmbedded W.embedded).hasFiniteEuler_trianglesFaces
    (Finset.univ.filter fun t => ∀ i, (W.vertex t i).1 ∈ U)
  rw [← heq] at fT
  exact ⟨h.support_eq ▸ isCompact_iUnion fun t => isCompact_iUnion fun _ =>
    (finite_range _).isCompact_convexHull ℝ, _, fT⟩

omit hU hne hcorn in
/-- The piece lies over the disc, between the heights zero and one. -/
theorem LocalTerm.IsRealizedBy.support_subset {N : ℕ} {T : LocalTerm N} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) (hU : Convex ℝ U) :
    T.support ⊆ U ×ˢ Icc (0 : ℝ) 1 := by
  rw [h.support_eq]
  refine iUnion₂_subset fun t ht => convexHull_min ?_ (hU.prod (convex_Icc 0 1))
  rintro _ ⟨i, rfl⟩
  exact ⟨ht i, W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)⟩

/-- **The degree of a foam that is a thin piece in a disc without crossings**, trivial outside. -/
theorem degree_eq_of_isRealizedBy (hUc : IsCompact U) (hcol : D.IsUncoloured)
    (hfit : ∀ g, InDisc D U g ∨ segment ℝ (D.tail g) (D.head g) ∩ interior U = ∅)
    {N : ℕ} {T : LocalTerm N} (hthin : ∀ p ∈ T.pieces, p.2 = 1) (r : D.State) {Γ' : PlaneWeb}
    {W : FoamBetween (D.resolution r) Γ'} (h : T.IsRealizedBy U W)
    (hover : ∀ g ∈ outerEdges D U, ∀ p ∈ segment ℝ (D.tail g) (D.head g), p ∈ U →
      ∀ t ∈ Icc (0 : ℝ) 1, (p, t) ∈ T.support)
    {a : ℤ} (fT : HasFiniteEuler T.support a) :
    W.toFoam.degree N = (1 - (N : ℤ)) * (a + (endKnots D U).card - (outerEdges D U).card -
      (touchedEdges D U).card) := by
  have hwalls : WallsOutside U W :=
    { strictConvex := hU
      compact := hUc
      fits := fun i => by
        show (D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U) ∨
          segment ℝ (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) ∩ interior U = ∅
        rcases D.pieceAt r i with g | ⟨c, j⟩
        · exact hfit g
        · exact Or.inr (subset_eq_empty (inter_subset_inter_left _
            ((convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _)))
            (hcorn c))
      le_two := fun i => by
        show D.pieceThickness r (D.pieceAt r i) ≤ 2
        rcases D.pieceAt r i with g | ⟨c, j⟩
        · by_cases hg : D.IsPlain g
          · simp [pieceThickness_segment hcol r hg]
          · simp [DrawnDiagram.pieceThickness, hg]
        · obtain ⟨s, hs, hlab⟩ := exists_ladder_labels hcol r c
          rw [hlab]
          fin_cases j <;> simp <;> omega
      thin := fun t ht => hthin (W.vertex t, W.thickness (W.toFoam.facet t)) (by
        rw [h.1]
        exact ⟨t, 0, ht, by simp, rfl⟩)
      walls := h.2.1
      covers := h.2.2.1 }
  have key := hwalls.degree_eq (hasSeparateThick_resolution hU hne hcorn hcol r) N h.support_eq
    (fun i hi p hp hpU t ht => by
      obtain ⟨g, hg, hpg⟩ := exists_outerEdge_of_mem hU hne hcorn r hi hp hpU
      exact hover g hg p hpg hpU t ht) fT
  rw [key]
  linear_combination (1 - (N : ℤ)) * wallCount_eq hU hne hcorn hcol r

end FoamCat

end
