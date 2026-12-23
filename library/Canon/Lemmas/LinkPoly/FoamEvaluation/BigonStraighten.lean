/-
An antiparallel bigon pulled straight, as a drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFrame

/-!
# The diagram of an antiparallel bigon pulled straight

The segments of the two strands at the bigon are replaced by six pieces of each of the two
ladders and the sides of the bigon, those round the bigon running backwards.  These segments
again form a drawn diagram, with the other crossings.

* `GlFoam.DrawnDiagram.IsAntiBigon.startName_bijective`: one segment leaves each point.
* `GlFoam.DrawnDiagram.IsAntiBigon.straightened`: the diagram.
* `GlFoam.DrawnDiagram.IsAntiBigon.straightening`: it is the bigon pulled straight.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- A corner on a piece of its ladder is an end of it. -/
theorem piece_end_of_corner (c : Fin D.numCrossings) (i : Fin 8) {z : ℝ × ℝ}
    (hz : z ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)))
    (hs : z ∈ segment ℝ (D.pieceTail (.inr (c, i))) (D.pieceHead (.inr (c, i)))) :
    z ∈ ({D.pieceTail (.inr (c, i)), D.pieceHead (.inr (c, i))} : Set (ℝ × ℝ)) := by
  obtain ⟨k, hk, rfl⟩ := D.exists_corner c hz
  exact ladder_corner (D.strands_cross c).1 (D.strands_cross c).2 hk hs

/-- A piece lies in the quadrilateral of its crossing. -/
theorem piece_subset_hull (c : Fin D.numCrossings) (i : Fin 8) :
    segment ℝ (D.pieceTail (.inr (c, i))) (D.pieceHead (.inr (c, i))) ⊆
      convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
        D.head (D.underEdge c)} : Set (ℝ × ℝ)) :=
  (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _)

/-- A name for a point of a ladder: a corner is named by the segment that starts there. -/
noncomputable def nodeName (c : Fin D.numCrossings) :
    Fin 8 → Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 :=
  ![.inl (D.leftStrand c), .inl (D.rightStrand c), .inl (D.succEdge (D.leftStrand c)),
    .inl (D.succEdge (D.rightStrand c)), .inr (c, 4), .inr (c, 5), .inr (c, 6), .inr (c, 7)]

/-- The point with a name. -/
noncomputable def namedPoint : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → ℝ × ℝ :=
  Sum.elim D.tail fun y => D.node y.1 y.2

/-- The name is that of the point. -/
theorem namedPoint_nodeName (c : Fin D.numCrossings) (k : Fin 8) :
    D.namedPoint (D.nodeName c k) = D.node c k := by
  fin_cases k <;> first | rfl | (exact D.tail_succEdge _)

/-- An inner name. -/
theorem nodeName_inner (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) :
    D.nodeName c k = .inr (c, k) := by
  fin_cases k <;> first | rfl | (exact absurd hk (by decide))

namespace IsAntiBigon

/-- The inner pieces of a ladder that change direction. -/
def backIndices (l : Bool) : List (Fin 8) :=
  bigonExit l :: bigonEntry l :: bigonInner l true

/-- The end by which a piece starts in the straightened diagram. -/
def startIndex (l : Bool) (i : Fin 8) : Fin 8 :=
  if i ∈ backIndices l then ladderTarget i else ladderSource i

/-- The end by which it finishes. -/
def finishIndex (l : Bool) (i : Fin 8) : Fin 8 :=
  if i ∈ backIndices l then ladderSource i else ladderTarget i

/-- No two of the six pieces start at one point, and only those on the strand that comes in
start at corners. -/
theorem start_table : ∀ l : Bool, ∀ i : Fin 8, i ≠ 2 → i ≠ 3 →
    (startIndex l i < 4 → startIndex l i = (bif l then 1 else 0) ∨
      startIndex l i = (bif l then 3 else 2)) ∧
      ∀ j : Fin 8, j ≠ 2 → j ≠ 3 → startIndex l i = startIndex l j → i = j := by
  decide

/-- No two of the six pieces finish at one point, and only those on the strand that goes out
finish at corners. -/
theorem finish_table : ∀ l : Bool, ∀ i : Fin 8, i ≠ 2 → i ≠ 3 →
    (finishIndex l i < 4 → finishIndex l i = (bif l then 0 else 1) ∨
      finishIndex l i = (bif l then 2 else 3)) ∧
      ∀ j : Fin 8, j ≠ 2 → j ≠ 3 → finishIndex l i = finishIndex l j → i = j := by
  decide

variable {D} {A B : Fin D.numCrossings} {l : Bool}

/-- A segment of one of the two sides: the segment of the crossing, then the plain ones. -/
def OnSide (A B : Fin D.numCrossings) (l : Bool) (e : Fin D.numEdges) : Prop :=
  ∃ c, (c = A ∨ c = B) ∧ ∃ k, D.arcSegment ⟨(c, !l), k⟩ = e

/-- The plain segments of the sides. -/
theorem inl_mem_pieces_iff {thick : Bool} {e : Fin D.numEdges} :
    .inl e ∈ D.bigonPieces l thick A B ↔ ∃ c, (c = A ∨ c = B) ∧
      ∃ k : Fin (D.arcLength (c, !l)), D.succEdge^[k.val + 1] (D.strand (c, !l)) = e := by
  simp [bigonPieces, bigonSide, List.mem_append, List.mem_ofFn]

/-- The pieces of the ladders round the bigon. -/
theorem inr_mem_pieces_iff {c : Fin D.numCrossings} {i : Fin 8} :
    .inr (c, i) ∈ D.bigonPieces l true A B ↔ (c = A ∨ c = B) ∧ i ∈ backIndices l := by
  constructor
  · intro hm
    rcases mem_pieces hm with ⟨e, he, -⟩ | ⟨d, j, hd, hdc, hj⟩
    · exact absurd he Sum.inr_ne_inl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hd)
      exact ⟨hdc, hj⟩
  · rintro ⟨hc, hi⟩
    simp only [backIndices, List.mem_cons] at hi
    rcases hc with rfl | rfl <;> rcases hi with rfl | rfl | hi <;>
      simp [bigonPieces, bigonSide, *]

/-- A segment of a crossing is on no side of a bigon. -/
theorem inl_strand_not_mem {thick : Bool} (y : Fin D.numCrossings × Bool) :
    .inl (D.strand y) ∉ D.bigonPieces l thick A B := fun hm => by
  rcases mem_pieces hm with ⟨e, he, hp⟩ | ⟨d, i, he, -⟩
  · exact D.not_isPlain_strand y (Sum.inl_injective he ▸ hp)
  · exact Sum.inl_ne_inr he

/-- The segments of a side are the segment of its first crossing and the plain ones. -/
theorem onSide_iff {e : Fin D.numEdges} :
    OnSide A B l e ↔ .inl e ∈ D.bigonPieces l true A B ∨
      ∃ c, (c = A ∨ c = B) ∧ D.strand (c, !l) = e := by
  rw [inl_mem_pieces_iff]
  constructor
  · rintro ⟨c, hc, ⟨k, hk⟩, rfl⟩
    rcases k with _ | k
    · exact .inr ⟨c, hc, rfl⟩
    · exact .inl ⟨c, hc, ⟨k, by omega⟩, rfl⟩
  · rintro (⟨c, hc, k, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨c, hc, ⟨k.val + 1, by omega⟩, rfl⟩
    · exact ⟨c, hc, 0, rfl⟩

/-- The strand that goes out is on no side. -/
theorem not_onSide_strand (c : Fin D.numCrossings) : ¬ OnSide A B l (D.strand (c, l)) :=
    fun ho => by
  rcases onSide_iff.1 ho with hm | ⟨d, -, hd⟩
  · exact inl_strand_not_mem _ hm
  · have := congrArg Prod.snd (D.strand_injective hd)
    simp at this

/-- The pieces of the straightened diagram. -/
def IsKept (A B : Fin D.numCrossings) : D.Piece → Prop :=
  Sum.elim (fun e => ∀ c b, c = A ∨ c = B → e ≠ D.strand (c, b))
    fun y => (y.1 = A ∨ y.1 = B) ∧ y.2 ≠ 2 ∧ y.2 ≠ 3

/-- The points of the straightened diagram, by name. -/
def IsVertexName (A B : Fin D.numCrossings) :
    Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → Prop :=
  Sum.elim (fun _ => True) fun y => (y.1 = A ∨ y.1 = B) ∧ 4 ≤ y.2

open Classical in
/-- Where a piece starts in the straightened diagram. -/
noncomputable def startName (A B : Fin D.numCrossings) (l : Bool) :
    D.Piece → Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 :=
  Sum.elim (fun e => .inl (if .inl e ∈ D.bigonPieces l true A B then D.succEdge e else e))
    fun y => D.nodeName y.1 (startIndex l y.2)

open Classical in
/-- Where a piece finishes in the straightened diagram. -/
noncomputable def finishName (A B : Fin D.numCrossings) (l : Bool) :
    D.Piece → Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 :=
  Sum.elim (fun e => .inl (if .inl e ∈ D.bigonPieces l true A B then e else D.succEdge e))
    fun y => D.nodeName y.1 (finishIndex l y.2)

/-- The ends have names of points of the diagram. -/
theorem isVertexName_nodeName {c : Fin D.numCrossings} (hc : c = A ∨ c = B) (k : Fin 8) :
    IsVertexName A B (D.nodeName c k) := by
  by_cases hk : 4 ≤ k
  · rw [D.nodeName_inner c hk]
    exact ⟨hc, hk⟩
  · fin_cases k <;> trivial

/-- The start of a piece is a point of the diagram. -/
theorem isVertexName_startName {x : D.Piece} (hx : IsKept A B x) :
    IsVertexName A B (startName A B l x) := by
  rcases x with e | ⟨c, i⟩
  exacts [trivial, isVertexName_nodeName hx.1 _]

/-- The finish of a piece is a point of the diagram. -/
theorem isVertexName_finishName {x : D.Piece} (hx : IsKept A B x) :
    IsVertexName A B (finishName A B l x) := by
  rcases x with e | ⟨c, i⟩
  exacts [trivial, isVertexName_nodeName hx.1 _]

variable (h : D.IsAntiBigon A B l)
include h

/-- After a segment of a side come a segment of it or the strand that goes out. -/
theorem onSide_iff_succEdge {e : Fin D.numEdges} :
    OnSide A B l e ↔ .inl (D.succEdge e) ∈ D.bigonPieces l true A B ∨
      ∃ c, (c = A ∨ c = B) ∧ D.strand (c, l) = D.succEdge e := by
  constructor
  · rintro ⟨c, hc, k, rfl⟩
    rw [D.succEdge_arcSegment]
    split_ifs with hk
    · exact .inl (inl_mem_pieces_iff.2 ⟨c, hc, ⟨k.val, hk⟩, rfl⟩)
    · rcases hc with rfl | rfl
      · exact .inr ⟨B, .inr rfl, by rw [h.arc_negative]⟩
      · exact .inr ⟨A, .inl rfl, by rw [h.arc_positive]⟩
  · rintro (hm | ⟨c, hc, hs⟩)
    · obtain ⟨c, hc, k, hk⟩ := inl_mem_pieces_iff.1 hm
      rw [Function.iterate_succ_apply'] at hk
      exact ⟨c, hc, ⟨k.val, by omega⟩, D.succEdge.injective hk⟩
    · obtain ⟨d, hd, hend⟩ : ∃ d, (d = A ∨ d = B) ∧ D.arcEnd (d, !l) = (c, l) := by
        rcases hc with rfl | rfl
        exacts [⟨B, .inr rfl, h.arc_positive⟩, ⟨A, .inl rfl, h.arc_negative⟩]
      refine ⟨d, hd, ⟨D.arcLength (d, !l), by omega⟩, D.succEdge.injective ?_⟩
      rw [← hs, ← hend, D.strand_arcEnd]
      exact (Function.iterate_succ_apply' _ _ _).symm

/-- A segment after a side is neither the strand that comes in nor plain outside the sides. -/
theorem succEdge_ne_of_onSide {e f : Fin D.numEdges} (he : OnSide A B l e)
    (hf : .inl f ∉ D.bigonPieces l true A B)
    (hf' : ∀ c, (c = A ∨ c = B) → f ≠ D.strand (c, l)) : D.succEdge e ≠ f := by
  intro hef
  rcases h.onSide_iff_succEdge.1 he with hm | ⟨c, hc, hs⟩
  · exact hf (hef ▸ hm)
  · exact hf' c hc (hef ▸ hs.symm)

omit h in
/-- The names of the corners at which the straightened strands begin. -/
theorem nodeName_start {c : Fin D.numCrossings} {i : Fin 8} (hi : i ≠ 2 ∧ i ≠ 3)
    {f : Fin D.numEdges} (hf : D.nodeName c (startIndex l i) = .inl f) :
    f = D.strand (c, !l) ∨ f = D.succEdge (D.strand (c, !l)) := by
  have hk : startIndex l i < 4 := by
    by_contra hk
    rw [D.nodeName_inner c (not_lt.1 hk)] at hf
    exact Sum.inr_ne_inl hf
  rcases (start_table l i hi.1 hi.2).1 hk with he | he <;> rw [he] at hf <;> cases l <;>
    simp [nodeName, strand] at hf ⊢ <;> simp [← hf]

omit h in
/-- The names of the corners at which they end. -/
theorem nodeName_finish {c : Fin D.numCrossings} {i : Fin 8} (hi : i ≠ 2 ∧ i ≠ 3)
    {f : Fin D.numEdges} (hf : D.nodeName c (finishIndex l i) = .inl f) :
    f = D.strand (c, l) ∨ f = D.succEdge (D.strand (c, l)) := by
  have hk : finishIndex l i < 4 := by
    by_contra hk
    rw [D.nodeName_inner c (not_lt.1 hk)] at hf
    exact Sum.inr_ne_inl hf
  rcases (finish_table l i hi.1 hi.2).1 hk with he | he <;> rw [he] at hf <;> cases l <;>
    simp [nodeName, strand] at hf ⊢ <;> simp [← hf]

/-- A segment and a piece start at different points. -/
theorem startName_inl_ne_inr {e : Fin D.numEdges} (he : IsKept A B (.inl e))
    {c : Fin D.numCrossings} {i : Fin 8} (hx : IsKept A B (.inr (c, i))) :
    startName A B l (.inl e) ≠ startName A B l (.inr (c, i)) := by
  intro hs
  obtain ⟨hc, hi⟩ := hx
  have hside : OnSide A B l (D.strand (c, !l)) := onSide_iff.2 (.inr ⟨c, hc, rfl⟩)
  simp only [startName, Sum.elim_inl, Sum.elim_inr] at hs
  rcases nodeName_start hi hs.symm with hf | hf <;> revert hf <;> split_ifs with hm <;> intro hf
  · refine h.succEdge_ne_of_onSide (onSide_iff.2 (.inl hm)) (inl_strand_not_mem _)
      (fun d _ hd => ?_) hf
    simpa using congrArg Prod.snd (D.strand_injective hd)
  · exact he c _ hc hf
  · exact inl_strand_not_mem _ (D.succEdge.injective hf ▸ hm)
  · exact h.succEdge_ne_of_onSide hside hm (fun d hd => he d l hd) hf.symm

/-- A segment and a piece finish at different points. -/
theorem finishName_inl_ne_inr {e : Fin D.numEdges} (he : IsKept A B (.inl e))
    {c : Fin D.numCrossings} {i : Fin 8} (hx : IsKept A B (.inr (c, i))) :
    finishName A B l (.inl e) ≠ finishName A B l (.inr (c, i)) := by
  intro hs
  obtain ⟨hc, hi⟩ := hx
  simp only [finishName, Sum.elim_inl, Sum.elim_inr] at hs
  rcases nodeName_finish hi hs.symm with hf | hf <;> revert hf <;> split_ifs with hm <;> intro hf
  · exact inl_strand_not_mem _ (hf ▸ hm)
  · rcases onSide_iff.1 (h.onSide_iff_succEdge.2 (.inr ⟨c, hc, hf.symm⟩)) with hm' | ⟨d, hd, hs⟩
    · exact hm hm'
    · exact he d _ hd hs.symm
  · exact not_onSide_strand c (h.onSide_iff_succEdge.2 (.inl (hf ▸ hm)))
  · exact he c l hc (D.succEdge.injective hf)

/-- No two pieces start at one point. -/
theorem startName_injective :
    Set.InjOn (startName A B l) {x : D.Piece | IsKept A B x} := by
  rintro (e | ⟨c, i⟩) hx (e' | ⟨c', i'⟩) hy hxy
  · simp only [startName, Sum.elim_inl, Sum.inl.injEq] at hxy
    revert hxy
    split_ifs with hm hm' hm' <;> intro hxy
    · rw [D.succEdge.injective hxy]
    · exact absurd hxy (h.succEdge_ne_of_onSide (onSide_iff.2 (.inl hm)) hm'
        fun d hd => hy d l hd)
    · exact absurd hxy.symm (h.succEdge_ne_of_onSide (onSide_iff.2 (.inl hm')) hm
        fun d hd => hx d l hd)
    · rw [hxy]
  · exact absurd hxy (h.startName_inl_ne_inr hx hy)
  · exact absurd hxy.symm (h.startName_inl_ne_inr hy hx)
  · obtain ⟨hc, hi⟩ := hx
    obtain ⟨hc', hi'⟩ := hy
    simp only [startName, Sum.elim_inr] at hxy
    suffices hcc : c = c' by
      subst hcc
      have hs : startIndex l i = startIndex l i' := D.node_injective c <| by
        rw [← D.namedPoint_nodeName, hxy, D.namedPoint_nodeName]
      rw [(start_table l i hi.1 hi.2).2 i' hi'.1 hi'.2 hs]
    rcases hN : D.nodeName c (startIndex l i) with f | y
    · have hside : ∀ {d}, (d = A ∨ d = B) → OnSide A B l (D.strand (d, !l)) := fun hd =>
        onSide_iff.2 (.inr ⟨_, hd, rfl⟩)
      have hne : ∀ {d d'}, (d = A ∨ d = B) →
          D.succEdge (D.strand (d, !l)) ≠ D.strand (d', !l) := fun {d d'} hd =>
        h.succEdge_ne_of_onSide (hside hd) (inl_strand_not_mem _) fun d _ hd' => by
          simpa using congrArg Prod.snd (D.strand_injective hd')
      rcases nodeName_start hi hN with rfl | rfl <;>
        rcases nodeName_start hi' (hxy.symm.trans hN) with hf | hf
      · exact congrArg Prod.fst (D.strand_injective hf)
      · exact absurd hf.symm (hne hc')
      · exact absurd hf (hne hc)
      · exact congrArg Prod.fst (D.strand_injective (D.succEdge.injective hf))
    · have key : ∀ (d : Fin D.numCrossings) (k : Fin 8), D.nodeName d k = .inr y → d = y.1 := by
        intro d k hk
        by_cases hk4 : 4 ≤ k
        · rw [D.nodeName_inner d hk4] at hk
          exact congrArg Prod.fst (Sum.inr_injective hk)
        · fin_cases k <;> simp [nodeName] at hk hk4
      rw [key c _ hN, key c' _ (hxy.symm.trans hN)]

/-- No two pieces finish at one point. -/
theorem finishName_injective :
    Set.InjOn (finishName A B l) {x : D.Piece | IsKept A B x} := by
  rintro (e | ⟨c, i⟩) hx (e' | ⟨c', i'⟩) hy hxy
  · simp only [finishName, Sum.elim_inl, Sum.inl.injEq] at hxy
    have key : ∀ {a b : Fin D.numEdges}, IsKept A B (.inl b) →
        .inl a ∈ D.bigonPieces l true A B → .inl b ∉ D.bigonPieces l true A B →
          a ≠ D.succEdge b := by
      intro a b hb ha hb' hab
      rcases onSide_iff.1 (h.onSide_iff_succEdge.2 (.inl (hab ▸ ha))) with hm | ⟨d, hd, hs⟩
      · exact hb' hm
      · exact hb d _ hd hs.symm
    revert hxy
    split_ifs with hm hm' hm' <;> intro hxy
    · rw [hxy]
    · exact absurd hxy (key hy hm hm')
    · exact absurd hxy.symm (key hx hm' hm)
    · rw [D.succEdge.injective hxy]
  · exact absurd hxy (h.finishName_inl_ne_inr hx hy)
  · exact absurd hxy.symm (h.finishName_inl_ne_inr hy hx)
  · obtain ⟨hc, hi⟩ := hx
    obtain ⟨hc', hi'⟩ := hy
    simp only [finishName, Sum.elim_inr] at hxy
    suffices hcc : c = c' by
      subst hcc
      have hs : finishIndex l i = finishIndex l i' := D.node_injective c <| by
        rw [← D.namedPoint_nodeName, hxy, D.namedPoint_nodeName]
      rw [(finish_table l i hi.1 hi.2).2 i' hi'.1 hi'.2 hs]
    rcases hN : D.nodeName c (finishIndex l i) with f | y
    · have hne : ∀ {d d'}, (d' = A ∨ d' = B) →
          D.succEdge (D.strand (d, l)) ≠ D.strand (d', l) := fun {d d'} hd' he =>
        not_onSide_strand d (h.onSide_iff_succEdge.2 (.inr ⟨d', hd', he.symm⟩))
      rcases nodeName_finish hi hN with rfl | rfl <;>
        rcases nodeName_finish hi' (hxy.symm.trans hN) with hf | hf
      · exact congrArg Prod.fst (D.strand_injective hf)
      · exact absurd hf.symm (hne hc)
      · exact absurd hf (hne hc')
      · exact congrArg Prod.fst (D.strand_injective (D.succEdge.injective hf))
    · have key : ∀ (d : Fin D.numCrossings) (k : Fin 8), D.nodeName d k = .inr y → d = y.1 := by
        intro d k hk
        by_cases hk4 : 4 ≤ k
        · rw [D.nodeName_inner d hk4] at hk
          exact congrArg Prod.fst (Sum.inr_injective hk)
        · fin_cases k <;> simp [nodeName] at hk hk4
      rw [key c _ hN, key c' _ (hxy.symm.trans hN)]

open Classical in
omit h in
/-- There are at least as many pieces as points. -/
theorem card_vertexName_le :
    Fintype.card {n // IsVertexName A B n} ≤ Fintype.card {x : D.Piece // IsKept A B x} := by
  let g : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → D.Piece :=
    Sum.elim (fun e => if he : ∃ c b, (c = A ∨ c = B) ∧ D.strand (c, b) = e then
      .inr (he.choose, bif he.choose_spec.choose then 0 else 1) else .inl e) .inr
  have hmap : ∀ n, IsVertexName A B n → IsKept A B (g n) := by
    rintro (e | ⟨c, k⟩) hn
    · simp only [g, Sum.elim_inl]
      split_ifs with he
      · refine ⟨he.choose_spec.choose_spec.1, ?_⟩
        show (bif he.choose_spec.choose then (0 : Fin 8) else 1) ≠ 2 ∧
          (bif he.choose_spec.choose then (0 : Fin 8) else 1) ≠ 3
        cases he.choose_spec.choose <;> simp
      · exact fun c b hc hs => he ⟨c, b, hc, hs.symm⟩
    · exact ⟨hn.1, fun h2 => absurd (h2 ▸ hn.2 : (4 : Fin 8) ≤ 2) (by decide),
        fun h3 => absurd (h3 ▸ hn.2 : (4 : Fin 8) ≤ 3) (by decide)⟩
  refine Fintype.card_le_of_injective (Subtype.map g hmap) ?_
  rintro ⟨n, hn⟩ ⟨n', hn'⟩ he
  replace he : g n = g n' := congrArg Subtype.val he
  refine Subtype.ext (?_ : n = n')
  have hlow : ∀ (b : Bool) (k : Fin 8), 4 ≤ k → (bif b then 0 else 1 : Fin 8) ≠ k := by decide
  rcases n with e | ⟨c, k⟩ <;> rcases n' with e' | ⟨c', k'⟩ <;>
    simp only [g, Sum.elim_inl, Sum.elim_inr] at he
  · split_ifs at he with h₁ h₂ h₂
    · obtain ⟨hc, hk⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
      simp only at hc hk
      have hb : h₁.choose_spec.choose = h₂.choose_spec.choose := by
        revert hk
        cases h₁.choose_spec.choose <;> cases h₂.choose_spec.choose <;> simp
      exact congrArg Sum.inl ((h₁.choose_spec.choose_spec.2.symm.trans
        (congrArg D.strand (Prod.ext hc hb))).trans h₂.choose_spec.choose_spec.2)
    · exact congrArg Sum.inl (Sum.inl_injective he)
  · split_ifs at he with h₁
    exact absurd (Prod.ext_iff.1 (Sum.inr_injective he)).2 (hlow _ k' hn'.2)
  · split_ifs at he with h₁
    exact absurd (Prod.ext_iff.1 (Sum.inr_injective he)).2.symm (hlow _ k hn.2)
  · exact he

open Classical in
/-- **One piece leaves each point.** -/
theorem startName_bijective :
    Function.Bijective fun x : {x : D.Piece // IsKept A B x} =>
      (⟨startName A B l x.1, isVertexName_startName x.2⟩ : {n // IsVertexName A B n}) := by
  have hinj : Function.Injective fun x : {x : D.Piece // IsKept A B x} =>
      (⟨startName A B l x.1, isVertexName_startName x.2⟩ : {n // IsVertexName A B n}) :=
    fun x y e => Subtype.ext (h.startName_injective x.2 y.2 (congrArg Subtype.val e))
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) card_vertexName_le⟩

open Classical in
/-- **One piece arrives at each point.** -/
theorem finishName_bijective :
    Function.Bijective fun x : {x : D.Piece // IsKept A B x} =>
      (⟨finishName A B l x.1, isVertexName_finishName x.2⟩ : {n // IsVertexName A B n}) := by
  have hinj : Function.Injective fun x : {x : D.Piece // IsKept A B x} =>
      (⟨finishName A B l x.1, isVertexName_finishName x.2⟩ : {n // IsVertexName A B n}) :=
    fun x y e => Subtype.ext (h.finishName_injective x.2 y.2 (congrArg Subtype.val e))
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) card_vertexName_le⟩

omit h in
/-- Different names are different points. -/
theorem namedPoint_injOn : Set.InjOn D.namedPoint {n | IsVertexName A B n} := by
  rintro (e | ⟨c, k⟩) hn (e' | ⟨c', k'⟩) hn' he
  · exact congrArg Sum.inl (D.tail_injective he)
  · exact absurd he.symm (D.inner_ne_end c' hn'.2 e).1
  · exact absurd he (D.inner_ne_end c hn.2 e').1
  · obtain ⟨rfl, rfl⟩ := D.inner_inj hn.2 he
    rfl

omit h in
/-- A segment has the ends of its piece. -/
theorem namedPoint_ends (x : D.Piece) :
    D.namedPoint (startName A B l x) = D.pieceTail x ∧
        D.namedPoint (finishName A B l x) = D.pieceHead x ∨
      D.namedPoint (startName A B l x) = D.pieceHead x ∧
        D.namedPoint (finishName A B l x) = D.pieceTail x := by
  rcases x with e | ⟨c, i⟩
  · simp only [startName, finishName, Sum.elim_inl]
    split_ifs
    exacts [.inr ⟨D.tail_succEdge e, rfl⟩, .inl ⟨rfl, D.tail_succEdge e⟩]
  · simp only [startName, finishName, Sum.elim_inr, namedPoint_nodeName, startIndex, finishIndex]
    split_ifs
    exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

omit h in
/-- It covers the same points. -/
theorem segment_namedPoint (x : D.Piece) :
    segment ℝ (D.namedPoint (startName A B l x)) (D.namedPoint (finishName A B l x)) =
        segment ℝ (D.pieceTail x) (D.pieceHead x) ∧
      ({D.namedPoint (startName A B l x), D.namedPoint (finishName A B l x)} : Set (ℝ × ℝ)) =
        {D.pieceTail x, D.pieceHead x} := by
  rcases namedPoint_ends (A := A) (B := B) (l := l) x with ⟨hs, hf⟩ | ⟨hs, hf⟩ <;> rw [hs, hf]
  · exact ⟨rfl, rfl⟩
  · exact ⟨segment_symm ℝ _ _, Set.pair_comm _ _⟩

omit h in
/-- A segment of another crossing keeps its direction. -/
theorem namedPoint_strand (d : Fin D.numCrossings × Bool) :
    D.namedPoint (startName A B l (.inl (D.strand d))) = D.tail (D.strand d) ∧
      D.namedPoint (finishName A B l (.inl (D.strand d))) = D.head (D.strand d) := by
  simp only [startName, finishName, Sum.elim_inl, if_neg (inl_strand_not_mem d)]
  exact ⟨rfl, D.tail_succEdge _⟩

omit h in
/-- The segments of a crossing other than the two. -/
theorem overEdge_eq_strand (d : Fin D.numCrossings) :
    (∃ b, D.overEdge d = D.strand (d, b)) ∧ ∃ b, D.underEdge d = D.strand (d, b) := by
  rcases D.strands d with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  exacts [⟨⟨true, hl.symm⟩, false, hr.symm⟩, ⟨⟨false, hr.symm⟩, true, hl.symm⟩]

omit h in
/-- They stay. -/
theorem isKept_strand {d : Fin D.numCrossings} (hd : ¬(d = A ∨ d = B)) (b : Bool) :
    IsKept A B (.inl (D.strand (d, b))) := fun c _ hc he => by
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (D.strand_injective he)
  exact hd hc

open Classical in
omit h in
/-- The pieces in their order. -/
noncomputable def keptAt (A B : Fin D.numCrossings) :
    Fin (Fintype.card {x : D.Piece // IsKept A B x}) ≃ {x : D.Piece // IsKept A B x} :=
  (Fintype.equivFin _).symm

open Classical in
omit h in
/-- The other crossings in their order. -/
noncomputable def otherAt (A B : Fin D.numCrossings) :
    Fin (Fintype.card {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D.numCrossings))}) ≃
      {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D.numCrossings))} :=
  (Fintype.equivFin _).symm

omit h in
/-- The over segment of another crossing stays. -/
theorem isKept_overEdge (d : {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D.numCrossings))}) :
    IsKept A B (.inl (D.overEdge d.1)) := by
  obtain ⟨⟨b, hb⟩, -⟩ := overEdge_eq_strand d.1
  exact hb ▸ isKept_strand d.2 b

omit h in
/-- The under segment of another crossing stays. -/
theorem isKept_underEdge (d : {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D.numCrossings))}) :
    IsKept A B (.inl (D.underEdge d.1)) := by
  obtain ⟨-, b, hb⟩ := overEdge_eq_strand d.1
  exact hb ▸ isKept_strand d.2 b

omit h in
/-- The over segment keeps its ends. -/
theorem namedPoint_overEdge (d : Fin D.numCrossings) :
    D.namedPoint (startName A B l (.inl (D.overEdge d))) = D.tail (D.overEdge d) ∧
      D.namedPoint (finishName A B l (.inl (D.overEdge d))) = D.head (D.overEdge d) := by
  obtain ⟨⟨b, hb⟩, -⟩ := overEdge_eq_strand d
  rw [hb]
  exact namedPoint_strand _

omit h in
/-- The under segment keeps its ends. -/
theorem namedPoint_underEdge (d : Fin D.numCrossings) :
    D.namedPoint (startName A B l (.inl (D.underEdge d))) = D.tail (D.underEdge d) ∧
      D.namedPoint (finishName A B l (.inl (D.underEdge d))) = D.head (D.underEdge d) := by
  obtain ⟨-, b, hb⟩ := overEdge_eq_strand d
  rw [hb]
  exact namedPoint_strand _

omit h in
/-- Two pieces that form no crossing meet at most in common ends. -/
theorem kept_meet {x y : D.Piece} (hx : IsKept A B x) (hy : IsKept A B y) (hxy : x ≠ y)
    (hcr : ∀ d, d ≠ A → d ≠ B →
      ¬(.inl (D.overEdge d) = x ∧ .inl (D.underEdge d) = y) ∧
        ¬(.inl (D.overEdge d) = y ∧ .inl (D.underEdge d) = x)) :
    segment ℝ (D.pieceTail x) (D.pieceHead x) ∩ segment ℝ (D.pieceTail y) (D.pieceHead y) ⊆
      ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) ∩ {D.pieceTail y, D.pieceHead y} := by
  have hedge : ∀ {e : Fin D.numEdges}, IsKept A B (.inl e) → ∀ {c}, (c = A ∨ c = B) →
      e ≠ D.overEdge c ∧ e ≠ D.underEdge c := fun {e} he c hc => by
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := overEdge_eq_strand c
    exact ⟨hb ▸ he c b hc, hb' ▸ he c b' hc⟩
  rcases x with e | ⟨c, i⟩ <;> rcases y with e' | ⟨c', i'⟩
  · refine D.meet e e' (by simpa using hxy) fun d => ?_
    by_cases hd : d = A ∨ d = B
    · exact ⟨fun h => (hedge hx hd).1 h.1.symm, fun h => (hedge hy hd).1 h.1.symm⟩
    · simpa using hcr d (fun h => hd (.inl h)) fun h => hd (.inr h)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := D.quad_edge c' e (hedge hx hy.1).1 (hedge hx hy.1).2
      ⟨D.piece_subset_hull c' i' hz', hz⟩
    exact ⟨h2, D.piece_end_of_corner c' i' h1 hz'⟩
  · rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := D.quad_edge c e' (hedge hy hx.1).1 (hedge hy hx.1).2
      ⟨D.piece_subset_hull c i hz, hz'⟩
    exact ⟨D.piece_end_of_corner c i h1 hz, h2⟩
  · exact D.piece_meet_of_isPossible hxy (fun e he => absurd he Sum.inr_ne_inl)
      fun e he => absurd he Sum.inr_ne_inl

omit h in
/-- The quadrilateral of another crossing meets a piece at most in common ends. -/
theorem kept_quad {d : Fin D.numCrossings} (hd : ¬(d = A ∨ d = B)) {x : D.Piece}
    (hx : IsKept A B x) (h₁ : x ≠ .inl (D.overEdge d)) (h₂ : x ≠ .inl (D.underEdge d)) :
    convexHull ℝ ({D.tail (D.overEdge d), D.head (D.overEdge d), D.tail (D.underEdge d),
        D.head (D.underEdge d)} : Set (ℝ × ℝ)) ∩ segment ℝ (D.pieceTail x) (D.pieceHead x) ⊆
      ({D.tail (D.overEdge d), D.head (D.overEdge d), D.tail (D.underEdge d),
        D.head (D.underEdge d)} : Set (ℝ × ℝ)) ∩ {D.pieceTail x, D.pieceHead x} := by
  rcases x with e | ⟨c, i⟩
  · exact D.quad_edge d e (by simpa using h₁) (by simpa using h₂)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := D.quad_quad d c (fun e => hd (e ▸ hx.1))
      ⟨hz, D.piece_subset_hull c i hz'⟩
    exact ⟨h1, D.piece_end_of_corner c i h2 hz'⟩

open Classical in
/-- **The bigon pulled straight.**  Its segments are the pieces kept, each directed from where
it starts to where it finishes, and its crossings are the other crossings. -/
noncomputable def straightened : DrawnDiagram where
  numEdges := Fintype.card {x : D.Piece // IsKept A B x}
  tail i := D.namedPoint (startName A B l (keptAt A B i).1)
  head i := D.namedPoint (finishName A B l (keptAt A B i).1)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head i := by
    rcases namedPoint_ends (A := A) (B := B) (l := l) (keptAt A B i).1 with ⟨hs, hf⟩ | ⟨hs, hf⟩ <;>
      rw [hs, hf]
    exacts [D.pieceTail_ne_pieceHead _, (D.pieceTail_ne_pieceHead _).symm]
  existsUnique_next i := by
    obtain ⟨x, hx⟩ := h.startName_bijective.2
      ⟨finishName A B l (keptAt A B i).1, isVertexName_finishName (keptAt A B i).2⟩
    replace hx : startName A B l x.1 = finishName A B l (keptAt A B i).1 := congrArg Subtype.val hx
    refine ⟨(keptAt A B).symm x, by simp [hx], fun j hj => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact h.startName_bijective.1 (Subtype.ext ((namedPoint_injOn
      (isVertexName_startName (keptAt A B j).2) (isVertexName_finishName (keptAt A B i).2) hj).trans
      hx.symm))
  existsUnique_prev i := by
    obtain ⟨x, hx⟩ := h.finishName_bijective.2
      ⟨startName A B l (keptAt A B i).1, isVertexName_startName (keptAt A B i).2⟩
    replace hx : finishName A B l x.1 = startName A B l (keptAt A B i).1 := congrArg Subtype.val hx
    refine ⟨(keptAt A B).symm x, by simp [hx], fun j hj => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact h.finishName_bijective.1 (Subtype.ext ((namedPoint_injOn
      (isVertexName_finishName (keptAt A B j).2) (isVertexName_startName (keptAt A B i).2) hj).trans
      hx.symm))
  colour_next _ _ _ := rfl
  numCrossings := Fintype.card {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D.numCrossings))}
  overEdge c := (keptAt A B).symm ⟨_, isKept_overEdge (otherAt A B c)⟩
  underEdge c := (keptAt A B).symm ⟨_, isKept_underEdge (otherAt A B c)⟩
  crossing_injective := by
    rintro (c | c) (c' | c') he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq,
        Sum.inl.injEq] at he
    · have := @D.crossing_injective (.inl (otherAt A B c).1) (.inl (otherAt A B c').1) he
      simpa [Subtype.val_inj] using this
    · exact absurd (@D.crossing_injective (.inl (otherAt A B c).1) (.inr (otherAt A B c').1) he)
        Sum.inl_ne_inr
    · exact absurd (@D.crossing_injective (.inr (otherAt A B c).1) (.inl (otherAt A B c').1) he)
        Sum.inr_ne_inl
    · have := @D.crossing_injective (.inr (otherAt A B c).1) (.inr (otherAt A B c').1) he
      simpa [Subtype.val_inj] using this
  crosses c := by
    simp only [Equiv.apply_symm_apply, namedPoint_overEdge, namedPoint_underEdge]
    exact D.crosses _
  meet i j hij hcr := by
    obtain ⟨hs, hp⟩ := segment_namedPoint (A := A) (B := B) (l := l) (keptAt A B i).1
    obtain ⟨hs', hp'⟩ := segment_namedPoint (A := A) (B := B) (l := l) (keptAt A B j).1
    simp only [hs, hp, hs', hp']
    refine kept_meet (keptAt A B i).2 (keptAt A B j).2
      (fun e => hij ((keptAt A B).injective (Subtype.ext e))) fun d hA hB => ?_
    have := hcr ((otherAt A B).symm ⟨d, fun h => h.elim hA hB⟩)
    simpa [Equiv.symm_apply_eq, Subtype.ext_iff] using this
  quad_edge c i h₁ h₂ := by
    obtain ⟨hs, hp⟩ := segment_namedPoint (A := A) (B := B) (l := l) (keptAt A B i).1
    simp only [Equiv.apply_symm_apply, namedPoint_overEdge, namedPoint_underEdge, hs, hp]
    refine kept_quad (otherAt A B c).2 (keptAt A B i).2 ?_ ?_
    · exact fun e => h₁ (by rw [Equiv.eq_symm_apply]; exact Subtype.ext e)
    · exact fun e => h₂ (by rw [Equiv.eq_symm_apply]; exact Subtype.ext e)
  quad_quad c c' hc := by
    simp only [Equiv.apply_symm_apply, namedPoint_overEdge, namedPoint_underEdge]
    exact D.quad_quad _ _ fun e => hc ((otherAt A B).injective (Subtype.ext e))

/-- Corresponding crossings have the same sign. -/
theorem isPositive_straightened (c : Fin h.straightened.numCrossings) :
    D.IsPositive (otherAt A B c).1 ↔ h.straightened.IsPositive c := by
  simp only [IsPositive, straightened, Equiv.apply_symm_apply, namedPoint_overEdge,
    namedPoint_underEdge]

/-- The segment of a crossing is that of the same crossing. -/
theorem keptAt_strand (y : Fin h.straightened.numCrossings × Bool) :
    (keptAt A B (h.straightened.strand y)).1 = .inl (D.strand ((otherAt A B y.1).1, y.2)) := by
  obtain ⟨c, b⟩ := y
  by_cases hc : h.straightened.IsPositive c <;>
    have hc' := hc <;> rw [← h.isPositive_straightened] at hc' <;> cases b <;>
    simp only [strand, leftStrand, rightStrand, hc, hc', cond, if_true, if_false] <;>
    exact congrArg Subtype.val ((keptAt A B).apply_symm_apply _)

/-- Corresponding crossings have the same ladder. -/
theorem node_straightened (c : Fin h.straightened.numCrossings) :
    h.straightened.node c = D.node (otherAt A B c).1 := by
  have key : ∀ b, h.straightened.tail (h.straightened.strand (c, b)) =
        D.tail (D.strand ((otherAt A B c).1, b)) ∧
      h.straightened.head (h.straightened.strand (c, b)) =
        D.head (D.strand ((otherAt A B c).1, b)) := fun b => by
    have hk := h.keptAt_strand (c, b)
    exact ⟨(congrArg (fun x => D.namedPoint (startName A B l x)) hk).trans (namedPoint_strand _).1,
      (congrArg (fun x => D.namedPoint (finishName A B l x)) hk).trans (namedPoint_strand _).2⟩
  show ladderNode (h.straightened.tail (h.straightened.strand (c, true)))
      (h.straightened.tail (h.straightened.strand (c, false)))
      (h.straightened.head (h.straightened.strand (c, true)))
      (h.straightened.head (h.straightened.strand (c, false))) = _
  simp only [(key true).1, (key true).2, (key false).1, (key false).2]
  rfl

/-- A segment is plain unless it is that of another crossing. -/
theorem isPlain_straightened_iff (i : Fin h.straightened.numEdges) :
    h.straightened.IsPlain i ↔ D.IsPossible (keptAt A B i).1 := by
  constructor
  · intro hi e he
    by_contra hp
    obtain ⟨⟨d, b⟩, rfl⟩ := D.not_isPlain_iff.1 hp
    have hd : ¬(d = A ∨ d = B) := fun hd => by
      have := (keptAt A B i).2
      rw [he] at this
      exact this d b hd rfl
    refine h.straightened.not_isPlain_strand ((otherAt A B).symm ⟨d, hd⟩, b) ?_
    convert hi
    refine (keptAt A B).injective (Subtype.ext ((h.keptAt_strand _).trans ?_))
    simp [he]
  · intro hp
    by_contra hi
    obtain ⟨y, rfl⟩ := h.straightened.not_isPlain_iff.1 hi
    exact D.not_isPlain_strand _ (hp _ (h.keptAt_strand y))

omit h in
/-- What a piece carries from `p` to `q`. -/
noncomputable def carried (p q : ℝ × ℝ) (t u : ℝ × ℝ) : ℤ :=
  (if t = p ∧ u = q then 1 else 0) - if t = q ∧ u = p then 1 else 0

omit h in
/-- With the ends exchanged it changes sign. -/
theorem carried_swap (p q t u : ℝ × ℝ) : carried p q u t = - carried p q t u := by
  simp only [carried, @and_comm (u = p), @and_comm (u = q)]
  ring

omit h in
/-- The thicknesses at a crossing of the bigon less twice the cycle. -/
theorem label_table : ∀ l : Bool, ∀ i : Fin 8,
    (ladderLabel 1 1 1 i : ℤ) - 2 * (if i ∈ backIndices l then 1 else 0) =
      if i = 2 ∨ i = 3 then 0 else if i ∈ backIndices l then -1 else 1 := by
  decide

open Classical in
/-- The turns round the bigon are carried by its pieces. -/
theorem polygonTurns_bigonLoop (p q : ℝ × ℝ) :
    polygonTurns (D.bigonLoop l true A B) p q =
      ∑ x, if x ∈ D.bigonPieces l true A B then carried p q (D.pieceTail x) (D.pieceHead x)
        else 0 := by
  have hnd : (D.bigonPieces l true A B).Nodup := List.Nodup.of_map _ (h.nodup_tails true)
  have hj : ∀ j, D.bigonLoop l true A B (j + 1) =
      D.pieceHead ((D.bigonPieces l true A B).get j) :=
    fun j => ((h.isPath_pieces true).head_get j).symm
  calc polygonTurns (D.bigonLoop l true A B) p q
      = ∑ j, carried p q (D.pieceTail ((D.bigonPieces l true A B).get j))
          (D.pieceHead ((D.bigonPieces l true A B).get j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hj]
        rfl
    _ = ∑ x ∈ (D.bigonPieces l true A B).toFinset,
          carried p q (D.pieceTail x) (D.pieceHead x) := by
        rw [List.sum_toFinset _ hnd, ← List.sum_ofFn]
        congr 1
        conv_rhs => rw [← List.ofFn_get (D.bigonPieces l true A B), List.map_ofFn]
        rfl
    _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

open Classical in
/-- **The flows of the straightened diagram.** -/
theorem netFlow_straightened (hD : ∀ e, D.colour e = 1) (r : h.straightened.State) (R : D.State)
    (hrR : ∀ d, (R (otherAt A B d).1 : ℕ) = r d) (hA : (R A : ℕ) = 1) (hB : (R B : ℕ) = 1)
    (p q : ℝ × ℝ) :
    (h.straightened.resolution r).netFlow p q = (D.resolution R).netFlow p q -
      2 * polygonTurns (D.bigonLoop l true A B) p q := by
  rw [netFlow_resolution, netFlow_resolution, h.polygonTurns_bigonLoop, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  let δ : D.Piece → ℤ := fun x => carried p q (D.pieceTail x) (D.pieceHead x)
  have hdir : ∀ x, IsKept A B x → carried p q (D.namedPoint (startName A B l x))
      (D.namedPoint (finishName A B l x)) =
        if x ∈ D.bigonPieces l true A B then - δ x else δ x := by
    rintro (e | ⟨c, i⟩) hx
    · simp only [startName, finishName, Sum.elim_inl]
      split_ifs
      · exact (congrArg₂ (carried p q) (D.tail_succEdge e) rfl).trans (carried_swap _ _ _ _)
      · exact congrArg₂ (carried p q) rfl (D.tail_succEdge e)
    · simp only [startName, finishName, Sum.elim_inr, namedPoint_nodeName, startIndex, finishIndex,
        inr_mem_pieces_iff, hx.1, true_and]
      split_ifs
      exacts [carried_swap _ _ _ _, rfl]
  let F : D.Piece → ℤ := fun x => if IsKept A B x ∧ D.IsPossible x then
    (if x ∈ D.bigonPieces l true A B then - δ x else δ x) else 0
  let G : D.Piece → ℤ := Sum.elim (fun _ => 0) fun y =>
    if y.1 = A ∨ y.1 = B then 0 else (D.pieceThickness R (.inr y) : ℤ) * δ (.inr y)
  have hcol : ∀ c, D.leftColour c = 1 ∧ D.rightColour c = 1 := fun c => ⟨hD _, hD _⟩
  trans ∑ x, (F x + G x)
  · rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
    congr 1
    · refine Fintype.sum_of_injective (fun i => (keptAt A B i).1)
        (Subtype.val_injective.comp (keptAt A B).injective) _ _ (fun x hx => ?_) fun i => ?_
      · refine if_neg fun hk => hx ⟨(keptAt A B).symm ⟨x, hk.1⟩, ?_⟩
        exact congrArg Subtype.val ((keptAt A B).apply_symm_apply _)
      · show ((if h.straightened.IsPlain i then 1 else 0 : ℕ) : ℤ) *
            carried p q (D.namedPoint (startName A B l (keptAt A B i).1))
              (D.namedPoint (finishName A B l (keptAt A B i).1)) = F (keptAt A B i).1
        rw [hdir _ (keptAt A B i).2]
        simp only [F, (keptAt A B i).2, true_and]
        by_cases hi : h.straightened.IsPlain i <;>
          simp [hi, (h.isPlain_straightened_iff i).symm]
    · refine Fintype.sum_of_injective (fun y => .inr ((otherAt A B y.1).1, y.2))
        (fun y y' e => ?_) _ _ (fun x hx => ?_) fun y => ?_
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
        exact Prod.ext ((otherAt A B).injective (Subtype.ext h₁)) h₂
      · rcases x with e | ⟨d, i⟩
        · rfl
        · refine if_pos (by_contra fun hd => hx ⟨((otherAt A B).symm ⟨d, hd⟩, i), ?_⟩)
          simp
      · have hy : ¬((otherAt A B y.1).1 = A ∨ (otherAt A B y.1).1 = B) := (otherAt A B y.1).2
        simp only [G, Sum.elim_inr, if_neg hy, δ, carried, pieceTail, pieceHead,
          h.node_straightened, pieceThickness, rung, (hcol _).1, (hcol _).2]
        rw [hrR y.1]
        rfl
  · refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with e | ⟨c, i⟩
    · show F (.inl e) + 0 = (D.pieceThickness R (.inl e) : ℤ) * δ (.inl e) - _
      rw [add_zero]
      by_cases hm : .inl e ∈ D.bigonPieces l true A B
      · rcases mem_pieces hm with ⟨e', he, hp⟩ | ⟨d, j, he, -⟩
        swap
        · exact absurd he Sum.inl_ne_inr
        obtain rfl := Sum.inl_injective he
        have hk : IsKept A B (.inl e) := fun c b _ hs => D.not_isPlain_strand (c, b) (hs ▸ hp)
        simp [F, hm, hk, IsPossible, hp, pieceThickness, hD, δ]
        ring
      · by_cases hp : D.IsPlain e
        · have hk : IsKept A B (.inl e) := fun c b _ hs => D.not_isPlain_strand (c, b) (hs ▸ hp)
          simp [F, hm, hk, IsPossible, hp, pieceThickness, hD, δ]
        · simp [F, hm, IsPossible, hp, pieceThickness]
    · show F (.inr (c, i)) + G (.inr (c, i)) = (D.pieceThickness R (.inr (c, i)) : ℤ) *
        δ (.inr (c, i)) - 2 * if _ then δ (.inr (c, i)) else 0
      by_cases hc : c = A ∨ c = B
      · have hR : D.rung R c = 1 := by
          rcases hc with rfl | rfl <;> simp [rung, (hcol _).1, (hcol _).2, hA, hB]
        have ht := label_table l i
        simp only [F, G, Sum.elim_inr, inr_mem_pieces_iff, hc, if_true, true_and, pieceThickness,
          (hcol _).1, (hcol _).2, hR, IsKept, IsPossible, reduceCtorEq, IsEmpty.forall_iff,
          implies_true, and_true, add_zero]
        rw [show (2 : ℤ) * (if i ∈ backIndices l then δ (.inr (c, i)) else 0) =
          2 * (if i ∈ backIndices l then 1 else 0) * δ (.inr (c, i)) by split_ifs <;> ring,
          ← sub_mul, ht]
        split_ifs <;> simp_all
      · simp [F, G, inr_mem_pieces_iff, hc, IsKept]

/-- **The bigon pulled straight.** -/
noncomputable def straightening : BigonStraightening h.straightened D A B l where
  bigon := h
  crossing := otherAt A B
  positive_iff := h.isPositive_straightened
  node_eq d k := congrFun (h.node_straightened d).symm k
  colour_eq _ _ := rfl
  netFlow_eq hD r R hrR hA hB := h.netFlow_straightened hD r R hrR hA hB

end IsAntiBigon

end DrawnDiagram

end GlFoam
