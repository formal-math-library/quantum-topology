/-
The cycle round an antiparallel bigon in the resolutions of its two crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebReweight
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep

/-!
# The cycle of an antiparallel bigon

Where both crossings of an antiparallel bigon are smoothed, and where both are thick edges, the
segments round the bigon form a cycle, directed as the strands.  Once from the first resolution it
leaves the web without the circle, twice from the second the web with the two strands pulled apart,
the step back being one round the cycle.

* `GlFoam.DrawnDiagram.turnsLeft_node`: the orders of the pieces at the left inner points.
* `GlFoam.DrawnDiagram.bigonPieces`: the pieces round the bigon.
* `GlFoam.DrawnDiagram.IsAntiBigon.segments`: their segments, a cycle
  (`GlFoam.DrawnDiagram.IsAntiBigon.isSegmentCycle`).
* `GlFoam.DrawnDiagram.IsAntiBigon.lowered`: the web less the cycle.
* `GlFoam.DrawnDiagram.IsAntiBigon.isCycleStep_lowered`: the step round it.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- At the lower left inner point the upright, the lower end and the rung are met anticlockwise,
and at the upper left one the upper end, the upright and the rung. -/
theorem turnsLeft_node (c : Fin D.numCrossings) :
    TurnsLeft (D.node c 7 - D.node c 4) (D.node c 0 - D.node c 4) (D.node c 5 - D.node c 4) ∧
      TurnsLeft (D.node c 3 - D.node c 7) (D.node c 4 - D.node c 7) (D.node c 6 - D.node c 7) := by
  obtain ⟨-, X, hX, hX'⟩ := D.strands_cross c
  have hd := D.det2_strands_pos c
  obtain ⟨a, p, ha, hp, hap, rfl⟩ := hX
  obtain ⟨a', q, ha', hq, haq, he⟩ := hX'
  obtain rfl : a = 1 - p := by linarith
  obtain rfl : a' = 1 - q := by linarith
  simp only [node, ladderNode]
  generalize D.tail (D.leftStrand c) = BL at hd he ⊢
  generalize D.head (D.leftStrand c) = TR at hd he ⊢
  generalize D.tail (D.rightStrand c) = BR at hd he ⊢
  generalize D.head (D.rightStrand c) = TL at hd he ⊢
  obtain ⟨u, rfl⟩ : ∃ u, TR = BL + u := ⟨TR - BL, by simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, TL = BR + v := ⟨TL - BR, by simp⟩
  obtain rfl : BR = BL + p • u - q • v := by
    linear_combination (norm := module) he
  simp only [add_sub_cancel_left, det2] at hd
  have := mul_pos hp hd
  have := mul_pos hq hd
  have := mul_pos (show 0 < 1 - p by linarith) hd
  have := mul_pos (show 0 < 1 - q by linarith) hd
  constructor <;> left <;> constructor <;>
    simp [det2, halfway, ladderCentre] <;> ring_nf at * <;> linarith

/-- Segments that start alike are equal. -/
theorem tail_injective : Function.Injective D.tail := fun e e' h => by
  obtain ⟨e₀, h₀, -⟩ := D.existsUnique_prev e
  exact (D.existsUnique_next e₀).unique h₀.symm (h.symm.trans h₀.symm)

open Classical in
/-- Where a segment of the diagram ends, two segments of a resolution meet. -/
theorem card_resolution_at_tail (r : D.State) (e : Fin D.numEdges) :
    (Finset.univ.filter fun x => (D.resolution r).tail x = D.tail e ∨
      (D.resolution r).head x = D.tail e).card = 2 := by
  have hout := D.endWeight_outside r (g := fun n => min n 1) rfl (p := D.tail e)
    fun c k hk => (D.inner_ne_end c hk e).1
  obtain ⟨e', he', hu⟩ := D.existsUnique_prev e
  have h1 : ∀ e'', min (D.colour e'') 1 = 1 := fun e'' =>
    Nat.min_eq_right (D.colour_pos e'')
  rw [Finset.sum_eq_single e', if_pos he', h1, Finset.sum_eq_single e, if_pos rfl, h1] at hout
  · have hat : ∀ f : D.Piece → ℝ × ℝ,
        (∑ i, if f (D.pieceAt r i) = D.tail e then 1 else 0) =
          D.endWeight r f (fun n => min n 1) (D.tail e) := fun f => by
      rw [D.sum_pieceAt r fun x => if f x = D.tail e then 1 else 0]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D.pieceThickness r x = 0
      · simp [h]
      · simp [h, Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 h)]
    calc _ = ∑ i, ((if D.pieceHead (D.pieceAt r i) = D.tail e then 1 else 0) +
          if D.pieceTail (D.pieceAt r i) = D.tail e then 1 else 0) := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := D.pieceTail_ne_pieceHead (D.pieceAt r i)
            simp only [resolution]
            by_cases ht : D.pieceTail (D.pieceAt r i) = D.tail e <;>
              by_cases hh : D.pieceHead (D.pieceAt r i) = D.tail e <;> simp_all
      _ = 2 := by rw [Finset.sum_add_distrib, hat, hat, hout.1, hout.2]
  · exact fun e'' _ hne => if_neg fun h => hne (D.tail_injective h)
  · simp
  · exact fun e'' _ hne => if_neg fun h => hne (hu e'' h)
  · simp

/-- The pieces inside a crossing of a bigon on the side `l`, the crossing being smoothed if
`thick` is false and a thick edge if it is true. -/
def bigonInner : (l thick : Bool) → List (Fin 8)
  | true, _ => [2]
  | false, false => [3]
  | false, true => [4, 2, 5]

/-- The piece by which the side of a bigon leaves a crossing. -/
def bigonExit (l : Bool) : Fin 8 :=
  bif l then 7 else 6

/-- The piece by which it enters. -/
def bigonEntry (l : Bool) : Fin 8 :=
  bif l then 0 else 1

/-- One side of a bigon: out of the crossing `c`, along the arc and through the crossing `c'`. -/
noncomputable def bigonSide (l thick : Bool) (c c' : Fin D.numCrossings) : List D.Piece :=
  .inr (c, bigonExit l) ::
    (List.ofFn (fun k : Fin (D.arcLength (c, !l)) =>
      (.inl (D.succEdge^[k.val + 1] (D.strand (c, !l))) : D.Piece)) ++
        .inr (c', bigonEntry l) :: (bigonInner l thick).map fun i => .inr (c', i))

/-- **The pieces round a bigon.** -/
noncomputable def bigonPieces (l thick : Bool) (A B : Fin D.numCrossings) : List D.Piece :=
  D.bigonSide l thick A B ++ D.bigonSide l thick B A

instance (l thick : Bool) (A B : Fin D.numCrossings) :
    NeZero (D.bigonPieces l thick A B).length :=
  ⟨by simp [bigonPieces, bigonSide]⟩

variable {D} in
/-- The consecutive pieces of a list lead from `p` to `q`. -/
def IsPath : List D.Piece → ℝ × ℝ → ℝ × ℝ → Prop
  | [], p, q => p = q
  | x :: L, p, q => D.pieceTail x = p ∧ IsPath L (D.pieceHead x) q

variable {D}

/-- Two paths in a row. -/
theorem IsPath.append : ∀ {L L' : List D.Piece} {p q s : ℝ × ℝ},
    IsPath L p q → IsPath L' q s → IsPath (L ++ L') p s
  | [], _, _, _, _, h, h' => h ▸ h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, h.2.append h'⟩

/-- The pieces along a path. -/
theorem IsPath.getElem : ∀ {L : List D.Piece} {p q : ℝ × ℝ}, IsPath L p q →
    ∀ (i : ℕ) (hi : i < L.length), (i = 0 → D.pieceTail L[i] = p) ∧
      (∀ hi' : i + 1 < L.length, D.pieceHead L[i] = D.pieceTail L[i + 1]) ∧
      (i + 1 = L.length → D.pieceHead L[i] = q)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: L, p, q, h, 0, _ => by
    refine ⟨fun _ => h.1, fun hi' => ?_, fun h1 => ?_⟩
    · simp only [List.length_cons] at hi'
      exact ((h.2.getElem 0 (by omega)).1 rfl).symm
    · obtain rfl : L = [] := List.length_eq_zero_iff.1 (by simpa using h1.symm)
      exact h.2
  | x :: L, p, q, h, i + 1, hi => by
    obtain ⟨-, h2, h3⟩ := h.2.getElem i (by simp at hi; omega)
    exact ⟨fun h' => absurd h' (Nat.succ_ne_zero i), fun hi' => h2 (by simp at hi'; omega),
      fun h1 => h3 (by simp at h1; omega)⟩

/-- A closed path runs round. -/
theorem IsPath.head_get {L : List D.Piece} {p : ℝ × ℝ} [NeZero L.length] (h : IsPath L p p)
    (j : Fin L.length) : D.pieceHead (L.get j) = D.pieceTail (L.get (j + 1)) := by
  obtain ⟨-, h2, h3⟩ := h.getElem j.val j.2
  simp only [List.get_eq_getElem]
  by_cases hj : j.val + 1 < L.length
  · simp only [h2 hj, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hj]
  · have hn : j.val + 1 = L.length := by omega
    rw [h3 hn]
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hn, Nat.mod_self]
    exact ((h.getElem 0 (by omega)).1 rfl).symm

/-- The local facts on the pieces of a bigon at a crossing: they are present, only the entry
starts at a corner, and at the inner point where one follows another a third piece present is
outside. -/
theorem bigon_table : ∀ l thick : Bool, ∀ i ∈ bigonExit l :: bigonEntry l :: bigonInner l thick,
    ladderLabel 1 1 (bif thick then 1 else 0) i ≠ 0 ∧
      (ladderSource i < 4 → i = bigonEntry l) ∧
      (4 ≤ ladderSource i → ∀ i' ∈ bigonExit l :: bigonEntry l :: bigonInner l thick,
        ladderTarget i' = ladderSource i → ∀ x, ladderLabel 1 1 (bif thick then 1 else 0) x ≠ 0 →
          (ladderSource x = ladderSource i ∨ ladderTarget x = ladderSource i) → x ≠ i → x ≠ i' →
            let q := if ladderSource x = ladderSource i then ladderTarget x else ladderSource x
            (ladderSource i, ladderTarget i, ladderSource i', q) ∈
              (bif l then [((4 : Fin 8), (7 : Fin 8), (0 : Fin 8), (5 : Fin 8)), (7, 3, 4, 6)]
                else [(4, 7, 5, 0), (7, 6, 4, 3)])) := by
  decide

open Classical in
/-- Only two segments of a resolution meet at the end of a segment of the diagram. -/
theorem eq_or_eq_of_at_tail {r : D.State} {e : Fin D.numEdges}
    {x y z : Fin (D.resolution r).numEdges} (hyz : y ≠ z)
    (hx : (D.resolution r).tail x = D.tail e ∨ (D.resolution r).head x = D.tail e)
    (hy : (D.resolution r).tail y = D.tail e ∨ (D.resolution r).head y = D.tail e)
    (hz : (D.resolution r).tail z = D.tail e ∨ (D.resolution r).head z = D.tail e) :
    x = y ∨ x = z := by
  by_contra hne
  simp only [not_or] at hne
  refine absurd (D.card_resolution_at_tail r e) (Nat.ne_of_gt ?_)
  refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := {x, y, z}) ?_)
  · rw [Finset.card_eq_three.2 ⟨_, _, _, hne.1, hne.2, hyz, rfl⟩]
    omega
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl | rfl <;> assumption

/-- At an inner point of a bigon the third piece is outside. -/
theorem turnsLeft_bigon (c : Fin D.numCrossings) (l : Bool) {k₃ k₀ k₁ k₂ : Fin 8}
    (hmem : (k₃, k₀, k₁, k₂) ∈
      (bif l then [((4 : Fin 8), (7 : Fin 8), (0 : Fin 8), (5 : Fin 8)), (7, 3, 4, 6)]
        else [(4, 7, 5, 0), (7, 6, 4, 3)])) :
    if l then TurnsLeft (D.node c k₀ - D.node c k₃) (D.node c k₁ - D.node c k₃)
        (D.node c k₂ - D.node c k₃)
    else TurnsLeft (D.node c k₁ - D.node c k₃) (D.node c k₀ - D.node c k₃)
        (D.node c k₂ - D.node c k₃) := by
  obtain ⟨h4, h7⟩ := D.turnsLeft_node c
  cases l <;> simp only [cond_true, cond_false, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem <;>
    rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp only [if_true, if_false, Bool.false_eq_true] <;> unfold TurnsLeft at * <;> tauto

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l : Bool}

/-- The corner by which a side leaves a crossing. -/
theorem head_exit (c : Fin D.numCrossings) :
    D.node c (ladderTarget (bigonExit l)) = D.head (D.strand (c, !l)) := by
  cases l <;> rfl

/-- The corner by which a side enters a crossing. -/
theorem tail_entry (c : Fin D.numCrossings) :
    D.node c (ladderSource (bigonEntry l)) = D.tail (D.strand (c, l)) := by
  cases l <;> rfl

/-- A side leads from the upper inner point of the first crossing to that of the second. -/
theorem isPath_side {c c' : Fin D.numCrossings} (h : D.arcEnd (c, !l) = (c', l)) (thick : Bool) :
    IsPath (D.bigonSide l thick c c') (D.node c (ladderSource (bigonExit l)))
      (D.node c' (ladderSource (bigonExit l))) := by
  refine ⟨rfl, ?_⟩
  show IsPath _ (D.node c (ladderTarget (bigonExit l))) _
  rw [head_exit]
  have hplain : ∀ n ≤ D.arcLength (c, !l), IsPath
      (List.ofFn fun k : Fin n => (.inl (D.succEdge^[k.val + 1] (D.strand (c, !l))) : D.Piece))
      (D.head (D.strand (c, !l))) (D.head (D.succEdge^[n] (D.strand (c, !l)))) := by
    intro n hn
    induction n with
    | zero => exact rfl
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      refine (ih (by omega)).append ⟨?_, rfl⟩
      show D.tail _ = _
      rw [Fin.val_last, Function.iterate_succ_apply', D.tail_succEdge]
  refine (hplain _ le_rfl).append ⟨?_, ?_⟩
  · show D.node c' (ladderSource (bigonEntry l)) = _
    rw [tail_entry, ← h, D.strand_arcEnd, Function.iterate_succ_apply', D.tail_succEdge]
  · cases l <;> cases thick <;>
      simp [bigonInner, IsPath, bigonEntry, bigonExit, pieceTail, pieceHead, ladderSource,
        ladderTarget]

/-- A piece of a side is a plain segment or a local piece at one of the two crossings. -/
theorem mem_side {c c' : Fin D.numCrossings} {thick : Bool} {x : D.Piece}
    (hx : x ∈ D.bigonSide l thick c c') :
    (∃ e, x = .inl e ∧ D.IsPlain e) ∨ ∃ d i, x = .inr (d, i) ∧ (d = c ∨ d = c') ∧
      i ∈ bigonExit l :: bigonEntry l :: bigonInner l thick := by
  simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map] at hx
  rcases hx with rfl | ⟨k, rfl⟩ | rfl | ⟨i, hi, rfl⟩
  · exact .inr ⟨c, _, rfl, .inl rfl, by simp⟩
  · exact .inl ⟨_, rfl, D.isPlain_iterate k.2⟩
  · exact .inr ⟨c', _, rfl, .inr rfl, by simp⟩
  · exact .inr ⟨c', i, rfl, .inr rfl, by simp [hi]⟩

/-- A piece round the bigon. -/
theorem mem_pieces {thick : Bool} {x : D.Piece} (hx : x ∈ D.bigonPieces l thick A B) :
    (∃ e, x = .inl e ∧ D.IsPlain e) ∨ ∃ d i, x = .inr (d, i) ∧ (d = A ∨ d = B) ∧
      i ∈ bigonExit l :: bigonEntry l :: bigonInner l thick := by
  rcases List.mem_append.1 hx with hx | hx <;>
    rcases mem_side hx with ⟨e, he⟩ | ⟨d, i, hd, hd', hi⟩
  · exact .inl ⟨e, he⟩
  · exact .inr ⟨d, i, hd, hd', hi⟩
  · exact .inl ⟨e, he⟩
  · exact .inr ⟨d, i, hd, hd'.symm, hi⟩

variable (h : D.IsAntiBigon A B l)
include h

/-- **The pieces round the bigon close up.** -/
theorem isPath_pieces (thick : Bool) :
    IsPath (D.bigonPieces l thick A B) (D.node A (ladderSource (bigonExit l)))
      (D.node A (ladderSource (bigonExit l))) :=
  (isPath_side h.arc_negative thick).append (isPath_side h.arc_positive thick)

/-- They start at different points. -/
theorem nodup_tails (thick : Bool) :
    ((D.bigonPieces l thick A B).map D.pieceTail).Nodup := by
  -- a name for each of the points
  let key : D.Piece → Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8
    | .inl e => .inl e
    | .inr (c, i) => if i = bigonEntry l then .inl (D.strand (c, l)) else .inr (c, ladderSource i)
  let at_ : Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8 → ℝ × ℝ :=
    Sum.elim D.tail fun y => D.node y.1 y.2
  have hat : ∀ x, D.pieceTail x = at_ (key x) := by
    rintro (e | ⟨c, i⟩)
    · rfl
    · simp only [key]
      split_ifs with hi
      · subst hi
        exact tail_entry c
      · rfl
  have hside : ∀ c c', D.arcEnd (c, !l) = (c', l) →
      (D.bigonSide l thick c c').map key = .inr (c, ladderSource (bigonExit l)) ::
        (List.ofFn (fun k : Fin (D.arcLength (c, !l) + 1) =>
          .inl (D.succEdge (D.arcSegment ⟨(c, !l), k⟩))) ++
          ((bigonInner l thick).map ladderSource).map fun k => .inr (c', k)) := by
    intro c c' hc
    have hinner : ∀ i ∈ bigonInner l thick, i ≠ bigonEntry l := by
      cases l <;> cases thick <;> decide
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [bigonSide, List.map_cons, List.map_append, List.map_ofFn, List.map_map,
      List.append_assoc, List.singleton_append]
    refine congrArg₂ List.cons (if_neg (by cases l <;> decide)) ?_
    congr 1
    · congr 1
      funext k
      simp [key, arcSegment, Function.iterate_succ_apply']
    · refine congrArg₂ List.cons ?_ (List.map_congr_left fun i hi => if_neg (hinner i hi))
      simp only [key, if_pos rfl, ← hc, D.strand_arcEnd, arcSegment, Fin.val_last,
        Function.iterate_succ_apply']
  have hgood : ∀ y ∈ (D.bigonPieces l thick A B).map key,
      ∀ d k, y = .inr (d, k) → (4 : Fin 8) ≤ k := by
    intro y hy d k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rcases mem_pieces hx with ⟨e, rfl, -⟩ | ⟨d', i, rfl, -, hi⟩
    · simp [key] at hk
    · simp only [key] at hk
      split_ifs at hk with hie
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hk)
      exact not_lt.1 fun hlt => hie ((bigon_table l thick i hi).2.1 hlt)
  rw [show (D.bigonPieces l thick A B).map D.pieceTail =
    ((D.bigonPieces l thick A B).map key).map at_ by
      rw [List.map_map]; exact List.map_congr_left fun x _ => hat x]
  refine List.Nodup.map_on (fun y hy y' hy' he => ?_) ?_
  · rcases y with e | ⟨d, k⟩ <;> rcases y' with e' | ⟨d', k'⟩ <;>
      simp only [at_, Sum.elim_inl, Sum.elim_inr] at he
    · rw [D.tail_injective he]
    · exact absurd he.symm (D.inner_ne_end _ (hgood _ hy' _ _ rfl) _).1
    · exact absurd he (D.inner_ne_end _ (hgood _ hy _ _ rfl) _).1
    · obtain ⟨rfl, rfl⟩ := D.inner_inj (hgood _ hy _ _ rfl) he
      rfl
  · have hinj : ∀ {x : Fin D.numCrossings × Bool}, Function.Injective
        fun k : Fin (D.arcLength x + 1) => D.succEdge (D.arcSegment ⟨x, k⟩) := fun {x} k k' hk => by
      simpa using D.arcSegment_injective (D.succEdge.injective hk)
    have hdisj : ∀ (k : Fin (D.arcLength (A, !l) + 1)) (k' : Fin (D.arcLength (B, !l) + 1)),
        D.succEdge (D.arcSegment ⟨(A, !l), k⟩) ≠ D.succEdge (D.arcSegment ⟨(B, !l), k'⟩) :=
      fun k k' hk => h.ne (congrArg (fun p => p.1.1)
        (D.arcSegment_injective (D.succEdge.injective hk)))
    have hnd : ((bigonInner l thick).map ladderSource).Nodup ∧
        ladderSource (bigonExit l) ∉ (bigonInner l thick).map ladderSource := by
      cases l <;> cases thick <;> decide
    rw [bigonPieces, List.map_append, hside _ _ h.arc_negative, hside _ _ h.arc_positive]
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_ofFn,
      List.mem_map]
    have hne := h.ne
    refine ⟨⟨?_, List.nodup_ofFn.2 (Sum.inl_injective.comp hinj),
        hnd.1.map fun _ _ e => (Prod.mk.injEq .. ▸ Sum.inr_injective e).2, ?_⟩,
      ⟨?_, List.nodup_ofFn.2 (Sum.inl_injective.comp hinj),
        hnd.1.map fun _ _ e => (Prod.mk.injEq .. ▸ Sum.inr_injective e).2, ?_⟩, ?_⟩
    · rintro (⟨k, hk⟩ | ⟨k, -, hk⟩)
      · exact Sum.inl_ne_inr hk
      · exact hne (congrArg Prod.fst (Sum.inr_injective hk)).symm
    · rintro a ⟨k, rfl⟩ b ⟨k', -, rfl⟩
      exact Sum.inl_ne_inr
    · rintro (⟨k, hk⟩ | ⟨k, -, hk⟩)
      · exact Sum.inl_ne_inr hk
      · exact hne (congrArg Prod.fst (Sum.inr_injective hk))
    · rintro a ⟨k, rfl⟩ b ⟨k', -, rfl⟩
      exact Sum.inl_ne_inr
    · rintro a (rfl | ⟨k, rfl⟩ | ⟨i, hi, rfl⟩) b (rfl | ⟨k', rfl⟩ | ⟨i', hi', rfl⟩) he
      · exact hne (congrArg Prod.fst (Sum.inr_injective he))
      · exact Sum.inr_ne_inl he
      · exact hnd.2 (List.mem_map.2 (by
          obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
          exact hi'))
      · exact Sum.inl_ne_inr he
      · exact hdisj k k' (Sum.inl_injective he)
      · exact Sum.inl_ne_inr he
      · exact hnd.2 (List.mem_map.2 (by
          obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective he)
          exact hi))
      · exact Sum.inr_ne_inl he
      · exact hne (congrArg Prod.fst (Sum.inr_injective he)).symm

variable (hD : ∀ e, D.colour e = 1) {r : D.State} {thick : Bool}
  (hA : D.rung r A = bif thick then 1 else 0) (hB : D.rung r B = bif thick then 1 else 0)
include hD hA hB

/-- The pieces are present in the resolution. -/
theorem thickness_get (j : Fin (D.bigonPieces l thick A B).length) :
    D.pieceThickness r ((D.bigonPieces l thick A B).get j) ≠ 0 := by
  rcases mem_pieces (List.get_mem _ j) with ⟨e, hx, he⟩ | ⟨d, i, hx, hd, hi⟩ <;> rw [hx]
  · simp [pieceThickness, he, hD e]
  · have hr : D.rung r d = bif thick then 1 else 0 := by rcases hd with rfl | rfl <;> assumption
    simp only [pieceThickness, Sum.elim_inr, leftColour, rightColour, hD, hr]
    exact (bigon_table l thick i hi).1

/-- The segments of the pieces. -/
noncomputable def segments (j : Fin (D.bigonPieces l thick A B).length) :
    Fin (D.resolution r).numEdges :=
  (show ∃ i, D.pieceAt r i = (D.bigonPieces l thick A B).get j by
    have hm : D.pieceNumber ((D.bigonPieces l thick A B).get j) ∈
        Set.range ((D.present r).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simpa [present] using h.thickness_get hD hA hB j
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, by rw [pieceAt, hi, Equiv.symm_apply_apply]⟩).choose

/-- The piece of such a segment. -/
theorem pieceAt_segments (j : Fin (D.bigonPieces l thick A B).length) :
    D.pieceAt r (h.segments hD hA hB j) = (D.bigonPieces l thick A B).get j :=
  Exists.choose_spec (p := fun i => D.pieceAt r i = (D.bigonPieces l thick A B).get j) _

/-- They form a cycle. -/
theorem isSegmentCycle : (D.resolution r).IsSegmentCycle (h.segments hD hA hB) where
  chain j := by
    show D.pieceHead (D.pieceAt r _) = D.pieceTail (D.pieceAt r _)
    rw [h.pieceAt_segments, h.pieceAt_segments]
    exact (h.isPath_pieces thick).head_get j
  injective j j' he := by
    simp only [resolution, h.pieceAt_segments] at he
    have := List.nodup_iff_injective_get.1 (h.nodup_tails thick)
      (a₁ := j.cast (List.length_map _).symm) (a₂ := j'.cast (List.length_map _).symm) (by simpa using he)
    exact Fin.ext (by simpa using congrArg Fin.val this)

/-- **The resolution less `m` times the cycle.** -/
noncomputable def lowered (m : ℕ) : PlaneWeb :=
  (D.resolution r).lowerCycle (h.isSegmentCycle hD hA hB) m

/-- **The step round the bigon.** -/
theorem isCycleStep_lowered {m : ℕ} (hm : 0 < m) :
    IsCycleStep (h.lowered hD hA hB m) (D.resolution r) m
      (fun j => D.pieceTail ((D.bigonPieces l thick A B).get j)) l := by
  classical
  have hn : 3 ≤ (D.bigonPieces l thick A B).length := by
    simp [bigonPieces, bigonSide]
    omega
  have hP : (fun j => D.pieceTail ((D.bigonPieces l thick A B).get j)) =
      fun j => (D.resolution r).tail (h.segments hD hA hB j) := by
    funext j
    simp only [resolution, h.pieceAt_segments]
  rw [hP]
  refine PlaneWeb.isCycleStep_lowerCycle (h.isSegmentCycle hD hA hB) hm hn ?_
  intro j x hx hxj hxj' q hq hqp
  obtain ⟨f, hf⟩ : ∃ f : D.Piece, D.pieceAt r x = f := ⟨_, rfl⟩
  set a := (D.bigonPieces l thick A B).get j with ha
  set b := (D.bigonPieces l thick A B).get (j - 1) with hb
  have haj : D.pieceAt r (h.segments hD hA hB j) = a := h.pieceAt_segments hD hA hB j
  have hbj : D.pieceAt r (h.segments hD hA hB (j - 1)) = b := h.pieceAt_segments hD hA hB (j - 1)
  have hchain : D.pieceHead b = D.pieceTail a := by
    have := (h.isPath_pieces thick).head_get (j - 1)
    rwa [sub_add_cancel] at this
  have hfa : f ≠ a := fun e => hxj (D.pieceAt_injective r (hf.trans (e.trans haj.symm)))
  have hfb : f ≠ b := fun e => hxj' (D.pieceAt_injective r (hf.trans (e.trans hbj.symm)))
  have hnext : D.pieceTail ((D.bigonPieces l thick A B).get (j + 1)) = D.pieceHead a :=
    ((h.isPath_pieces thick).head_get j).symm
  simp only [resolution, hf, haj, hbj, h.pieceAt_segments] at hx hq hqp ⊢
  rw [hnext]
  -- at the end of a segment of the diagram there is no third segment
  have hout : ∀ e, D.pieceTail a ≠ D.tail e := by
    intro e he
    have hne : h.segments hD hA hB j ≠ h.segments hD hA hB (j - 1) := fun e' => by
      have hab : a = b := haj.symm.trans ((congrArg (D.pieceAt r) e').trans hbj)
      exact D.pieceTail_ne_pieceHead a (hchain.symm.trans (by rw [hab]))
    rcases eq_or_eq_of_at_tail hne (x := x) (e := e)
      (by simpa only [resolution, hf, ← he] using hx)
      (.inl ((congrArg D.pieceTail haj).trans he))
      (.inr ((congrArg D.pieceHead hbj).trans (hchain.trans he))) with h' | h'
    exacts [hxj h', hxj' h']
  rcases mem_pieces (thick := thick) (x := a) (List.get_mem _ j) with
    ⟨e, hae, -⟩ | ⟨c, i, hae, hc, hi⟩
  · exact absurd (by rw [hae]; rfl) (hout e)
  have hri : 4 ≤ ladderSource i := not_lt.1 fun hlt => hout (D.strand (c, l)) (by
    rw [hae, (bigon_table l thick i hi).2.1 hlt]
    exact tail_entry c)
  have hp : D.pieceTail a = D.node c (ladderSource i) := by rw [hae]; rfl
  rw [hp] at hx hchain hqp ⊢
  -- all pieces at an inner point belong to its crossing
  have hlocal : ∀ y : D.Piece, D.pieceTail y = D.node c (ladderSource i) ∨
      D.pieceHead y = D.node c (ladderSource i) → ∃ i', y = .inr (c, i') ∧
        (ladderSource i' = ladderSource i ∨ ladderTarget i' = ladderSource i) := by
    rintro (e | ⟨d, i'⟩) hy
    · rcases hy with hy | hy
      · exact absurd hy.symm (D.inner_ne_end c hri e).1
      · exact absurd hy.symm (D.inner_ne_end c hri e).2
    · rcases hy with hy | hy <;> obtain ⟨rfl, h'⟩ := D.inner_inj hri hy.symm
      exacts [⟨i', rfl, .inl h'.symm⟩, ⟨i', rfl, .inr h'.symm⟩]
  obtain ⟨i', hbi, -⟩ := hlocal b (.inr hchain)
  have hi' : i' ∈ bigonExit l :: bigonEntry l :: bigonInner l thick := by
    rcases mem_pieces (thick := thick) (x := b) (List.get_mem _ _) with
      ⟨e, hb', -⟩ | ⟨d, i'', hb', -, hi''⟩ <;> rw [hbi] at hb'
    · exact absurd hb' Sum.inr_ne_inl
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hb')
      exact hi''
  have htgt : ladderTarget i' = ladderSource i := by
    rw [hbi] at hchain
    exact D.node_injective c hchain
  obtain ⟨k, hfk, hk⟩ := hlocal f hx
  have hthick : ladderLabel 1 1 (bif thick then 1 else 0) k ≠ 0 := by
    have := D.pieceThickness_pieceAt r x
    have hr : D.rung r c = bif thick then 1 else 0 := by rcases hc with rfl | rfl <;> assumption
    rw [hf, hfk] at this
    simpa [pieceThickness, leftColour, rightColour, hD, hr] using this
  have hki : k ≠ i := fun e => hfa (by rw [hfk, hae, e])
  have hki' : k ≠ i' := fun e => hfb (by rw [hfk, hbi, e])
  have htable := (bigon_table l thick i hi).2.2 hri i' hi' htgt k hthick hk hki hki'
  have hq' : q = D.node c (if ladderSource k = ladderSource i then ladderTarget k
      else ladderSource k) := by
    simp only [hfk, pieceTail, pieceHead, Sum.elim_inr] at hq
    split_ifs with hs
    · refine hq.resolve_left fun e => hqp ?_
      rw [e, hs]
    · refine hq.resolve_right fun e => hqp ?_
      rw [e, hk.resolve_left hs]
  have hnext' : D.pieceHead a = D.node c (ladderTarget i) := by rw [hae]; rfl
  have hprev : D.pieceTail b = D.node c (ladderSource i') := by rw [hbi]; rfl
  rw [hq', hnext', hprev]
  exact D.turnsLeft_bigon c l htable

end IsAntiBigon

end DrawnDiagram

end GlFoam
