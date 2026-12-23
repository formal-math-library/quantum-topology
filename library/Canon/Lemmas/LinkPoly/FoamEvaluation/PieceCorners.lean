/-
Corners of walks along the pieces of a drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalk
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderOrientation

/-!
# Corners along pieces

At the end of a segment of the diagram only one piece comes and one goes, so that runs of plain
pieces along an arc never meet another piece; at an inner point of a ladder a third piece at most
leaves the way.

* `GlFoam.DrawnDiagram.entryPiece`, `GlFoam.DrawnDiagram.exitPiece`,
  `GlFoam.DrawnDiagram.plainRun`: the pieces along an arc.
* `GlFoam.DrawnDiagram.isClearCorner_head`, `GlFoam.DrawnDiagram.isClearCorner_node`: the corners.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The piece by which a segment of a crossing comes into it. -/
def entryPiece (x : Fin D.numCrossings × Bool) : D.Piece :=
  .inr (x.1, bif x.2 then 0 else 1)

/-- The piece by which a segment of a crossing leaves it. -/
def exitPiece (x : Fin D.numCrossings × Bool) : D.Piece :=
  .inr (x.1, bif x.2 then 6 else 7)

/-- The plain pieces along some segments that follow a given one. -/
noncomputable def plainRun (e : Fin D.numEdges) (n : ℕ) : List D.Piece :=
  (List.range n).map fun k => .inl (D.succEdge^[k + 1] e)

variable {D}

/-- A closed chain of corners read at the indices. -/
theorem rel_get_of_isChain {α : Type*} {R : α → α → Prop} {L : List α} [NeZero L.length]
    (h : L.IsChain R) (hlast : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, R a b) (j : Fin L.length) :
    R (L.get j) (L.get (j + 1)) := by
  rw [List.isChain_iff_getElem] at h
  have hv : (j + 1).val = (j.val + 1) % L.length := by
    simp [Fin.val_add]
  simp only [List.get_eq_getElem]
  by_cases hj : j.val + 1 < L.length
  · simp only [hv, Nat.mod_eq_of_lt hj]
    exact h j.val hj
  · have hj' : j.val + 1 = L.length := by omega
    simp only [hv, hj', Nat.mod_self]
    refine hlast _ ?_ _ ?_
    · simp [List.getLast?_eq_getElem?, show L.length - 1 = j.val by omega]
    · simp [List.head?_eq_getElem?, Nat.pos_of_ne_zero (NeZero.ne L.length)]

/-- Two pieces from an end of a segment are one. -/
theorem piece_eq_of_tail_head {x y : D.Piece} (hx : D.IsValidPiece x) (hy : D.IsValidPiece y)
    {e : Fin D.numEdges} (hxe : D.pieceTail x = D.head e) (hye : D.pieceTail y = D.head e) :
    x = y := by
  have key : ∀ z : D.Piece, D.IsValidPiece z → D.pieceTail z = D.head e →
      (z = .inl (D.succEdge e) ∧ D.IsPlain (D.succEdge e)) ∨
        ∃ a, z = D.entryPiece a ∧ D.strand a = D.succEdge e := by
    intro z hz hze
    have huniq : ∀ f, D.tail f = D.head e → f = D.succEdge e := fun f hf =>
      (D.existsUnique_next e).unique hf (D.tail_succEdge e)
    rcases z with f | ⟨d, i⟩
    · obtain rfl := huniq f hze
      exact .inl ⟨rfl, hz _ rfl⟩
    · by_cases hi : 4 ≤ ladderSource i
      · exact absurd hze (D.inner_ne_end d hi e).2
      fin_cases i <;> first
        | exact absurd (by decide) hi
        | exact .inr ⟨(d, true), rfl, huniq _ hze⟩
        | exact .inr ⟨(d, false), rfl, huniq _ hze⟩
  rcases key x hx hxe with ⟨rfl, hp⟩ | ⟨a, rfl, ha⟩ <;>
    rcases key y hy hye with ⟨rfl, hp'⟩ | ⟨b, rfl, hb⟩
  · rfl
  · exact absurd (hb ▸ hp) (D.not_isPlain_strand b)
  · exact absurd (ha ▸ hp') (D.not_isPlain_strand a)
  · rw [D.strand_injective (ha.trans hb.symm)]

/-- Two pieces to an end of a segment are one. -/
theorem piece_eq_of_head_head {x y : D.Piece} (hx : D.IsValidPiece x) (hy : D.IsValidPiece y)
    {e : Fin D.numEdges} (hxe : D.pieceHead x = D.head e) (hye : D.pieceHead y = D.head e) :
    x = y := by
  have key : ∀ z : D.Piece, D.IsValidPiece z → D.pieceHead z = D.head e →
      (z = .inl e ∧ D.IsPlain e) ∨ ∃ a, z = D.exitPiece a ∧ D.strand a = e := by
    intro z hz hze
    have huniq : ∀ f, D.head f = D.head e → f = e := fun f hf =>
      (D.existsUnique_prev (D.succEdge e)).unique (hf.trans (D.tail_succEdge e).symm)
        (D.tail_succEdge e).symm
    rcases z with f | ⟨d, i⟩
    · obtain rfl := huniq f hze
      exact .inl ⟨rfl, hz _ rfl⟩
    · by_cases hi : 4 ≤ ladderTarget i
      · exact absurd hze (D.inner_ne_end d hi e).2
      fin_cases i <;> first
        | exact absurd (by decide) hi
        | exact .inr ⟨(d, true), rfl, huniq _ hze⟩
        | exact .inr ⟨(d, false), rfl, huniq _ hze⟩
  rcases key x hx hxe with ⟨rfl, hp⟩ | ⟨a, rfl, ha⟩ <;>
    rcases key y hy hye with ⟨rfl, hp'⟩ | ⟨b, rfl, hb⟩
  · rfl
  · exact absurd (hb ▸ hp) (D.not_isPlain_strand b)
  · exact absurd (ha ▸ hp') (D.not_isPlain_strand a)
  · rw [D.strand_injective (ha.trans hb.symm)]

/-- The pieces of an entry or exit start or end as the segment does. -/
theorem entryPiece_ends (x : Fin D.numCrossings × Bool) :
    D.pieceTail (D.entryPiece x) = D.tail (D.strand x) ∧
      D.pieceHead (D.exitPiece x) = D.head (D.strand x) := by
  obtain ⟨d, b⟩ := x
  cases b <;> exact ⟨rfl, rfl⟩

variable {S : D.Piece → Prop} {left : Bool}

/-- At the end of a segment outside the quadrilaterals nothing leaves the way. -/
theorem isClearCorner_head (hS : ∀ z, S z → D.IsValidPiece z) {x y : D.Piece}
    (hx : D.IsValidPiece x) (hy : D.IsValidPiece y) {e : Fin D.numEdges}
    (hxe : D.pieceHead x = D.head e) (hye : D.pieceTail y = D.head e) :
    D.IsClearCorner S left (x, true) (y, true) := by
  refine ⟨hxe.trans hye.symm, fun z hz q hq h₁ h₂ => ?_⟩
  have hp : D.stepStart (y, true) = D.head e := hye
  rw [hp] at hq
  rcases Sym2.eq_iff.1 hq with ⟨ht, -⟩ | ⟨-, hh⟩
  exacts [absurd (piece_eq_of_tail_head (hS z hz) hy ht hye) h₂,
    absurd (piece_eq_of_head_head (hS z hz) hx hh hxe) h₁]

/-- A corner at an inner point of a crossing, where a third piece at most can leave the way. -/
theorem isClearCorner_node {d : Fin D.numCrossings} {s s' : D.Piece × Bool} {k : Fin 8}
    (hk : 4 ≤ k) (hs : D.stepEnd s = D.node d k) (hs' : D.stepStart s' = D.node d k)
    (third other : Fin 8)
    (hends : s(ladderSource third, ladderTarget third) = s(k, other))
    (hall : ∀ i, ladderSource i = k ∨ ladderTarget i = k →
      (.inr (d, i) : D.Piece) = s.1 ∨ (.inr (d, i) : D.Piece) = s'.1 ∨ i = third)
    (hturn : S (.inr (d, third)) →
      if left then TurnsLeft (D.stepEnd s' - D.node d k) (D.stepStart s - D.node d k)
        (D.node d other - D.node d k)
      else TurnsLeft (D.stepStart s - D.node d k) (D.stepEnd s' - D.node d k)
        (D.node d other - D.node d k)) :
    D.IsClearCorner S left s s' := by
  refine ⟨hs.trans hs'.symm, fun z hz q hq h₁ h₂ => ?_⟩
  rw [hs'] at hq ⊢
  rcases z with e | ⟨d', i⟩
  · exfalso
    rcases Sym2.eq_iff.1 hq with ⟨h, -⟩ | ⟨-, h⟩
    exacts [(D.inner_ne_end d hk e).1 h.symm, (D.inner_ne_end d hk e).2 h.symm]
  · obtain ⟨rfl, hi⟩ : d = d' ∧ (ladderSource i = k ∨ ladderTarget i = k) := by
      rcases Sym2.eq_iff.1 hq with ⟨h, -⟩ | ⟨-, h⟩ <;>
        obtain ⟨e₁, e₂⟩ := D.inner_inj hk h.symm
      exacts [⟨e₁, .inl e₂.symm⟩, ⟨e₁, .inr e₂.symm⟩]
    rcases hall i hi with h | h | rfl
    · exact absurd h h₁
    · exact absurd h h₂
    · have e : s(D.node d k, D.node d other) = s(D.node d k, q) := by
        have e' := congrArg (Sym2.map (D.node d)) hends
        simp only [Sym2.map_mk] at e'
        exact e'.symm.trans hq
      rw [← Sym2.congr_right.1 e]
      exact hturn hz

/-- A run of plain pieces between a piece that ends where it starts and one that starts where it
ends has nothing leaving it. -/
theorem isChain_plainRun (hS : ∀ z, S z → D.IsValidPiece z) {x : Fin D.numCrossings × Bool}
    {b : D.Piece} (hb : D.IsValidPiece b)
    (hbe : D.pieceTail b = D.tail (D.strand (D.arcEnd x))) :
    (D.exitPiece x :: (D.plainRun (D.strand x) (D.arcLength x) ++ [b])).IsChain
      fun a b => D.IsClearCorner S left (a, true) (b, true) := by
  have key : ∀ (n : ℕ) (e : Fin D.numEdges) (a b : D.Piece),
      (∀ k < n, D.IsPlain (D.succEdge^[k + 1] e)) → D.IsValidPiece a → D.IsValidPiece b →
      D.pieceHead a = D.head e → D.pieceTail b = D.head (D.succEdge^[n] e) →
      (a :: (D.plainRun e n ++ [b])).IsChain
        fun a b => D.IsClearCorner S left (a, true) (b, true) := by
    intro n
    induction n with
    | zero =>
      intro e a b _ ha hb hae hbe
      exact List.IsChain.cons_cons (isClearCorner_head hS ha hb hae hbe) (.singleton _)
    | succ n ih =>
      intro e a b hp ha hb hae hbe
      have e1 : D.plainRun e (n + 1) = .inl (D.succEdge e) :: D.plainRun (D.succEdge e) n := by
        simp [plainRun, List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]
      have hvalid : D.IsValidPiece (.inl (D.succEdge e)) := fun f hf => by
        obtain rfl := Sum.inl_injective hf
        exact hp 0 (Nat.succ_pos n)
      rw [e1]
      refine List.IsChain.cons_cons (isClearCorner_head hS ha hvalid hae (D.tail_succEdge e))
        (ih _ _ b (fun k hk => ?_) hvalid hb rfl ?_)
      · have := hp (k + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      · rwa [Function.iterate_succ_apply] at hbe
  refine key _ _ _ _ (fun k hk => D.isPlain_iterate hk) (fun f hf => (Sum.inr_ne_inl hf).elim) hb
    (entryPiece_ends x).2 (hbe.trans ?_)
  rw [D.strand_arcEnd, Function.iterate_succ_apply', D.tail_succEdge]

/-- Plain pieces along arcs differ. -/
theorem plain_iterate_inj {x y : Fin D.numCrossings × Bool} {a b : ℕ} (ha : a < D.arcLength x)
    (hb : b < D.arcLength y)
    (h : D.succEdge^[a + 1] (D.strand x) = D.succEdge^[b + 1] (D.strand y)) : x = y ∧ a = b := by
  have e := D.arcSegment_injective (a₁ := ⟨x, a + 1, by omega⟩) (a₂ := ⟨y, b + 1, by omega⟩) h
  obtain rfl : x = y := congrArg Sigma.fst e
  simp at e
  exact ⟨rfl, e⟩

/-- The plain pieces of an arc differ. -/
theorem nodup_plainRun (x : Fin D.numCrossings × Bool) :
    (D.plainRun (D.strand x) (D.arcLength x)).Nodup :=
  List.Nodup.map_on (fun _ ha _ hb h => (plain_iterate_inj (List.mem_range.1 ha)
    (List.mem_range.1 hb) (Sum.inl_injective h)).2) List.nodup_range

/-- The thicknesses of the pieces at a crossing of strands of colour one. -/
theorem IsUncoloured.pieceThickness_inr (hD : D.IsUncoloured) (r : D.State)
    (d : Fin D.numCrossings) (i : Fin 8) :
    D.pieceThickness r (.inr (d, i)) =
      ![1, 1, 1 + (r d : ℕ), 1 - r d, r d, r d, 1, 1] i := by
  have ha : D.leftColour d = 1 := hD _
  have hb : D.rightColour d = 1 := hD _
  fin_cases i <;> simp [pieceThickness, rung, ladderLabel, ha, hb]

end DrawnDiagram

end GlFoam
