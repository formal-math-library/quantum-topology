/-
The paths of the circles of coloured split and merge foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkChains

/-!
# Paths through a split or a merge

The web in which a bigon has collapsed parts no two pigments at the points of the cycle between the
two thick edges.  So in a coloured split or merge every event away from the bigon goes straight up,
the split point of the single edge goes along the left side to that of the last row, and the two
new events are joined along the left side of the other cycle.

* `GlFoam.BraidDrawing.IsBigon.not_parted_middle`: the collapsed web at the cycle.
* `GlFoam.BraidDrawing.IsBigon.middle_events`: the events at the three webs.
* `GlFoam.BraidDrawing.IsBigon.hasExits_move`, `GlFoam.BraidDrawing.IsBigon.hasExits_digon`.
-/

namespace GlFoam

open Triangulation

namespace DrawnDiagram

variable {D : DrawnDiagram} {r : D.State} {g : D.Piece → ℕ}

/-- The flow of a web along a piece is its thickness. -/
theorem netFlow_piece (hg : D.IsThinning r g) {x : D.Piece} (hx : D.IsValidPiece x) :
    (D.pieceWeb hg).netFlow (D.pieceTail x) (D.pieceHead x) = g x := by
  rw [netFlow_pieceWeb]
  exact D.sum_pieceSign (f := fun y => (g y : ℤ)) (fun y hy => by simp [hg.of_not_valid hy]) hx

/-- A piece of the web has its pigments on the rim along it, from either of two webs. -/
theorem exists_colour_segment {N : ℕ} (hg : D.IsThinning r g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) {x : D.Piece} (hx : g x ≠ 0) :
    ∃ e, s((D.pieceWeb hg).tail e, (D.pieceWeb hg).head e) = s(D.pieceTail x, D.pieceHead x) ∧
      γ e = D.webColour g γ x := by
  obtain ⟨e, rfl⟩ := exists_supportAt (g := g) hx
  exact ⟨e, rfl, (webColour_supportAt γ e).symm⟩

end DrawnDiagram

/-- Two single pigments part each other. -/
theorem parted_of_singletons {N : ℕ} {T : Set (Finset (Fin N))} {u v i j : Fin N} (hu : {u} ∈ T)
    (hv : {v} ∈ T) (huv : u ≠ v) (h : i = u ∧ j = v ∨ i = v ∧ j = u) : Parted T i j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨_, hu, by simp [Ne.symm huv]⟩, _, hv, by simp [huv]⟩
  · exact ⟨⟨_, hv, by simp [huv]⟩, _, hu, by simp [Ne.symm huv]⟩

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

/-- Along a run the relation on its pieces joins its ends. -/
theorem eqvGen_of_isRun {B : ℝ × ℝ → ℝ × ℝ → Prop} : ∀ {l : List (diagram w).Piece} {P Q : Pt w},
    IsRun w l P Q → (∀ x ∈ l, B ((diagram w).pieceTail x) ((diagram w).pieceHead x)) →
      Relation.EqvGen B (ptPos w P) (ptPos w Q)
  | [], _, _, h, _ => by
    obtain rfl : _ = _ := h
    exact .refl _
  | x :: l, P, Q, ⟨hx, hl⟩, hB => by
    have := hB x List.mem_cons_self
    rw [pieceTail_eq, pieceHead_eq, hx] at this
    exact (Relation.EqvGen.rel _ _ this).trans _ _ _
      (eqvGen_of_isRun hl fun z hz => hB z (List.mem_cons_of_mem _ hz))

/-- In a run the next piece starts at the head of a piece that is not the last. -/
theorem exists_next_of_isRun : ∀ {l : List (diagram w).Piece} {P Q : Pt w}, IsRun w l P Q →
    (∀ x ∈ l.dropLast, ∃ y ∈ l, headPt w x = tailPt w y) ∧
      ∀ y ∈ l, tailPt w y = P ∨ ∃ x ∈ l.dropLast, headPt w x = tailPt w y
  | [], _, _, _ => by simp
  | [x], _, _, ⟨hx, _⟩ => by simp [hx]
  | x :: y :: l, P, Q, ⟨hx, hl⟩ => by
    obtain ⟨h₁, h₂⟩ := exists_next_of_isRun (l := y :: l) hl
    rw [List.dropLast_cons_cons]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hl.1.symm⟩
      · exact (h₁ z hz).imp fun q hq => ⟨List.mem_cons_of_mem _ hq.1, hq.2⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact .inl hx
      · refine .inr ?_
        rcases h₂ z hz with e | ⟨q, hq, e⟩
        · exact ⟨x, List.mem_cons_self, e.symm⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- The steps of a closed walk are sides of its cycle. -/
theorem exists_side_walk {l : List ((diagram w).Piece × Bool)}
    (hclosed : ∀ j, (diagram w).stepEnd (walkOf w c l j) =
      (diagram w).stepStart (walkOf w c l (j + 1)))
    {x : (diagram w).Piece} {d : Bool} (hx : (x, d) ∈ (ladderPiece w c 5, false) :: l) :
    ∃ k, s((diagram w).stepStart (walkOf w c l k), (diagram w).stepStart (walkOf w c l (k + 1))) =
      s((diagram w).pieceTail x, (diagram w).pieceHead x) := by
  obtain ⟨k, hk⟩ := List.get_of_mem hx
  refine ⟨k, ?_⟩
  rw [← hclosed k, show walkOf w c l k = (x, d) from hk]
  exact (diagram w).stepEnds (x, d)

/-- Away from a walk round which two thicknesses differ the pigments part alike. -/
theorem parted_congr_off_walk {l : List ((diagram w).Piece × Bool)}
    (hclosed : ∀ j, (diagram w).stepEnd (walkOf w c l j) =
      (diagram w).stepStart (walkOf w c l (j + 1)))
    {g g' : (diagram w).Piece → ℕ}
    (hg : ∀ x, (g' x : ℤ) = g x + (diagram w).walkFlow (walkOf w c l) x)
    {u : Fin N} {κ κ' : (diagram w).Piece → Finset (Fin N)}
    (hκ : (diagram w).IsPigmentChange u g g' κ κ') {p : ℝ × ℝ}
    (hp : p ∉ Set.range fun j => (diagram w).stepStart (walkOf w c l j)) (i j : Fin N) :
    Parted ((diagram w).piecesAt κ' p) i j ↔ Parted ((diagram w).piecesAt κ p) i j := by
  classical
  refine iff_of_eq (congrArg (Parted · i j) (Set.ext fun S => exists_congr fun x =>
    and_congr_right fun hx => ?_))
  have e : κ' x = κ x := by
    have h0 : (g' x : ℤ) - g x = 0 := by
      rw [hg, (diagram w).walkFlow_of_notMem fun k ek => ?_, add_zero, sub_self]
      obtain ⟨q, hq⟩ := exists_side_walk hclosed (x := x) (d := (walkOf w c l k).2) (by
        rw [← ek]
        exact List.get_mem ((ladderPiece w c 5, false) :: l) k)
      refine hp ?_
      rcases Sym2.eq_iff.1 hq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hx with hx | hx
      exacts [⟨q, e₁.trans hx⟩, ⟨q + 1, e₂.trans hx⟩, ⟨q + 1, e₂.trans hx⟩, ⟨q, e₁.trans hx⟩]
    ext k
    have := hκ x k
    rw [h0, ite_self, add_zero] at this
    split_ifs at this <;> simp_all
  rw [e]

/-- The three kinds of points of a cycle round a bigon. -/
theorem mem_range_walk (h : IsBigon w r r' c c') {mid : List ((diagram w).Piece × Bool)}
    {L : List (Pt w)} (hmid : ∀ s ∈ mid, ∃ Q ∈ L, (diagram w).stepStart s = ptPos w Q) {p : ℝ × ℝ}
    (hp : p ∈ Set.range fun j =>
      (diagram w).stepStart (walkOf w c (roundSteps w c c' mid) j)) :
    ∃ Q, p = ptPos w Q ∧
      (Q ∈ [(.inr (c, 2) : Pt w), .inr (c, 3), .inr (c', 1)] ++ L ∨ ∃ x y,
        (x ∈ ladderPiece w c 7 :: betweenPieces w c c' (hi w c) ∨
          x ∈ ladderPiece w c 6 :: betweenPieces w c c' (lo w c)) ∧
        (y ∈ leftSide w c c' ∨ y ∈ rightSide w c c') ∧ headPt w x = tailPt w y ∧
        Q = headPt w x) := by
  obtain ⟨k, rfl⟩ := hp
  have hmem := List.get_mem ((ladderPiece w c 5, false) :: roundSteps w c c' mid) k
  generalize hs : walkOf w c (roundSteps w c c' mid) k = s
  rw [show ((ladderPiece w c 5, false) :: roundSteps w c c' mid).get k = s from hs] at hmem
  simp only [hs]
  rcases List.mem_cons.1 hmem with rfl | hmem
  · exact ⟨_, stepStart_false _, .inl (by
      simp [pts_ladderPiece, ladderPt, ladderTarget])⟩
  obtain ⟨x, d⟩ := s
  rcases IsBigon.mem_roundSteps.1 hmem with ⟨hd, hx⟩ | hx | ⟨hd, hx⟩
  · obtain rfl : d = true := hd
    rcases (exists_next_of_isRun h.isRun_left).2 x hx with e | ⟨q, hq, e⟩
    · exact ⟨_, stepStart_true _, .inl (by simp [e])⟩
    · rw [leftSide, List.dropLast_concat] at hq
      exact ⟨_, stepStart_true _, .inr ⟨q, x, .inl hq, .inl hx, e, e.symm⟩⟩
  · obtain ⟨Q, hQ, e⟩ := hmid _ hx
    exact ⟨Q, e, .inl (List.mem_append_right _ hQ)⟩
  · obtain rfl : d = false := hd
    rw [rightSide, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hx' : x ∈ (rightSide w c c').dropLast := by rwa [rightSide, List.dropLast_concat]
      obtain ⟨y, hy, e⟩ := (exists_next_of_isRun h.isRun_right).1 x hx'
      exact ⟨_, stepStart_false _, .inr ⟨x, y, .inr hx, .inr hy, e, rfl⟩⟩
    · exact ⟨_, stepStart_false _, .inl (by
        simp [pts_ladderPiece, ladderPt, ladderTarget])⟩

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The points of the two cycles. -/
theorem mem_range_walks {p : ℝ × ℝ} :
    (p ∈ Set.range (fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j)) →
      ∃ Q, p = ptPos w Q ∧
        (Q ∈ [(.inr (c, 2) : Pt w), .inr (c, 3), .inr (c', 1), .inr (c', 0)] ∨ ∃ x y,
          (x ∈ ladderPiece w c 7 :: betweenPieces w c c' (hi w c) ∨
            x ∈ ladderPiece w c 6 :: betweenPieces w c c' (lo w c)) ∧
          (y ∈ leftSide w c c' ∨ y ∈ rightSide w c c') ∧ headPt w x = tailPt w y ∧
          Q = headPt w x)) ∧
    (p ∈ Set.range (fun j => (diagram w).stepStart (walkOf w c (moveSteps w c c') j)) →
      ∃ Q, p = ptPos w Q ∧
        (Q ∈ [(.inr (c, 2) : Pt w), .inr (c, 3), .inr (c', 1), .inr (c', 0), .inr (c', 2),
            .inr (c', 3)] ∨ ∃ x y,
          (x ∈ ladderPiece w c 7 :: betweenPieces w c c' (hi w c) ∨
            x ∈ ladderPiece w c 6 :: betweenPieces w c c' (lo w c)) ∧
          (y ∈ leftSide w c c' ∨ y ∈ rightSide w c c') ∧ headPt w x = tailPt w y ∧
          Q = headPt w x)) := by
  constructor <;> intro hp
  · refine mem_range_walk h (mid := [(ladderPiece w c' 4, false)]) (L := [.inr (c', 0)])
      (fun s hs => ?_) hp
    obtain rfl := List.mem_singleton.1 hs
    exact ⟨_, List.mem_singleton_self _, (stepStart_false _).trans (by
      simp [pts_ladderPiece, ladderPt, ladderTarget])⟩
  · refine mem_range_walk h (mid := [(ladderPiece w c' 2, true), (ladderPiece w c' 5, true),
      (ladderPiece w c' 3, false)]) (L := [.inr (c', 0), .inr (c', 2), .inr (c', 3)])
      (fun s hs => ?_) hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;>
      simp [stepStart_true, stepStart_false, pts_ladderPiece, ladderPt, ladderSource, ladderTarget]

/-- A point of an event is on the cycle between the thick edges only at its two inner ends, and on
the other cycle also at the last split point. -/
theorem eventPoint_notMem_walks {d : Fin w.length} {t : Bool} (hd : wide w r' d = true)
    (h₁ : (d, t) ≠ (c, true)) (h₂ : (d, t) ≠ (c', false)) :
    eventPoint w (d, t) ∉
        Set.range (fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j)) ∧
      ((d, t) ≠ (c', true) → eventPoint w (d, t) ∉
        Set.range fun j => (diagram w).stepStart (walkOf w c (moveSteps w c c') j)) := by
  have interior : ∀ x y,
      (x ∈ ladderPiece w c 7 :: betweenPieces w c c' (hi w c) ∨
        x ∈ ladderPiece w c 6 :: betweenPieces w c c' (lo w c)) →
      (y ∈ leftSide w c c' ∨ y ∈ rightSide w c c') → headPt w x = tailPt w y →
      (.inr (d, if t then 3 else 0) : Pt w) ≠ headPt w x := by
    intro x y hx hy hxy e
    have h2 : (diagram w).pieceThickness r' (ladderPiece w d 2) = 2 := by
      simp [thickness_ladderPiece, hd]
    have hx' : x ∈ leftSide w c c' ∨ x ∈ rightSide w c c' :=
      hx.imp (fun q => List.mem_append_left _ q) fun q => List.mem_append_left _ q
    have he : tailPt w (ladderPiece w d 2) = headPt w x ∨
        headPt w (ladderPiece w d 2) = headPt w x := by
      rw [← e]
      cases t <;> simp [pts_ladderPiece, ladderPt, ladderSource, ladderTarget]
    rcases h.eq_of_side hx hy hxy (.inr (by simp [h2])) he with q | q
    · rw [q, h.thickness_side (.inr rfl) hx'] at h2
      omega
    · rw [q, h.thickness_side (.inr rfl) hy] at h2
      omega
  refine ⟨fun hp => ?_, fun h₃ hp => ?_⟩
  · obtain ⟨Q, e, hQ⟩ := h.mem_range_walks.1 hp
    obtain rfl := ptPos_injective w e
    rcases hQ with hQ | ⟨x, y, hx, hy, hxy, eQ⟩
    · cases t <;> simp at hQ h₁ h₂ <;> tauto
    · exact interior x y hx hy hxy eQ
  · obtain ⟨Q, e, hQ⟩ := h.mem_range_walks.2 hp
    obtain rfl := ptPos_injective w e
    rcases hQ with hQ | ⟨x, y, hx, hy, hxy, eQ⟩
    · cases t <;> simp at hQ h₁ h₂ h₃ <;> tauto
    · exact interior x y hx hy hxy eQ

variable {a : LevelColouring w N r} {κ : (diagram w).Piece → Finset (Fin N)}

/-- **The collapsed web parts no pigments on the cycle between the thick edges.** -/
theorem not_parted_middle
    (hκ : (diagram w).IsPigmentChange (a.1 c.succ (lo w c)) ((diagram w).pieceThickness r)
      (collapsed w c c' r') (pieceColour w N r a.1) κ)
    (h₀ : ∀ x, collapsed w c c' r' x = 0 → κ x = ∅) {p : ℝ × ℝ}
    (hp : p ∈ Set.range fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j))
    (i j : Fin N) : ¬ Parted ((diagram w).piecesAt κ p) i j := by
  classical
  set K := insert (a.1 c.succ (lo w c)) ({a.1 c.succ (hi w c)} : Finset (Fin N))
  have left : ∀ x ∈ leftSide w c c', κ x = K := fun x hx => by
    rw [(hκ.of_succ ((h.thickness_changes x).1 hx).1).2, (h.pieceColour_side (.inl rfl) a).1 hx]
  have right : ∀ x, x ∈ rightSide w c c' ∨ x = ladderPiece w c 5 → κ x = ∅ := fun x hx => by
    refine h₀ x ?_
    have e := ((h.thickness_changes x).2.1 hx).1
    rcases hx with hx | rfl
    · rw [h.thickness_side (.inl rfl) (.inr hx)] at e
      omega
    · simpa [thickness_ladderPiece, h.first] using e
  have side : ∀ x, x ∈ leftSide w c c' ∨ x ∈ rightSide w c c' → κ x = ∅ ∨ κ x = K := fun x hx =>
    hx.elim (fun hx => .inr (left x hx)) fun hx => .inl (right x (.inl hx))
  have absent : ∀ x, (diagram w).pieceThickness r' x = 0 → κ x = ∅ := fun x hx =>
    h₀ x (h.isThinning_collapsed.vanish x hx)
  have c2 : κ (ladderPiece w c 2) = K := by
    have hk : ∀ k : Fin 8, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 →
        ladderPiece w c 2 ≠ ladderPiece w c' k :=
      fun k _ e => h.ne ((ladderPiece_inj w).1 e).1
    have hn : ∀ x, x ∈ leftSide w c c' ∨ x ∈ rightSide w c c' → ladderPiece w c 2 ≠ x :=
      fun x hx e => by
        have := h.thickness_side (.inl rfl) hx
        rw [← e] at this
        simp [thickness_ladderPiece, h.first] at this
    obtain ⟨e, -⟩ := (h.thickness_changes _).2.2.2.2.2 (fun q => hn _ (.inl q) rfl)
      (fun q => hn _ (.inr q) rfl) (fun q => by simp [ladderPiece_inj] at q) hk
    have hd := a.2.2 c
    rw [if_pos h.first] at hd
    ext q
    have := hκ (ladderPiece w c 2) q
    rw [e, sub_self, ite_self, add_zero] at this
    have hq : q ∈ κ (ladderPiece w c 2) ↔ q ∈ pieceColour w N r a.1 (ladderPiece w c 2) := by
      split_ifs at this <;> simp_all
    rw [hq]
    simp only [pieceColour, ladderPiece, Sum.elim_inr, ladderColour, h.first, if_true,
      Matrix.cons_val, K]
    rcases hd.2 with e | e <;> rw [e] <;> simp [or_comm]
  have c'2 : κ (ladderPiece w c' 2) = K := by
    have hc : c.1 < c'.1 := h.lt
    rw [(hκ.of_succ ((h.thickness_changes _).2.2.1 (.inl rfl)).1).2]
    simp [pieceColour, ladderPiece, ladderColour, h.last, K, h.hi_eq,
      h.level_eq (.inl rfl) a (.inr rfl) (l := c'.castSucc) hc le_rfl]
  suffices key : ∀ S ∈ (diagram w).piecesAt κ p, S = ∅ ∨ S = K by
    rintro ⟨⟨S, hS, hi', hj⟩, T, hT, hj', -⟩
    rcases key S hS with rfl | rfl
    · simp at hi'
    · rcases key T hT with rfl | rfl
      · simp at hj'
      · exact hj hj'
  rintro S ⟨z, hz, rfl⟩
  obtain ⟨Q, rfl, hQ⟩ := h.mem_range_walks.1 hp
  rw [pieceTail_eq, pieceHead_eq, (ptPos_injective w).eq_iff, (ptPos_injective w).eq_iff] at hz
  by_cases h0 : (diagram w).pieceThickness r' z = 0
  · exact .inl (absent z h0)
  rcases hQ with hQ | ⟨x, y, hx, hy, hxy, rfl⟩
  swap
  · rcases h.eq_of_side hx hy hxy (.inr h0) hz with rfl | rfl
    · exact side _ (hx.imp (fun q => List.mem_append_left _ q) fun q => List.mem_append_left _ q)
    · exact side _ hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
  have hq : ∀ {d t}, Q = .inr (d, t) → ∃ k, z = ladderPiece w d k ∧
      ((ladderSource k).1 = t.1 + 4 ∨ (ladderTarget k).1 = t.1 + 4) := fun {d t} e =>
    hz.elim (fun q => eq_ladderPiece_of_pt (.inl ⟨q.trans e, rfl⟩))
      fun q => eq_ladderPiece_of_pt (.inr ⟨rfl, q.trans e⟩)
  rcases hQ with e | e | e | e <;> obtain ⟨k, rfl, hk⟩ := hq e <;>
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk <;>
    simp [thickness_ladderPiece, h.first', h.last'] at h0 <;>
    first
      | exact .inr c2
      | exact .inr c'2
      | exact .inl (right _ (.inr rfl))
      | (refine side _ (.inl ?_); simp [mem_leftSide]; done)
      | (refine side _ (.inr ?_); simp [mem_rightSide]; done)
      | exact .inl (h₀ _ (by
          simpa [thickness_ladderPiece, h.last] using
            ((h.thickness_changes _).2.2.2.2.1 rfl).1))

variable {s : Bool} {i j : Fin N}

/-- **The events at the three webs.**  Each has its two pigments parted at its points below, between
and above; those of the split point of the single edge, which lie apart, along the left side, as
those of a new pair. -/
theorem middle_events
    (hp : (diagram w).IsPigmentChange (a.1 c.succ (lo w c)) ((diagram w).pieceThickness r)
      (collapsed w c c' r') (pieceColour w N r a.1) κ)
    (hq : (diagram w).IsPigmentChange ((h.bigonEquiv (a, s)).1 c.succ (lo w c))
      ((diagram w).pieceThickness r') (collapsed w c c' r')
      (pieceColour w N r' (h.bigonEquiv (a, s)).1) κ)
    (h₀ : ∀ x, collapsed w c c' r' x = 0 → κ x = ∅) (hij : i ≠ j) :
    (∀ p, Parted ((diagram w).piecesAt κ p) i j →
      Parted ((diagram w).piecesAt (pieceColour w N r a.1) p) i j ∨
        Parted ((diagram w).piecesAt (pieceColour w N r' (h.bigonEquiv (a, s)).1) p) i j) ∧
    (∀ e ∈ colouringEvents w N r a i j,
      Parted ((diagram w).piecesAt (pieceColour w N r a.1) (eventPoint w e.2)) i j ∧
      Parted ((diagram w).piecesAt κ (eventPoint w (bigonRename c c' e.2))) i j ∧
      Parted ((diagram w).piecesAt (pieceColour w N r' (h.bigonEquiv (a, s)).1)
        (eventPoint w (bigonRename c c' e.2))) i j ∧
      ∀ B : ℝ × ℝ → ℝ × ℝ → Prop,
        (IsPositiveAt i j (w.get c).1.1 (a.1 c.succ) → ∀ x, (x ∈ leftSide w c c' ∨
          x = ladderPiece w c' 2) → B ((diagram w).pieceTail x) ((diagram w).pieceHead x)) →
        Relation.EqvGen B (eventPoint w e.2) (eventPoint w (bigonRename c c' e.2))) ∧
    (IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) →
      Parted ((diagram w).piecesAt (pieceColour w N r' (h.bigonEquiv (a, s)).1)
        (eventPoint w (c, true))) i j ∧
      Parted ((diagram w).piecesAt (pieceColour w N r' (h.bigonEquiv (a, s)).1)
        (eventPoint w (c', false))) i j ∧
      ∀ B : ℝ × ℝ → ℝ × ℝ → Prop,
        (∀ x ∈ leftSide w c c', B ((diagram w).pieceTail x) ((diagram w).pieceHead x)) →
        Relation.EqvGen B (eventPoint w (c, true)) (eventPoint w (c', false))) := by
  obtain ⟨hcm, hcd⟩ : (∀ k, (diagram w).stepEnd (walkOf w c (moveSteps w c c') k) =
        (diagram w).stepStart (walkOf w c (moveSteps w c c') (k + 1))) ∧
      ∀ k, (diagram w).stepEnd (walkOf w c (digonSteps w c c') k) =
        (diagram w).stepStart (walkOf w c (digonSteps w c c') (k + 1)) :=
    ⟨fun k => (h.closed_walks.1 k).1, fun k => (h.closed_walks.2 k).1⟩
  have offm := fun p => parted_congr_off_walk hcm h.collapsed_eq_move hp (p := p) (i := i) (j := j)
  have offd := fun p => parted_congr_off_walk hcd h.collapsed_eq hq (p := p) (i := i) (j := j)
  obtain ⟨P, Q, hP, hQ⟩ := h.colouringEvents_bigon a s hij
  refine ⟨fun p hpp => ?_, fun e he => ?_, fun hpos => ?_⟩
  · exact .inr ((offd p fun hr => h.not_parted_middle hp h₀ hr i j hpp).1 hpp)
  · have hA₀ := parted_of_mem_colouringEvents a hij he
    have hA₂ := parted_of_mem_colouringEvents (h.bigonEquiv (a, s)) hij
      (e := (e.1, bigonRename c c' e.2)) (by
        rw [hP, List.mem_append] at he
        rw [hQ]
        simp only [List.mem_append, mapEvents, List.mem_map]
        rcases he with he | he
        exacts [.inl (.inl ⟨e, he, rfl⟩), .inr ⟨e, he, rfl⟩])
    obtain ⟨f, d, t⟩ := e
    obtain ⟨rfl, hd, hpos⟩ := (mem_levelEvents_choicesOf i j hij (letter_lt w)
      (fun l => (isStep_iff w N r l _ _).2 (a.2.2 l)) f t d).1 he
    have hdc : d ≠ c' := fun e => by simp [e, h.last] at hd
    by_cases hec : (d, t) = (c, true)
    · simp only [Prod.mk.injEq] at hec
      obtain ⟨rfl, rfl⟩ := hec
      have hr : bigonRename d c' (d, true) = (c', true) := if_pos rfl
      simp only [hr] at hA₂ ⊢
      refine ⟨hA₀, (offd _ (h.eventPoint_notMem_walks h.last' (by simp [h.ne.symm])
        (by simp)).1).2 hA₂, hA₂, fun B hB => ?_⟩
      have hrun : IsRun w (leftSide w d c' ++ [ladderPiece w c' 2]) (.inr (d, 3))
          (.inr (c', 3)) :=
        h.isRun_left.append (by
          simp [IsRun, pts_ladderPiece, ladderPt, ladderSource, ladderTarget])
      have := eqvGen_of_isRun hrun fun x hx => hB (by simpa using hpos) x (by simpa using hx)
      simpa [eventPoint] using this
    · have hr : bigonRename c c' (d, t) = (d, t) := if_neg hec
      simp only [hr] at hA₂ ⊢
      have hd' : wide w r' d = true := by rw [h.wide_eq hdc]; exact hd
      have hno := h.eventPoint_notMem_walks hd' hec fun e => hdc (congrArg Prod.fst e)
      refine ⟨hA₀, (offm _ (hno.2 fun e => hdc (congrArg Prod.fst e))).2 hA₀, hA₂,
        fun B _ => .refl _⟩
  · rw [if_pos hpos] at hQ
    refine ⟨parted_of_mem_colouringEvents _ hij (e := (true, c, true)) (by simp [hQ]),
      parted_of_mem_colouringEvents _ hij (e := (false, c', false)) (by simp [hQ]), fun B hB => ?_⟩
    simpa [eventPoint] using eqvGen_of_isRun h.isRun_left hB

omit h in
/-- A web has exits along a cycle that runs once with and once against a present piece. -/
theorem exists_sides {t : (diagram w).State} (ht : wide w t c = true)
    {l : List ((diagram w).Piece × Bool)} (hl : (ladderPiece w c 7, true) ∈ l)
    (hclosed : ∀ j, (diagram w).stepEnd (walkOf w c l j) =
      (diagram w).stepStart (walkOf w c l (j + 1))) :
    (∃ k, ((diagram w).resolution t).netFlow ((diagram w).stepStart (walkOf w c l k))
        ((diagram w).stepStart (walkOf w c l (k + 1))) ≤ 0) ∧
      ∃ k, 0 ≤ ((diagram w).resolution t).netFlow ((diagram w).stepStart (walkOf w c l k))
        ((diagram w).stepStart (walkOf w c l (k + 1))) := by
  have hv : ∀ k, (k = 5 ∨ k = 7) → (diagram w).pieceThickness t (ladderPiece w c k) = 1 ∧
      ((diagram w).resolution t).netFlow ((diagram w).pieceTail (ladderPiece w c k))
        ((diagram w).pieceHead (ladderPiece w c k)) = 1 := fun k hk => by
    have h1 : (diagram w).pieceThickness t (ladderPiece w c k) = 1 := by
      rcases hk with rfl | rfl <;> simp [thickness_ladderPiece, ht]
    refine ⟨h1, ?_⟩
    erw [DrawnDiagram.netFlow_piece ((diagram w).isThinning_pieceThickness t)
      ((diagram w).isValidPiece_of_present (r := t) (by rw [h1]; exact one_ne_zero)), h1]
    rfl
  obtain ⟨k₀, hk₀⟩ := List.get_of_mem
    (List.mem_cons_self : (ladderPiece w c 5, false) ∈ (ladderPiece w c 5, false) :: l)
  obtain ⟨k₁, hk₁⟩ := List.get_of_mem (List.mem_cons_of_mem (ladderPiece w c 5, false) hl)
  refine ⟨⟨k₀, ?_⟩, ⟨k₁, ?_⟩⟩
  · rw [← hclosed, show walkOf w c l k₀ = _ from hk₀]
    simp only [DrawnDiagram.stepStart, DrawnDiagram.stepEnd, cond_false]
    rw [PlaneWeb.netFlow, ← neg_sub, ← PlaneWeb.netFlow, (hv 5 (.inl rfl)).2]
    omega
  · rw [← hclosed, show walkOf w c l k₁ = _ from hk₁]
    simp only [DrawnDiagram.stepStart, DrawnDiagram.stepEnd, cond_true]
    rw [(hv 7 (.inr rfl)).2]
    omega

/-- The move step has exits. -/
theorem hasExits_move : HasExits ((diagram w).resolution r) h.collapsedWeb
    fun j => (diagram w).stepStart (walkOf w c (moveSteps w c c') j) :=
  have e := exists_sides h.first (l := moveSteps w c c') (by
    simp [moveSteps, mem_roundSteps, mem_leftSide]) fun j => (h.closed_walks.1 j).1
  h.isCycleStep_move.hasExits_of_bottom e.1 e.2

/-- The digon step has exits. -/
theorem hasExits_digon : HasExits ((diagram w).resolution r') h.collapsedWeb
    fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j) :=
  have e := exists_sides h.first' (l := digonSteps w c c') (by
    simp [digonSteps, mem_roundSteps, mem_leftSide]) fun j => (h.closed_walks.2 j).1
  h.isCycleStep_digon.hasExits_of_bottom e.1 e.2

end IsBigon

end BraidDrawing

end GlFoam
