/-
The segments of a drawing of a code, cut near the crossings.
-/
import Canon.Lemmas.Diagram.Realization.FromDrawing
import Canon.LinkPoly.FoamEvaluation.Diagram

/-!
# Cutting a straight drawing near its crossings

A drawing of a code by straight segments has edges that follow the paths and diagonals through
the crossings.  Every diagonal is cut at the two points `ε` before and after the crossing, in the
parameter of the diagonal.  The middle pieces are the segments that cross.

* `GlFoam.Realisation.along`, `GlFoam.Realisation.along_eq`: where two edges meet.
* `GlFoam.Realisation.Piece`, `GlFoam.Realisation.pieceSucc`: the pieces and their successor.
* `GlFoam.Realisation.quad`: the parallelogram around a crossing.
-/

open Diagram Diagram.PD

namespace GlFoam.Realisation

variable {P : PD} {path : P.Dart → List (ℝ × ℝ)} (h : P.IsDrawing path) (o : P.Orientation)

/-- The vertex after a vertex of the drawing. -/
def next (w : DrawingVertex path o.out) : DrawingVertex path o.out :=
  vertexNext h o.out_edge o.out_opp w

/-- The vector of the edge that starts at a vertex. -/
def vec (w : DrawingVertex path o.out) : ℝ × ℝ :=
  vertexPoint (next h o w) - vertexPoint w

/-- The point at the position `s` of the edge that starts at a vertex. -/
def along (w : DrawingVertex path o.out) (s : ℝ) : ℝ × ℝ :=
  segPoint (vertexPoint w) (vertexPoint (next h o w)) s

/-- The vertex ends a path, so that its edge is a diagonal. -/
def IsPassage (w : DrawingVertex path o.out) : Prop :=
  ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length

/-- The crossing at which the path of a vertex arrives. -/
def crossingOf (w : DrawingVertex path o.out) : P.Crossing :=
  (P.edge (vertexCode w).1).1

/-- The vertex at which the diagonal of a dart begins. -/
def passage (d : P.Dart) : DrawingVertex path o.out :=
  passageVertex h o.out_edge o.out_opp d

/-- The edge ends where the next one begins. -/
theorem along_one (w : DrawingVertex path o.out) : along h o w 1 = along h o (next h o w) 0 := by
  simp [along, segPoint]

/-- An edge is the translate of a multiple of its vector. -/
theorem along_eq_add (w : DrawingVertex path o.out) (s : ℝ) :
    along h o w s = along h o w (1 / 2) + (s - 1 / 2) • vec h o w := by
  refine Prod.ext ?_ ?_ <;> simp [along, segPoint, vec] <;> ring

/-- A segment between two points of an edge consists of the points between them. -/
theorem mem_segment_along (w : DrawingVertex path o.out) {s t : ℝ} (hst : s ≤ t) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (along h o w s) (along h o w t)) :
    ∃ x ∈ Set.Icc s t, z = along h o w x := by
  rw [segment_eq_image] at hz
  obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hz
  refine ⟨(1 - a) * s + a * t, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  refine Prod.ext ?_ ?_ <;> simp [along, segPoint] <;> ring

/-- Two edges, their ends included, meet only in common ends, or as the two diagonals of a
crossing in their midpoints. -/
theorem along_eq {w w' : DrawingVertex path o.out} {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (heq : along h o w s = along h o w' s') :
    (w = w' ∧ s = s') ∨ ((s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1)) ∨
      (w ≠ w' ∧ IsPassage o w ∧ IsPassage o w' ∧ s = 1 / 2 ∧ s' = 1 / 2 ∧
        crossingOf o w' = crossingOf o w) := by
  have key : ∀ (v v' : DrawingVertex path o.out) (a a' : ℝ), a ∈ Set.Ico (0 : ℝ) 1 →
      a' ∈ Set.Ico (0 : ℝ) 1 → along h o v a = along h o v' a' → (v = v' ∧ a = a') ∨
        (v ≠ v' ∧ IsPassage o v ∧ IsPassage o v' ∧ a = 1 / 2 ∧ a' = 1 / 2 ∧
          crossingOf o v' = crossingOf o v) := by
    intro v v' a a' ha ha' e
    rcases eq_or_of_segPoint_eq h o.out_edge o.out_opp v v' ha ha' e with
      h1 | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact .inl h1
    · refine .inr ⟨?_, h3, h4, h1, h2, h5⟩
      rintro rfl
      revert h6
      generalize (P.edge (vertexCode v).1).2 = i
      revert i
      decide
  rcases hs.2.lt_or_eq with hs1 | rfl <;> rcases hs'.2.lt_or_eq with hs1' | rfl
  · rcases key w w' s s' ⟨hs.1, hs1⟩ ⟨hs'.1, hs1'⟩ heq with h1 | h1
    · exact .inl h1
    · exact .inr (.inr h1)
  · rw [along_one] at heq
    rcases key w _ s 0 ⟨hs.1, hs1⟩ ⟨le_rfl, one_pos⟩ heq with ⟨-, h1⟩ | ⟨-, -, -, -, h1, -⟩
    · exact .inr (.inl ⟨.inl h1, .inr rfl⟩)
    · norm_num at h1
  · rw [along_one] at heq
    rcases key _ w' 0 s' ⟨le_rfl, one_pos⟩ ⟨hs'.1, hs1'⟩ heq with ⟨-, h1⟩ | ⟨-, -, -, h1, -⟩
    · exact .inr (.inl ⟨.inr rfl, .inl h1.symm⟩)
    · norm_num at h1
  · exact .inr (.inl ⟨.inr rfl, .inr rfl⟩)

/-! ### The pieces -/

/-- The pieces: an edge of a path is one piece, a diagonal three. -/
abbrev Piece : Type :=
  {x : DrawingVertex path o.out × Fin 3 // x.2 = 0 ∨ IsPassage o x.1}

/-- Where a piece starts on its edge. -/
noncomputable def lower (ε : ℝ) (x : Piece (path := path) o) : ℝ :=
  ![0, 1 / 2 - ε, 1 / 2 + ε] x.1.2

open Classical in
/-- Where a piece ends on its edge. -/
noncomputable def upper (ε : ℝ) (x : Piece (path := path) o) : ℝ :=
  if IsPassage o x.1.1 then ![1 / 2 - ε, 1 / 2 + ε, 1] x.1.2 else 1

/-- The point at which a piece starts. -/
noncomputable def pieceStart (ε : ℝ) (x : Piece (path := path) o) : ℝ × ℝ :=
  along h o x.1.1 (lower o ε x)

/-- The point at which a piece ends. -/
noncomputable def pieceEnd (ε : ℝ) (x : Piece (path := path) o) : ℝ × ℝ :=
  along h o x.1.1 (upper o ε x)

/-- The middle piece of the diagonal of a dart. -/
def middle (d : P.Dart) : Piece (path := path) o :=
  ⟨(passage h o d, 1), .inr (not_lt_passageVertex h o.out_edge o.out_opp d)⟩

open Classical in
/-- The piece after a piece. -/
noncomputable def pieceSucc (x : Piece (path := path) o) : Piece (path := path) o :=
  if hx : IsPassage o x.1.1 ∧ x.1.2 ≠ 2 then ⟨(x.1.1, x.1.2 + 1), .inr hx.1⟩
  else ⟨(next h o x.1.1, 0), .inl rfl⟩

variable {o} in
/-- A piece starts before the end of its edge and before its own end. -/
theorem lower_lt_upper {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (x : Piece (path := path) o) :
    0 ≤ lower o ε x ∧ lower o ε x < upper o ε x ∧ upper o ε x ≤ 1 := by
  obtain ⟨⟨w, i⟩, hi⟩ := x
  unfold lower upper
  by_cases hw : IsPassage o w
  · simp only [if_pos hw]
    fin_cases i <;> simp <;> (repeat' constructor) <;> linarith
  · obtain rfl : i = 0 := hi.resolve_right hw
    simp [hw]

variable {o} in
/-- Two pieces of one edge have only ends in common. -/
theorem eq_end_of_common {ε : ℝ} (hε : 0 < ε) {x y : Piece (path := path) o}
    (hxy : x ≠ y) (hw : x.1.1 = y.1.1) {s : ℝ} (hx : s ∈ Set.Icc (lower o ε x) (upper o ε x))
    (hy : s ∈ Set.Icc (lower o ε y) (upper o ε y)) :
    (s = lower o ε x ∨ s = upper o ε x) ∧ (s = lower o ε y ∨ s = upper o ε y) := by
  obtain ⟨⟨w, i⟩, hi⟩ := x
  obtain ⟨⟨w', i'⟩, hi'⟩ := y
  obtain rfl : w = w' := hw
  have hii : i ≠ i' := fun e => hxy (Subtype.ext (by subst e; rfl))
  unfold lower upper at *
  by_cases hp : IsPassage o w
  · simp only [if_pos hp] at *
    fin_cases i <;> fin_cases i' <;> simp at hii hx hy ⊢ <;> obtain ⟨h1, h2⟩ := hx <;>
      obtain ⟨h3, h4⟩ := hy <;>
      first
        | (exfalso; linarith)
        | (refine ⟨?_, ?_⟩ <;> first | exact .inl (by linarith) | exact .inr (by linarith))
  · exact absurd ((hi.resolve_right hp).trans (hi'.resolve_right hp).symm) hii

variable {o} in
/-- An end of an edge that lies on a piece is an end of the piece. -/
theorem eq_end_of_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {x : Piece (path := path) o}
    {s : ℝ} (hs : s ∈ Set.Icc (lower o ε x) (upper o ε x)) (h01 : s = 0 ∨ s = 1) :
    s = lower o ε x ∨ s = upper o ε x := by
  obtain ⟨h1, h2, h3⟩ := lower_lt_upper hε hε' x
  rcases h01 with rfl | rfl
  · exact .inl (le_antisymm h1 hs.1)
  · exact .inr (le_antisymm hs.2 h3)

/-- Two pieces meet at most in a common end, unless they are the middle pieces of a crossing. -/
theorem piece_meet {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {x y : Piece (path := path) o}
    (hxy : x ≠ y)
    (hc : ¬(x.1.2 = 1 ∧ y.1.2 = 1 ∧ crossingOf o y.1.1 = crossingOf o x.1.1)) :
    segment ℝ (pieceStart h o ε x) (pieceEnd h o ε x) ∩
        segment ℝ (pieceStart h o ε y) (pieceEnd h o ε y) ⊆
      ({pieceStart h o ε x, pieceEnd h o ε x} : Set (ℝ × ℝ)) ∩
        {pieceStart h o ε y, pieceEnd h o ε y} := by
  rintro z ⟨hzx, hzy⟩
  have bx := lower_lt_upper hε hε' x
  have by' := lower_lt_upper hε hε' y
  obtain ⟨s, hs, rfl⟩ := mem_segment_along h o x.1.1 bx.2.1.le hzx
  obtain ⟨s', hs', he⟩ := mem_segment_along h o y.1.1 by'.2.1.le hzy
  suffices hend : (s = lower o ε x ∨ s = upper o ε x) ∧
      (s' = lower o ε y ∨ s' = upper o ε y) by
    refine ⟨?_, ?_⟩
    · rcases hend.1 with e | e <;> simp [pieceStart, pieceEnd, e]
    · rw [he]
      rcases hend.2 with e | e <;> simp [pieceStart, pieceEnd, e]
  rcases along_eq h o ⟨bx.1.trans hs.1, hs.2.trans bx.2.2⟩
      ⟨by'.1.trans hs'.1, hs'.2.trans by'.2.2⟩ he with
    ⟨hw, rfl⟩ | ⟨h1, h2⟩ | ⟨-, p, p', rfl, rfl, hcr⟩
  · exact eq_end_of_common hε hxy hw hs hs'
  · exact ⟨eq_end_of_bound hε hε' hs h1, eq_end_of_bound hε hε' hs' h2⟩
  · refine absurd ⟨?_, ?_, hcr⟩ hc
    · obtain ⟨⟨w, i⟩, hi⟩ := x
      simp only [lower, upper, if_pos p] at hs
      fin_cases i <;> simp at hs ⊢ <;> linarith
    · obtain ⟨⟨w, i⟩, hi⟩ := y
      simp only [lower, upper, if_pos p'] at hs'
      fin_cases i <;> simp at hs' ⊢ <;> linarith

/-- Different pieces start at different points. -/
theorem pieceStart_injective {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Function.Injective (pieceStart h o (ε := ε)) := by
  intro x y he
  have bx := lower_lt_upper hε hε' x
  have by' := lower_lt_upper hε hε' y
  rcases eq_or_of_segPoint_eq h o.out_edge o.out_opp x.1.1 y.1.1
      ⟨bx.1, bx.2.1.trans_le bx.2.2⟩ ⟨by'.1, by'.2.1.trans_le by'.2.2⟩ he with
    ⟨hw, hl⟩ | ⟨hl, -⟩
  · obtain ⟨⟨w, i⟩, hi⟩ := x
    obtain ⟨⟨w', i'⟩, hi'⟩ := y
    obtain rfl : w = w' := hw
    unfold lower at hl
    refine Subtype.ext (Prod.ext rfl ?_)
    fin_cases i <;> fin_cases i' <;> simp at hl ⊢ <;> linarith
  · obtain ⟨⟨w, i⟩, hi⟩ := x
    unfold lower at hl
    fin_cases i <;> simp at hl <;> linarith

/-- A piece ends where the next one starts. -/
theorem pieceStart_succ (ε : ℝ) (x : Piece (path := path) o) :
    pieceStart h o ε (pieceSucc h o x) = pieceEnd h o ε x := by
  obtain ⟨⟨w, i⟩, hi⟩ := x
  unfold pieceSucc
  split_ifs with hx
  · obtain ⟨hp, hi2⟩ := hx
    unfold pieceStart pieceEnd lower upper
    simp only [if_pos hp]
    fin_cases i <;> simp at hi2 ⊢
  · unfold pieceStart pieceEnd upper
    show along h o (next h o w) (lower o ε ⟨(next h o w, 0), .inl rfl⟩) = _
    rw [show lower o ε (⟨(next h o w, 0), .inl rfl⟩ : Piece (path := path) o) = 0 from rfl,
      ← along_one]
    congr 1
    by_cases hp : IsPassage o w
    · obtain rfl : i = 2 := by_contra fun h2 => hx ⟨hp, h2⟩
      simp [hp]
    · simp [hp]

/-- The successor of pieces is bijective. -/
theorem pieceSucc_bijective : Function.Bijective (pieceSucc h o) := by
  refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
  unfold pieceSucc at hxy
  split_ifs at hxy with hx hy hy <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at hxy
  · exact Subtype.ext (Prod.ext hxy.1 (add_right_cancel hxy.2))
  · obtain ⟨-, h2⟩ := hxy
    obtain ⟨-, h3⟩ := hx
    have key : ∀ i : Fin 3, i + 1 = 0 → i ≠ 2 → False := by decide
    exact (key _ h2 h3).elim
  · obtain ⟨-, h2⟩ := hxy
    obtain ⟨-, h3⟩ := hy
    have key : ∀ i : Fin 3, 0 = i + 1 → i ≠ 2 → False := by decide
    exact (key _ h2 h3).elim
  · obtain rfl' := vertexNext_injective h o.out_edge o.out_opp hxy.1
    refine Subtype.ext (Prod.ext rfl' ?_)
    by_cases hp : IsPassage o x.1.1
    · rw [by_contra fun h2 => hx ⟨hp, h2⟩, by_contra fun h2 => hy ⟨rfl' ▸ hp, h2⟩]
    · rw [x.2.resolve_right hp, y.2.resolve_right (rfl' ▸ hp)]

/-! ### The crossings -/

/-- The diagonal of a dart begins at a passage. -/
theorem isPassage_passage (d : P.Dart) : IsPassage o (passage h o d) :=
  not_lt_passageVertex h o.out_edge o.out_opp d

/-- The diagonal of a dart arrives at its crossing. -/
theorem crossingOf_passage (d : P.Dart) : crossingOf o (passage h o d) = d.1 := by
  show (P.edge (P.edge (inDart o.out d))).1 = d.1
  rw [P.edge_edge, inDart_fst]

/-- A passage is one of the two of its crossing. -/
theorem passage_cases {w : DrawingVertex path o.out} (hw : IsPassage o w) :
    w = passage h o (crossingOf o w, 0) ∨ w = passage h o (crossingOf o w, 1) := by
  have e := eq_passageVertex_of_not_lt h o.out_edge o.out_opp w hw
  rcases passageVertex_eq h o.out_edge o.out_opp (P.edge (vertexCode w).1) with
    ⟨-, e'⟩ | ⟨-, e'⟩
  · exact .inl (e.trans e')
  · exact .inr (e.trans e')

/-- The two passages of a crossing differ. -/
theorem passage_ne (c : P.Crossing) (i : ZMod 4) :
    passage h o (c, i) ≠ passage h o (c, i + 1) := by
  intro e
  have h2 := (passageVertex_inj h o.out_edge o.out_opp e).2
  have key : ∀ j : ZMod 4, ¬(j + 1 = j ∨ j + 1 = j + 2) := by decide
  exact key i h2

/-- The vector of the diagonal of a dart runs from the arriving end to the leaving one. -/
theorem vec_passage (d : P.Dart) : vec h o (passage h o d) =
    (path (P.opp (inDart o.out d))).headI - (path (inDart o.out d)).headI := by
  rw [vec, next, passage, vertexPoint_vertexNext_passageVertex,
    vertexPoint_passageVertex h o.out_edge o.out_opp]

/-- The centre of a crossing. -/
noncomputable def centre (c : P.Crossing) : ℝ × ℝ :=
  along h o (passage h o (c, 0)) (1 / 2)

/-- The midpoints of the diagonals are the centres. -/
theorem along_half {w : DrawingVertex path o.out} (hw : IsPassage o w) :
    along h o w (1 / 2) = centre h o (crossingOf o w) := by
  rcases passage_cases h o hw with e | e
  · exact congrArg (fun v => along h o v (1 / 2)) e
  · refine (congrArg (fun v => along h o v (1 / 2)) e).trans ?_
    generalize crossingOf o w = c
    have mid : ∀ d : P.Dart, along h o (passage h o d) (1 / 2) =
        (1 / 2 : ℝ) • ((path (P.opp d)).headI + (path d).headI) := by
      intro d
      have hsum : (path (P.opp (inDart o.out d))).headI + (path (inDart o.out d)).headI =
          (path (P.opp d)).headI + (path d).headI := by
        unfold inDart
        split_ifs
        · rw [P.opp_opp, add_comm]
        · rfl
      rw [← hsum, along, next, passage, vertexPoint_vertexNext_passageVertex,
        vertexPoint_passageVertex h o.out_edge o.out_opp]
      refine Prod.ext ?_ ?_ <;> simp [segPoint] <;> ring
    rw [centre, mid, mid]
    congr 1
    show (path (c, 1 + 2)).headI + (path (c, 1)).headI =
      (path (c, 0 + 2)).headI + (path (c, 0)).headI
    rw [show ((1 : ZMod 4) + 2) = 3 by decide, show ((0 : ZMod 4) + 2) = 2 by decide]
    rw [add_comm, ← h.corner_add c, add_comm]

/-- At a crossing the first arriving strand turns positively to the second. -/
theorem det2_vec_pos (c : P.Crossing) (k : ZMod 4) (hk : o.out (c, k) = false)
    (hk' : o.out (c, k + 1) = false) :
    0 < det2 (vec h o (passage h o (c, k))) (vec h o (passage h o (c, k + 1))) := by
  rw [vec_passage, vec_passage, inDart_of_out_eq_false hk, inDart_of_out_eq_false hk']
  have ht := h.corner_turn c
  have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  obtain rfl | rfl | rfl | rfl := cases4 k
  all_goals
    show 0 < det2 ((path (c, _ + 2)).headI - (path (c, _)).headI)
      ((path (c, _ + 1 + 2)).headI - (path (c, _ + 1)).headI)
    simp only [show (0 : ZMod 4) + 2 = 2 by decide, show (0 : ZMod 4) + 1 = 1 by decide,
      show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide, show (3 : ZMod 4) + 1 = 0 by decide]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    linarith

/-- Each crossing has a dart after which both strands arrive. -/
theorem exists_lowerLeft (c : P.Crossing) :
    ∃ k : ZMod 4, o.out (c, k) = false ∧ o.out (c, k + 1) = false := by
  have h2 : ∀ i, o.out (c, i + 2) = !o.out (c, i) := fun i => o.out_opp (c, i)
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) →
      ∃ k, f k = false ∧ f (k + 1) = false := by decide
  exact key (fun i => o.out (c, i)) h2

/-- The two diagonals of a crossing are transversal. -/
theorem det2_vec_ne_zero (c : P.Crossing) :
    det2 (vec h o (passage h o (c, 0))) (vec h o (passage h o (c, 1))) ≠ 0 := by
  obtain ⟨k, hk, hk'⟩ := exists_lowerLeft o c
  have hpos := det2_vec_pos h o c k hk hk'
  have e2 : passage h o (c, 2) = passage h o (c, 0) :=
    passageVertex_opp h o.out_edge o.out_opp (c, 0)
  have e3 : passage h o (c, 3) = passage h o (c, 1) :=
    passageVertex_opp h o.out_edge o.out_opp (c, 1)
  have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  obtain rfl | rfl | rfl | rfl := cases4 k
  all_goals
    simp only [show (0 : ZMod 4) + 1 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide, e2, e3] at hpos
    simp only [det2] at hpos ⊢
    intro h0
    linarith

/-- The parallelogram of the ends of the middle pieces at a crossing. -/
def quad (ε : ℝ) (c : P.Crossing) : Set (ℝ × ℝ) :=
  {z | ∃ x y : ℝ, |x| + |y| ≤ ε ∧
    z = centre h o c + x • vec h o (passage h o (c, 0)) + y • vec h o (passage h o (c, 1))}

/-- The parallelogram is convex. -/
theorem convex_quad (ε : ℝ) (c : P.Crossing) : Convex ℝ (quad h o ε c) := by
  rintro _ ⟨x, y, hxy, rfl⟩ _ ⟨x', y', hxy', rfl⟩ a b ha hb hab
  refine ⟨a * x + b * x', a * y + b * y', ?_, ?_⟩
  · have e1 := abs_add_le (a * x) (b * x')
    have e2 := abs_add_le (a * y) (b * y')
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at e1 e2
    have e3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hxy ha, mul_le_mul_of_nonneg_left hxy' hb]
  · obtain rfl : b = 1 - a := eq_sub_iff_add_eq'.2 hab
    module

/-- A point of a diagonal near the crossing lies in the parallelogram. -/
theorem along_mem_quad {ε : ℝ} {c : P.Crossing} {w : DrawingVertex path o.out}
    (hw : IsPassage o w) (hc : crossingOf o w = c) {s : ℝ} (hs : |s - 1 / 2| ≤ ε) :
    along h o w s ∈ quad h o ε c := by
  rw [along_eq_add, along_half h o hw, hc]
  rcases passage_cases h o hw with e | e <;> rw [hc] at e <;> subst e
  · exact ⟨s - 1 / 2, 0, by simpa using hs, by simp⟩
  · exact ⟨0, s - 1 / 2, by simpa using hs, by simp⟩

/-- A point of a diagonal in the parallelogram is at most `ε` from the crossing. -/
theorem abs_le_of_along_mem_quad {ε : ℝ} {c : P.Crossing} {w : DrawingVertex path o.out}
    (hw : IsPassage o w) (hc : crossingOf o w = c) {s : ℝ}
    (hz : along h o w s ∈ quad h o ε c) : |s - 1 / 2| ≤ ε := by
  obtain ⟨x, y, hxy, he⟩ := hz
  rw [along_eq_add, along_half h o hw, hc] at he
  have hd := det2_vec_ne_zero h o c
  generalize hu : vec h o (passage h o (c, 0)) = u at he hd
  generalize hv : vec h o (passage h o (c, 1)) = v at he hd
  rcases passage_cases h o hw with e | e <;> rw [hc] at e <;> subst e <;>
    simp only [hu, hv, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at he <;> obtain ⟨h1, h2⟩ := he <;> simp only [det2] at hd
  · have : (s - 1 / 2 - x) * (u.1 * v.2 - u.2 * v.1) = 0 := by
      linear_combination v.2 * h1 - v.1 * h2
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)]
    linarith [abs_nonneg y]
  · have : (s - 1 / 2 - y) * (u.1 * v.2 - u.2 * v.1) = 0 := by
      linear_combination u.1 * h2 - u.2 * h1
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)]
    exact (le_add_of_nonneg_left (abs_nonneg x)).trans hxy

end GlFoam.Realisation
