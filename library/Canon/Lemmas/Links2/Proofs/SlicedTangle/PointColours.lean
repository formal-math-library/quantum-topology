import Canon.Bridge.Proofs.Diagram.SlicedWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts

/-!
# Colours of slices are colours of points

The official sliced diagrams are rows of elementary pieces. The slices of their pieces need an end,
with a colour and a direction, for every point on the lines between the rows. Colours of the slices
themselves, which only have to agree where two slices meet, are no more than that: each of them
comes from colours of the points.

## Main results

* `Published2.Links.SlicedTangle.exists_toSlices_eq`: coloured slices of a chain of pieces are its
  slices for colours of the points.
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon IsPath recolour)
open Diagram (Elementary simpleEnds)
open Diagram.Sliced

universe u u'

variable {κ : Type u} {κ' : Type u'}

/-- Colours `c` of points, changed at the lower ends of the piece `P` to those of the line `s` below
the piece. -/
def lowerColours (P : Piece) (s : List (TangleEnd κ)) (c : ℕ × ℕ → TangleEnd κ) (x : ℕ × ℕ) :
    TangleEnd κ :=
  if h : x.2 < s.length then
    if x.1 = P.row + 1 ∧ simpleEnds P.left false ≤ x.2 then s[x.2] else c x
  else c x

variable {P : Piece} {dir : ℕ × ℕ → TangleEnd κ} {f : κ' → κ} {c : ℕ × ℕ → TangleEnd κ'}
  {s t : List (TangleEnd κ')} {v : List (Slice κ' (NoCoupon κ'))}

/-- Lifted slices of a piece are its slices for colours of the points. -/
theorem slices_lowerColours (h : IsPath s v t) (hv : recolour f v = P.slices dir)
    (hs : s.length = P.below.length) (ht : P.above.map c = t) :
    P.below.map (lowerColours P s c) = s ∧ P.slices (lowerColours P s c) = v ∧
      P.Oriented (lowerColours P s c) := by
  have hL : P.leftPoints.map (lowerColours P s c) = P.leftPoints.map c :=
    List.map_congr_left fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 hq
      simp [lowerColours, this.not_ge]
  have hR : P.rightPoints.map (lowerColours P s c) = P.rightPoints.map c :=
    List.map_congr_left fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      simp [lowerColours]
  have hU : ∀ a, lowerColours P s c (P.upperPoint a) = c (P.upperPoint a) := fun a => by
    simp [lowerColours, Piece.upperPoint]
  have hD : ∀ a, (ha : P.leftPoints.length + a < s.length) →
      lowerColours P s c (P.lowerPoint a) = s[P.leftPoints.length + a] := fun a ha => by
    have : P.leftPoints.length = simpleEnds P.left false := by simp [Piece.leftPoints]
    simp only [this] at ha ⊢
    simp [lowerColours, Piece.lowerPoint, ha]
  obtain ⟨L, hLe⟩ : ∃ L, P.leftPoints = L := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, P.rightPoints = R := ⟨_, rfl⟩
  simp only [Piece.below, Piece.above, Piece.Oriented, Piece.slices, Piece.gen, hLe, hRe] at *
  generalize lowerColours P s c = c₁ at *
  rcases hk : P.kind with _ | _ | _ | _ | _ <;>
    simp only [hk, Elementary.ends, List.range_succ, List.range_zero, List.map_append, List.map_nil,
      List.map_cons, List.nil_append, List.cons_append, List.length_append, List.length_cons,
      Option.toList_some, Option.toList_none, hL, hR, hU] at *
  case id =>
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    obtain rfl : s = t := h
    have := hD 0 (by omega)
    subst ht
    simp at this
    simp [this]
  case max =>
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 hv
    obtain ⟨l', a, r', rfl, hl, -, -⟩ := Canon.SlicedTangle.exists_of_colourStrands_eq_cap hx
    have hl : l'.length = L.length := by simpa using congrArg List.length hl
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := List.append_inj ht (by simp [hl])
    have h₀ := hD 0 (by simp [Slice.src, Generator.src])
    have h₁ := hD 1 (by simp [Slice.src, Generator.src])
    simp [Slice.src, Generator.src] at h₀ h₁ ⊢
    simp [h₀, h₁]
  case min =>
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 hv
    obtain ⟨l', a, r', rfl, hl, -, -⟩ := Canon.SlicedTangle.exists_of_colourStrands_eq_cup hx
    have hl : l'.length = L.length := by simpa using congrArg List.length hl
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hr⟩ := List.append_inj ht (by simp [hl])
    simp [Generator.tgt] at hr
    simp [Slice.src, Generator.src, hr]
  all_goals
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 hv
    obtain ⟨l', a, b, r', rfl, hl, -, -, -⟩ :=
      Canon.SlicedTangle.exists_of_colourStrands_eq_crossing hx
    have hl : l'.length = L.length := by simpa using congrArg List.length hl
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hr⟩ := List.append_inj ht (by simp [hl])
    have h₀ := hD 0 (by simp [Slice.src, Generator.src])
    have h₁ := hD 1 (by simp [Slice.src, Generator.src])
    simp [Slice.src, Generator.src, Generator.tgt] at h₀ h₁ hr ⊢
    simp [h₀, h₁, hr]

/-- Lifted slices of a piece lead to a line with as many ends as the line above the piece. -/
theorem length_of_isPath (h : IsPath s v t) (hv : recolour f v = P.slices dir)
    (hs : s.length = P.below.length) : t.length = P.above.length := by
  obtain ⟨j, l, e, r⟩ := P
  have key : ∀ {y : Slice κ (NoCoupon κ)} {k k' : ℕ}, recolour f v = [y] →
      y.src.length + k = y.tgt.length + k' → s.length + k = t.length + k' := by
    intro y k k' hv hy
    obtain ⟨x, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hv
    obtain ⟨rfl, rfl⟩ := h
    simpa [Canon.SlicedTangle.Slice.src_colourStrands, Canon.SlicedTangle.Slice.tgt_colourStrands]
      using hy
  cases e with
  | id =>
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    obtain rfl : s = t := h
    simpa [Piece.below, Piece.above, Elementary.ends] using hs
  | max =>
    have := key (k := 0) (k' := 2) hv (by
      simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]; omega)
    simp [Piece.below, Piece.above, Elementary.ends] at hs ⊢
    omega
  | min =>
    have := key (k := 2) (k' := 0) hv (by
      simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]; omega)
    simp [Piece.below, Piece.above, Elementary.ends] at hs ⊢
    omega
  | _ =>
    have := key (k := 0) (k' := 0) hv (by simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp [Piece.below, Piece.above, Elementary.ends] at hs ⊢
    omega

/-- The slices of a piece depend only on the colours of the points on its two lines. -/
theorem slices_congr {c c' : ℕ × ℕ → TangleEnd κ} (h : ∀ x ∈ P.below ++ P.above, c x = c' x) :
    P.slices c = P.slices c' ∧ (P.Oriented c ↔ P.Oriented c') := by
  have hl : P.leftPoints.map c = P.leftPoints.map c' :=
    List.map_congr_left fun x hx => h x (by simp [Piece.below, hx])
  have hr : P.rightPoints.map c = P.rightPoints.map c' :=
    List.map_congr_left fun x hx => h x (by simp [Piece.below, hx])
  have hlo : ∀ a < P.kind.ends false, c (P.lowerPoint a) = c' (P.lowerPoint a) := fun a ha =>
    h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.2 ha)))))
  have hup : ∀ a < P.kind.ends true, c (P.upperPoint a) = c' (P.upperPoint a) := fun a ha =>
    h _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_range.2 ha)))))
  simp only [Piece.slices, hl, hr]
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp_all [Piece.gen, Piece.Oriented, Elementary.ends]

/-- The piece `Q` is read after `P`: the lower ends of `P` are no longer on its lines. -/
def IsAfter (P Q : Piece) : Prop :=
  ∀ x ∈ Q.below ++ Q.above, x.1 = P.row + 1 → x.2 < simpleEnds P.left false

/-- **Colours of slices are colours of points**: a lift of the slices of a chain of pieces along a
change of colours consists of the slices of the pieces for colours of the points. -/
theorem exists_toSlices_eq [Nonempty κ'] : ∀ {l : List Piece} {L : List (ℕ × ℕ)},
    IsPieceChain L l [] → l.Pairwise IsAfter →
    ∀ {s : List (TangleEnd κ')} {v : List (Slice κ' (NoCoupon κ'))}, IsPath s v [] →
      recolour f v = toSlices dir l → s.length = L.length →
      ∃ c, L.map c = s ∧ toSlices c l = v ∧ ∀ P ∈ l, P.Oriented c
  | [], L, hL, _, s, v, h, hv, hs => by
    obtain rfl : L = [] := hL
    obtain rfl : s = [] := List.length_eq_zero_iff.1 hs
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    exact ⟨fun _ => (Classical.arbitrary κ', true), rfl, rfl, by simp⟩
  | P :: l, L, ⟨hL, hl⟩, hp, s, v, h, hv, hs => by
    subst hL
    obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨m, h₁, h₂⟩ := Canon.SlicedTangle.isPath_append_iff.1 h
    rw [List.pairwise_cons] at hp
    obtain ⟨c, hc, rfl, ho⟩ := exists_toSlices_eq hl hp.2 h₂ hv₂ (length_of_isPath h₁ hv₁ hs)
    obtain ⟨h₃, h₄, h₅⟩ := slices_lowerColours h₁ hv₁ hs hc
    have hQ : ∀ Q ∈ l, Q.slices (lowerColours P s c) = Q.slices c ∧
        (Q.Oriented (lowerColours P s c) ↔ Q.Oriented c) := fun Q hQ =>
      slices_congr fun x hx => by
        have := hp.1 Q hQ x hx
        simp only [lowerColours]
        split_ifs with h h'
        · exact absurd (this h'.1) h'.2.not_gt
        · rfl
        · rfl
    refine ⟨_, h₃, ?_, List.forall_mem_cons.2 ⟨h₅, fun Q hQ' => (hQ Q hQ').2.2 (ho Q hQ')⟩⟩
    rw [toSlices, List.flatMap_cons, h₄, List.flatMap_congr fun Q hQ' => (hQ Q hQ').1]
    rfl

/-- The points on the lower line of a row that are on the two lines of a piece lie to the left of
the pieces on the right of it. -/
theorem fst_le_and {x : ℕ × ℕ} (hx : x ∈ P.below ++ P.above) : x.1 ≤ P.row + 1 ∧
    (x.1 = P.row + 1 → x.2 < simpleEnds (P.left ++ [P.kind]) false) := by
  have : simpleEnds (P.left ++ [P.kind]) false = simpleEnds P.left false + P.kind.ends false := by
    simp [simpleEnds]
  rw [this]
  simp only [Piece.below, Piece.above, Piece.leftPoints, Piece.rightPoints, Piece.lowerPoint,
    Piece.upperPoint, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) |
    (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> simp <;> omega

/-- The pieces of a row are read in order. -/
theorem pairwise_rowPieces (j : ℕ) : ∀ s s₁ : List Elementary,
    (rowPieces j s₁ s).Pairwise IsAfter
  | [], _ => List.Pairwise.nil
  | e :: s, s₁ => by
    rw [rowPieces, List.pairwise_append]
    refine ⟨pairwise_rowPieces j s _, List.pairwise_singleton _ _, fun P hP Q hQ x hx h => ?_⟩
    obtain rfl := List.mem_singleton.1 hQ
    obtain ⟨h₁, h₂, h₃⟩ := mem_rowPieces hP
    obtain ⟨l, hl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ s) ⟨_, h₂⟩ h₃
    have := (fst_le_and hx).2 (h.trans (by rw [h₁]))
    rw [← hl, simpleEnds, List.map_append, List.sum_append]
    exact this.trans_le (Nat.le_add_right _ _)

/-- The pieces of a word are read in order. -/
theorem pairwise_wordPieces : ∀ (w : List (List Elementary)) (j : ℕ),
    (wordPieces j w).Pairwise IsAfter
  | [], _ => List.Pairwise.nil
  | s :: w, j => by
    rw [wordPieces, List.pairwise_append]
    refine ⟨pairwise_wordPieces w _, pairwise_rowPieces j s _, fun P hP Q hQ x hx h => ?_⟩
    have h₁ := (mem_wordPieces hP).1
    have h₂ := (mem_rowPieces hQ).1
    have h₃ := (fst_le_and hx).1
    omega

end Published2.Links.SlicedTangle
