import Canon.Lemmas.BorderedKnot.Invariance.Topology.DerivedMoves
import Canon.Lemmas.Links2.Proofs.Diagram.TuraevMoves
import Canon.Published2.LayeredTangle.Isotopy

/-!
# The moves of pieces generate isotopy

The proofs about bordered knot algebras read an oriented tangle diagram from the top down as a word
of pieces with positions and list the local moves of such words (`BorderedKnot.PieceMove`).
Officially a diagram is a sequence of layers, from the bottom up, and two diagrams are isotopic when
Turaev's moves join them (`Published2.LayeredTangle.TuraevMove`).  Both lists of moves generate the
same relation: two diagrams with the same ends are isotopic exactly if their words of pieces are
joined by moves of pieces, through words that fit between these ends.

## Main definitions

* `Published2.Links.BorderedMoves.pieces`: the word of pieces of a layered diagram.

## Main results

* `Published2.Links.BorderedMoves.windowEquiv_iff`
-/

open Diagram Diagram.Layered Diagram.Layered.Piece Diagram.Layered.Layer

namespace Published2.Links.BorderedMoves

open _root_.BorderedKnot LayeredIsotopy LayeredTangle

variable {A A' M M' : List (Layer Bool PEmpty.{1})} {a b s t u v : List Bool}
  {w w' x y : List BorderedKnot.Piece}

/-- The kind of a piece of a layer, and the direction of its left leg if it is a cap. -/
def kind : Layered.Piece Bool PEmpty.{1} → Elementary × Bool
  | .inr (.inl x) => (.max, !x)
  | .inr (.inr (.inl _)) => (.min, false)
  | .inr (.inr (.inr (_, _, o))) => (if o then .crossPos else .crossNeg, false)

/-- The word of pieces of a layered diagram, from the top down. -/
def pieces (A : List (Layer Bool PEmpty.{1})) : List BorderedKnot.Piece :=
  (A.map fun l => ((kind l.2.1).1, l.1.length + 1, (kind l.2.1).2)).reverse

theorem pieces_append (A A' : List (Layer Bool PEmpty.{1})) :
    pieces (A ++ A') = pieces A' ++ pieces A := by
  simp [pieces]

theorem pieces_whisker (p q : List Bool) (A : List (Layer Bool PEmpty.{1})) :
    pieces (A.map (whisker p q)) = (pieces A).map (Piece.shift p.length) := by
  simp [pieces, whisker, Piece.shift, Function.comp_def, List.map_reverse, add_assoc]

/-! ### The diagram of a word of pieces -/

/-- The layer of a piece below the line `t`. -/
def layerBelow (t : List Bool) (x : BorderedKnot.Piece) : Layer Bool PEmpty.{1} :=
  (t.take (x.2.1 - 1),
    match x.1 with
    | .crossPos => cross (t.getD x.2.1 true) (t.getD (x.2.1 - 1) true) true
    | .crossNeg => cross (t.getD x.2.1 true) (t.getD (x.2.1 - 1) true) false
    | .min => cup (t.getD (x.2.1 - 1) true)
    | _ => cap !x.2.2,
    t.drop (x.2.1 - 1 + x.1.ends true))

/-- The layered diagram of a word of pieces below the line `t`. -/
def layersBelow (t : List Bool) : List BorderedKnot.Piece → List (Layer Bool PEmpty.{1})
  | [] => []
  | x :: w => layersBelow ((layerBelow t x).dom not PEmpty.elim) w ++ [layerBelow t x]

/-- The piece `x` is that of the layer `l`. -/
def IsPieceOf (x : BorderedKnot.Piece) (l : Layer Bool PEmpty.{1}) : Prop :=
  x.1 = (kind l.2.1).1 ∧ x.2.1 = l.1.length + 1 ∧ (x.1 = .max → x.2.2 = (kind l.2.1).2)

theorem layerBelow_eq {x : BorderedKnot.Piece} {l : Layer Bool PEmpty.{1}} (h : IsPieceOf x l) :
    layerBelow (l.cod not PEmpty.elim) x = l := by
  obtain ⟨he, hc, hu⟩ := h
  obtain ⟨e, c, u⟩ := x
  obtain ⟨p, g | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact g.elim
  all_goals
    obtain rfl : c = p.length + 1 := hc
  · obtain rfl : e = .max := he
    obtain rfl : u = !x := hu rfl
    simp [layerBelow, Layer.cod, Piece.cod, cap, Elementary.ends]
  · obtain rfl : e = .min := he
    simp [layerBelow, Layer.cod, Piece.cod, cup, Elementary.ends, List.drop_append]
  · cases o
    · obtain rfl : e = .crossNeg := he
      simp [layerBelow, Layer.cod, Piece.cod, cross, Elementary.ends, List.drop_append]
    · obtain rfl : e = .crossPos := he
      simp [layerBelow, Layer.cod, Piece.cod, cross, Elementary.ends, List.drop_append]

theorem exists_layer {x : BorderedKnot.Piece} (h : x.nextLine t = some s) :
    ∃ l, IsPieceOf x l ∧ l.cod not PEmpty.elim = t ∧ l.dom not PEmpty.elim = s := by
  obtain ⟨e, c, u⟩ := x
  have key : ∀ {a b r}, t.drop (c - 1) = a :: b :: r → 1 ≤ c →
      c = (t.take (c - 1)).length + 1 ∧ t.take (c - 1) ++ [a, b] ++ r = t := by
    intro a b r hr hc
    have := congrArg List.length hr
    simp at this
    exact ⟨by simp; omega, by simp [← hr]⟩
  cases e <;> simp only [Piece.nextLine] at h
  case id => simp at h
  case max =>
    obtain ⟨hc, rfl⟩ : (1 ≤ c ∧ c ≤ t.length + 1) ∧ _ = s := by simpa using h
    refine ⟨(t.take (c - 1), cap !u, t.drop (c - 1)), ⟨rfl, ?_, by simp [kind, cap]⟩, ?_, ?_⟩ <;>
      simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom, cap]
    omega
  all_goals
    split at h <;> simp at h
    rename_i a b r hr
  · obtain ⟨hc, ht⟩ := key hr h.1
    exact ⟨(_, cross b a true, r), ⟨rfl, hc, by simp⟩, ht,
      by simp [← h.2, Layer.dom, Piece.dom, cross]⟩
  · obtain ⟨hc, ht⟩ := key hr h.1
    exact ⟨(_, cross b a false, r), ⟨rfl, hc, by simp⟩, ht,
      by simp [← h.2, Layer.dom, Piece.dom, cross]⟩
  · obtain ⟨⟨hc, rfl⟩, rfl⟩ := h
    obtain ⟨hc, ht⟩ := key hr hc
    exact ⟨(_, cup a, r), ⟨rfl, hc, by simp⟩, ht, by simp [Layer.dom, Piece.dom, cup]⟩

theorem isPath_layersBelow (h : lineAfter w t = some s) :
    IsPath not PEmpty.elim PEmpty.elim s (layersBelow t w) t := by
  induction w generalizing t with
  | nil => exact (Option.some.inj h).symm
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨m, hx, hw⟩ := h
    obtain ⟨l, hl, rfl, rfl⟩ := exists_layer hx
    rw [layersBelow, layerBelow_eq hl]
    exact isPath_append.2 ⟨_, ih hw, rfl, rfl⟩

theorem layersBelow_pieces (h : IsPath not PEmpty.elim PEmpty.elim s A t) :
    layersBelow t (pieces A) = A := by
  induction A using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton A l ih =>
    obtain ⟨m, hA, rfl, rfl⟩ := isPath_append.1 h
    rw [pieces_append]
    change layersBelow _ (pieces A) ++ [_] = _
    rw [layerBelow_eq ⟨rfl, rfl, fun _ => rfl⟩, ih hA]

theorem layersBelow_append (h : lineAfter w t = some s) (w' : List BorderedKnot.Piece) :
    layersBelow t (w ++ w') = layersBelow s w' ++ layersBelow t w := by
  induction w generalizing t with
  | nil => obtain rfl := Option.some.inj h; simp [layersBelow]
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨m, hx, hw⟩ := h
    obtain ⟨l, hl, rfl, rfl⟩ := exists_layer hx
    rw [List.cons_append, layersBelow, layersBelow, layerBelow_eq hl, ih hw, List.append_assoc]

/-! ### Moves of pieces are moves of layers -/

/-- Turaev's local moves: those of regular isotopy and the first Reidemeister move. -/
def Isotopy (M M' : List (Layer Bool PEmpty.{1})) : Prop :=
  Move not PEmpty.elim PEmpty.elim M M' ∨ KinkMove not M M'

theorem length_dom_cod (g : Layered.Piece Bool PEmpty.{1}) :
    (g.dom not PEmpty.elim).length = (kind g).1.ends false ∧
      (g.cod not PEmpty.elim).length = (kind g).1.ends true := by
  obtain g | x | x | ⟨x, y, o⟩ := g
  · exact g.elim
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl⟩

theorem layersBelow_pair {x x' : BorderedKnot.Piece} {l l' : Layer Bool PEmpty.{1}}
    (hl : IsPieceOf x l) (hl' : IsPieceOf x' l')
    (h : l'.cod not PEmpty.elim = l.dom not PEmpty.elim) (ht : l.cod not PEmpty.elim = t) :
    layersBelow t [x, x'] = [l', l] := by
  rw [← ht, layersBelow, layersBelow, layerBelow_eq hl, ← h, layerBelow_eq hl']
  rfl

/-- Two pieces that change their heights are two layers that change their order. -/
theorem generated_commute {x x' : BorderedKnot.Piece} (hx : x.nextLine t = some u)
    (hx' : x'.nextLine u = some s) (h : x.2.1 + x.1.ends false ≤ x'.2.1) :
    Generated not PEmpty.elim PEmpty.elim Isotopy s t (layersBelow t [x, x'])
      (layersBelow t [(x'.1, x'.2.1 + x.1.ends true - x.1.ends false, x'.2.2), x]) := by
  obtain ⟨⟨p, g, q⟩, hl, rfl, rfl⟩ := exists_layer hx
  obtain ⟨⟨p', g', q'⟩, hl', e, rfl⟩ := exists_layer hx'
  obtain ⟨hg, hg'⟩ := length_dom_cod g
  simp only [hl.1, hl.2.1, hl'.2.1, ← hg, ← hg'] at h ⊢
  obtain ⟨m, rfl, rfl⟩ : ∃ m, p' = p ++ g.dom not PEmpty.elim ++ m ∧
      q = m ++ g'.cod not PEmpty.elim ++ q' := by
    simp only [Layer.cod, Layer.dom, List.append_assoc p'] at e
    rcases List.append_eq_append_iff.1 e with ⟨m, h', e⟩ | ⟨m, rfl, rfl⟩
    · have := congrArg List.length h'
      obtain rfl : m = [] := by
        simp at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨[], by simpa using h'.symm, by simpa using e.symm⟩
    · exact ⟨m, rfl, by simp⟩
  rw [show (p ++ g.dom not PEmpty.elim ++ m).length + 1 + (g.cod not PEmpty.elim).length -
      (g.dom not PEmpty.elim).length = (p ++ g.cod not PEmpty.elim ++ m).length + 1 by simp; omega,
    layersBelow_pair hl hl' e rfl, layersBelow_pair
      (x := (x'.1, (p ++ g.cod not PEmpty.elim ++ m).length + 1, x'.2.2))
      (l := (p ++ g.cod not PEmpty.elim ++ m, g', q'))
      (l' := (p, g, m ++ g'.dom not PEmpty.elim ++ q')) ⟨hl'.1, rfl, hl'.2.2⟩ hl ?_ ?_]
  · refine .symm (.of_replaces ⟨[], [], _, _, p, q', .inl (.inl ⟨g, g', m, rfl, rfl⟩), ?_, ?_⟩
      ?_ ?_) <;> simp [whisker, IsPath, Layer.dom, Layer.cod]
  all_goals simp [Layer.dom, Layer.cod]

/-- A curl at a cap is taken away, by a zig-zag and the first Reidemeister move. -/
theorem generated_curl (u o : Bool) : Generated not PEmpty.elim PEmpty.elim Isotopy [!u, u] []
    [([], cross (!u) u o, []), ([], cap !u, [])] [([], cap u, [])] := by
  refine .trans (M' := [([!u], cup u, [u]), ([], cap u, [!u, u]), ([], cross (!u) u o, []),
      ([], cap !u, [])]) (.symm (.of_replaces ⟨[], [([], cross (!u) u o, []), ([], cap !u, [])],
        _, _, [], [u], .inl (.inr (.inr (.inl ⟨u, rfl, rfl⟩))), by simp [whisker], by simp⟩ ?_ ?_))
    (.trans (M' := [([!u], cup u, [u]), ([!u, u], cross (!u) u o, []), ([], cap u, [u, !u]),
      ([], cap !u, [])]) (.of_replaces ⟨[([!u], cup u, [u])], [([], cap !u, [])], _, _, [], [],
        .inl (.inl ⟨cap u, cross (!u) u o, [], rfl, rfl⟩), ?_, ?_⟩ ?_ ?_)
    (.trans (M' := [([!u], cup u, [u]), ([!u, u], cross (!u) u o, []), ([!u, u], cap !u, []),
      ([], cap u, [])]) (.of_replaces ⟨[([!u], cup u, [u]), ([!u, u], cross (!u) u o, [])], [],
        _, _, [], [], .inl (.inl ⟨cap u, cap !u, [], rfl, rfl⟩), ?_, ?_⟩ ?_ ?_)
    (.trans (M' := [([!u, u], cup u, []), ([!u], cross u u (!o), [!u]), ([!u, u], cap !u, []),
      ([], cap u, [])]) (.symm (.of_replaces ⟨[], [([!u, u], cap !u, []), ([], cap u, [])],
        _, _, [!u], [], .inl (.inr (.inr (.inr (.inr (.inl ⟨u, u, !o, rfl, rfl⟩))))), ?_, ?_⟩ ?_
        ?_))
    (.of_replaces ⟨[], [([], cap u, [])], _, _, [!u], [], .inr ⟨u, !o, rfl, rfl⟩, ?_, ?_⟩ ?_
      ?_)))) <;>
  simp [whisker, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cup, cap]

theorem nextLine_shift {x : BorderedKnot.Piece} (hx : 1 ≤ x.2.1) (p r : List Bool) :
    (x.shift p.length).nextLine (p ++ r) = (x.nextLine r).map (p ++ ·) := by
  obtain ⟨e, c, a⟩ := x
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, (Nat.sub_add_cancel hx).symm⟩
  cases e <;> simp only [Piece.shift, Piece.nextLine, ← add_assoc, Nat.add_sub_cancel,
    List.take_length_add_append, List.drop_length_add_append]
  · rfl
  · rcases List.drop c r with _ | ⟨a, _ | ⟨b, q⟩⟩ <;> simp
  · rcases List.drop c r with _ | ⟨a, _ | ⟨b, q⟩⟩ <;> simp
  · by_cases h : c ≤ r.length <;> simp [h, add_assoc]
  · rcases List.drop c r with _ | ⟨a, _ | ⟨b, q⟩⟩ <;> simp

theorem one_le (h : lineAfter w t = some s) {x : BorderedKnot.Piece} (hx : x ∈ w) :
    ∃ k, x.2.1 = k + 1 := by
  induction w generalizing t with
  | nil => simp at hx
  | cons y w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨m, hy, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨l, hl, -⟩ := exists_layer hy
      exact ⟨_, hl.2.1⟩
    · exact ih h hx

/-- A move of pieces at the left end is a move at any place. -/
theorem generated_window {k : ℕ} (hne : x ≠ []) (h1 : ∀ z ∈ x, 1 ≤ z.2.1)
    (hx : lineAfter (x.map (Piece.shift k)) t = some s)
    (h : ∀ r m, lineAfter x r = some m → ∃ a b q M M', r = b ++ q ∧
      Generated not PEmpty.elim PEmpty.elim Isotopy a b M M' ∧ pieces M = x ∧ pieces M' = y) :
    ∃ s, Generated not PEmpty.elim PEmpty.elim Isotopy s t
      (layersBelow t (x.map (Piece.shift k))) (layersBelow t (y.map (Piece.shift k))) := by
  obtain ⟨p, r, rfl, rfl⟩ : ∃ p r, t = p ++ r ∧ k = p.length := by
    obtain ⟨z, x, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.map_cons, lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨m, hz, -⟩ := hx
    obtain ⟨l, ⟨-, hl, -⟩, rfl, -⟩ := exists_layer hz
    have hl : k + z.2.1 = l.1.length + 1 := hl
    have := h1 z (.head _)
    exact ⟨l.1.take k, l.1.drop k ++ (l.2.1.cod not PEmpty.elim ++ l.2.2),
      by simp [Layer.cod, ← List.append_assoc], by simp; omega⟩
  have key : ∀ (x : List BorderedKnot.Piece) (r : List Bool), (∀ z ∈ x, 1 ≤ z.2.1) →
      lineAfter (x.map (Piece.shift p.length)) (p ++ r) = (lineAfter x r).map (p ++ ·) := by
    intro x
    induction x with
    | nil => simp
    | cons z x ih =>
      intro r h1
      rw [List.map_cons, lineAfter_cons, lineAfter_cons, nextLine_shift (h1 z (.head _))]
      cases z.nextLine r with
      | none => rfl
      | some m => exact ih m fun z hz => h1 z (.tail _ hz)
  rw [key x r h1, Option.map_eq_some_iff] at hx
  obtain ⟨m, hm, -⟩ := hx
  obtain ⟨a, b, q, M, M', rfl, hM, rfl, rfl⟩ := h r m hm
  have := hM.inside (p := p) (q := q) (B := []) (C := []) rfl rfl
  rw [← pieces_whisker p q, ← pieces_whisker p q, ← List.append_assoc,
    layersBelow_pieces (isPath_whisker p q hM.1), layersBelow_pieces (isPath_whisker p q hM.2.1)]
  exact ⟨_, by simpa using this⟩

/-- The two sides of a move of pieces are isotopic diagrams, below every line on which they fit. -/
theorem exists_generated (h : PieceMove x y) (hx : lineAfter x t = some s) :
    ∃ s, Generated not PEmpty.elim PEmpty.elim Isotopy s t (layersBelow t x) (layersBelow t y) := by
  have h1 := fun x => one_le (x := x) hx
  cases h with
  | commute e e' c d u u' hd he he' =>
    simp only [lineAfter_cons, Option.bind_eq_some_iff] at hx
    obtain ⟨m, h, m', h', -⟩ := hx
    exact ⟨_, generated_commute h h' hd⟩
  | zig c u =>
    obtain ⟨k, rfl⟩ := h1 (.min, c, false) (by simp)
    refine generated_window (x := [(.max, 2, u), (.min, 1, false)]) (y := []) (by simp) (by simp)
      hx fun r m h => ?_
    rcases r with _ | ⟨a, q⟩ <;> simp [lineAfter_cons, Piece.nextLine] at h
    obtain rfl : u = !a := by by_contra h'; simp [h'] at h
    refine ⟨[a], [a], q, _, _, rfl, .of_move (.inl (.inr (.inl ⟨a, rfl, rfl⟩))) ?_ ?_, rfl, rfl⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  | zag c u =>
    obtain ⟨k, rfl⟩ := h1 (.max, c, u) (by simp)
    refine generated_window (x := [(.max, 1, u), (.min, 2, false)]) (y := []) (by simp) (by simp)
      hx fun r m h => ?_
    rcases r with _ | ⟨a, q⟩ <;> simp [lineAfter_cons, Piece.nextLine] at h
    obtain rfl : a = u := by by_contra h'; simp [h'] at h
    refine ⟨[a], [a], q, _, _, rfl, .of_move (.inl (.inr (.inr (.inl ⟨!a, rfl, rfl⟩)))) ?_ ?_,
      ?_, rfl⟩ <;>
      simp [pieces, kind, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap]
  | tridentMax o c u =>
    obtain ⟨k, rfl⟩ := h1 (Piece.crossing o c) (by simp)
    refine generated_window (x := [(.max, 2, u), Piece.crossing o 1])
      (y := [(.max, 1, u), Piece.crossing (!o) 2]) (by simp) (by simp [Piece.crossing]) hx
      fun r m h => ?_
    rcases r with _ | ⟨a, q⟩
    · simp [lineAfter_cons, Piece.nextLine] at h
    refine ⟨[u, a, !u], [a], q, _, _, rfl,
      .symm (.of_move (.inl (.inr (.inr (.inr (.inl ⟨a, !u, !o, rfl, rfl⟩))))) ?_ ?_), ?_, ?_⟩ <;>
      simp [pieces, kind, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cap,
        Piece.crossing]
  | tridentMin o c =>
    obtain ⟨k, rfl⟩ := h1 (Piece.crossing o c) (by simp)
    refine generated_window (x := [Piece.crossing o 1, (.min, 2, false)])
      (y := [Piece.crossing (!o) 2, (.min, 1, false)]) (by simp) (by simp [Piece.crossing]) hx
      fun r m h => ?_
    have h : ∃ a b q, r = a :: b :: (!a) :: q := by
      rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨b', q⟩⟩⟩ <;> cases o <;>
        simp [lineAfter_cons, Piece.nextLine, Piece.crossing] at h ⊢
      all_goals by_contra h'; simp [h'] at h
    obtain ⟨a, b, q, rfl⟩ := h
    refine ⟨[b], [a, b, !a], q, _, _, rfl,
      .of_move (.inl (.inr (.inr (.inr (.inr (.inl ⟨b, a, o, rfl, rfl⟩)))))) ?_ ?_, ?_, ?_⟩ <;>
      simp [pieces, kind, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, cup,
        Piece.crossing]
  | curl o c u =>
    obtain ⟨k, rfl⟩ := h1 (.max, c, u) (by simp)
    refine generated_window (x := [(.max, 1, u), Piece.crossing o 1]) (y := [(.max, 1, !u)])
      (by simp) (by simp [Piece.crossing]) hx
      fun r m h => ⟨_, _, r, _, _, rfl, generated_curl u o, ?_, ?_⟩ <;>
      simp [pieces, kind, cross, cap, Piece.crossing]
  | cancel o c =>
    obtain ⟨k, rfl⟩ := h1 (Piece.crossing o c) (by simp)
    refine generated_window (x := [Piece.crossing o 1, Piece.crossing (!o) 1]) (y := [])
      (by simp) (by simp [Piece.crossing]) hx fun r m h => ?_
    rcases r with _ | ⟨a, _ | ⟨b, q⟩⟩
    iterate 2 cases o <;> simp [lineAfter_cons, Piece.nextLine, Piece.crossing] at h
    refine ⟨[a, b], [a, b], q, _, _, rfl,
      .of_move (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, b, !o, rfl, rfl⟩))))))) ?_ ?_,
      ?_, rfl⟩ <;>
      simp [pieces, kind, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross, Piece.crossing]
  | braid c =>
    obtain ⟨k, rfl⟩ := h1 (Piece.crossing true c) (by simp)
    refine generated_window
      (x := [Piece.crossing true 1, Piece.crossing true 2, Piece.crossing true 1])
      (y := [Piece.crossing true 2, Piece.crossing true 1, Piece.crossing true 2])
      (by simp) (by simp [Piece.crossing]) hx fun r m h => ?_
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, q⟩⟩⟩
    iterate 3 simp [lineAfter_cons, Piece.nextLine, Piece.crossing] at h
    refine ⟨[c, b, a], [a, b, c], q, _, _, rfl, .of_move (.inl (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨c, b, a, true, rfl, rfl⟩)))))))) ?_ ?_, rfl, rfl⟩ <;>
      simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]

/-! ### Moves of layers are moves of pieces -/

/-- The word of pieces of a diagram fits between its ends. -/
theorem lineAfter_pieces (h : IsPath not PEmpty.elim PEmpty.elim s A t) :
    lineAfter (pieces A) t = some s := by
  induction A generalizing s with
  | nil => exact congrArg some (Eq.symm h)
  | cons l A ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨p, g, q⟩ := l
    have hg : Piece.nextLine ((kind g).1, 1, (kind g).2) (g.cod not PEmpty.elim) =
        some (g.dom not PEmpty.elim) := by
      obtain g | x | x | ⟨x, y, o⟩ := g
      · exact g.elim
      · cases x <;> rfl
      · cases x <;> rfl
      · cases o <;> rfl
    have := Piece.nextLine_shift hg p q
    rw [← List.append_assoc, ← List.append_assoc] at this
    rw [← List.singleton_append, pieces_append, lineAfter_append, ih h, Option.bind_some]
    exact congrArg (Option.bind · (lineAfter [])) this

theorem windowEquiv_slideCup (a b o : Bool) : WindowEquiv [a, !a, b] [b]
    [Piece.crossing o 2, Piece.crossing o 1, (.min, 2, false)] [(.min, 1, false)] :=
  .trans _ [Piece.crossing o 2, Piece.crossing (!o) 2, (.min, 1, false)] _
    ((PieceMove.tridentMin o 1).windowEquiv _ _ [Piece.crossing o 2] []
      (by cases o <;> cases a <;> cases b <;> rfl) (by cases o <;> cases a <;> cases b <;> rfl))
    ((PieceMove.cancel o 2).windowEquiv _ _ [] [(.min, 1, false)]
      (by cases o <;> cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

theorem windowEquiv_slideCap (a b o : Bool) : WindowEquiv [b] [b, a, !a]
    [(.max, 1, a), Piece.crossing o 2, Piece.crossing o 1] [(.max, 2, a)] := by
  obtain ⟨o, rfl⟩ : ∃ o', o = !o' := ⟨!o, (Bool.not_not o).symm⟩
  exact .trans _ [(Elementary.max, 2, a), Piece.crossing o 1, Piece.crossing (!o) 1] _
    (.symm _ _ ((PieceMove.tridentMax o 1 a).windowEquiv _ _ [] [Piece.crossing (!o) 1]
      (by cases o <;> cases a <;> cases b <;> rfl) (by cases o <;> cases a <;> cases b <;> rfl)))
    ((PieceMove.cancel o 1).windowEquiv _ _ [(Elementary.max, 2, a)] []
      (by cases o <;> cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

/-- Each of Turaev's moves is a chain of moves of pieces. -/
theorem windowEquiv_of_turaev (h : Turaev not PEmpty.elim PEmpty.elim M M')
    (hM : IsPath not PEmpty.elim PEmpty.elim s M t)
    (hM' : IsPath not PEmpty.elim PEmpty.elim s M' t) :
    WindowEquiv t s (pieces M) (pieces M') := by
  cases h with
  | interchange g h m =>
    obtain ⟨hg, hg'⟩ := length_dom_cod g
    have hne (g : Layered.Piece Bool PEmpty.{1}) : (kind g).1 ≠ .id := by
      obtain g | x | x | ⟨x, y, o⟩ := g
      exacts [g.elim, nofun, nofun, by cases o <;> nofun]
    have := PieceMove.commute _ _ 1 ((g.dom not PEmpty.elim ++ m).length + 1) (kind g).2 (kind h).2
      (by simp; omega) (hne g) (hne h)
    rw [show (g.dom not PEmpty.elim ++ m).length + 1 + (kind g).1.ends true -
      (kind g).1.ends false = (g.cod not PEmpty.elim ++ m).length + 1 by simp; omega] at this
    exact .symm _ _ (.rel _ _
      ⟨lineAfter_pieces hM', lineAfter_pieces hM, [], _, _, [], this, rfl, rfl⟩)
  | curl x o =>
    obtain rfl : s = [x] := hM.1
    obtain rfl : [x] = t := by simpa [IsPath, Layer.cod, Piece.cod, cap] using hM'.2.2.2
    cases x <;> exact .trans _ _ _ (windowEquiv_curlR o _) (.symm _ _ (windowEquiv_curlL o _))
  | second x y o =>
    obtain rfl : s = [x, y] := hM.1
    obtain rfl : [x, y] = t := hM'
    exact windowEquiv_inv o x y
  | third x y z =>
    obtain rfl : s = [x, y, z] := hM.1
    obtain rfl : [z, y, x] = t := hM'.2.2.2
    exact windowEquiv_braid z y x
  | zigzag x =>
    exact .rel _ _ ⟨lineAfter_pieces hM, lineAfter_pieces hM', [], _, _, [], .zig 1 _, rfl, rfl⟩
  | zigzag' x =>
    exact .rel _ _ ⟨lineAfter_pieces hM, lineAfter_pieces hM', [], _, _, [], .zag 1 _, rfl, rfl⟩
  | slideCup z x o =>
    obtain rfl : s = [z] := hM'.1
    obtain rfl : [x, !x, z] = t := hM'.2
    exact windowEquiv_slideCup x z o
  | slideCap z x o =>
    obtain rfl : s = [z, !x, x] := hM'.1
    obtain rfl : [z] = t := hM'.2
    cases x <;> exact windowEquiv_slideCap _ z o
  | slideNode z f => exact f.elim

theorem windowEquiv_of_generated
    {R : List (Layer Bool PEmpty.{1}) → List (Layer Bool PEmpty.{1}) → Prop}
    (hR : ∀ M M', R M M' → M ≠ [] ∧ ∃ s t, IsPath not PEmpty.elim PEmpty.elim s M t ∧
      IsPath not PEmpty.elim PEmpty.elim s M' t ∧ WindowEquiv t s (pieces M) (pieces M'))
    (h : Generated not PEmpty.elim PEmpty.elim R s t A A') :
    WindowEquiv t s (pieces A) (pieces A') := by
  obtain ⟨hA, hA', h⟩ := h
  suffices ∀ D D' : {A : List (Layer Bool PEmpty.{1}) // IsPath not PEmpty.elim PEmpty.elim s A t},
      Relation.EqvGen (fun D D' => Replaces R D.1 D'.1) D D' →
        WindowEquiv t s (pieces D.1) (pieces D'.1) from this _ _ h
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨B, C, M, M', p, q, hM, e, e'⟩ := h
    obtain ⟨hne, a, b, ha, ha', hw⟩ := hR M M' hM
    obtain ⟨c, h₀, hC⟩ := isPath_append.1 (e ▸ D.2)
    obtain ⟨c', hB, h₂⟩ := isPath_append.1 h₀
    obtain rfl : c' = p ++ a ++ q := by
      cases M with
      | nil => exact absurd rfl hne
      | cons l M => exact h₂.1.trans (isPath_whisker p q ha).1.symm
    obtain rfl := isPath_unique h₂ (isPath_whisker p q ha)
    rw [e, e']
    simp only [pieces_append, pieces_whisker, ← List.append_assoc]
    have := hw.shift p q
    rw [← List.append_assoc, ← List.append_assoc] at this
    exact this.inside (lineAfter_pieces hC) (lineAfter_pieces hB)
  | refl D => exact .refl _
  | symm D D' _ ih => exact .symm _ _ ih
  | trans D D' D'' _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem windowEquiv_of_isotopy (h : Generated not PEmpty.elim PEmpty.elim Isotopy s t A A') :
    WindowEquiv t s (pieces A) (pieces A') := by
  refine windowEquiv_of_generated (fun M M' h => ?_) h
  rcases h with h | ⟨x, o, rfl, rfl⟩
  · obtain ⟨hne, s, t, h⟩ := generated_turaev_of_framed Bool.not_not (.inl h)
    refine ⟨hne, s, t, h.1, h.2.1, windowEquiv_of_generated (fun M M' h => ?_) h⟩
    obtain ⟨hne, s, t, h'⟩ := generated_framed_of_turaev Bool.not_not h
    exact ⟨hne, s, t, h'.1, h'.2.1, windowEquiv_of_turaev h h'.1 h'.2.1⟩
  · refine ⟨by simp, [x], [x], ?_, rfl, ?_⟩
    · simp [IsPath, Layer.cod, Layer.dom, Piece.cod, Piece.dom, cup, cap, cross]
    · cases x <;> exact windowEquiv_curlR o _

/-- Official isotopy of layered tangle diagrams is generated by the local moves `Isotopy`. -/
theorem isIsotopic_iff_generated
    (D D' : {A : List (Layer Bool PEmpty.{1}) // IsPath not PEmpty.elim PEmpty.elim u A v}) :
    IsIsotopic D D' ↔ Generated not PEmpty.elim PEmpty.elim Isotopy u v D.1 D'.1 := by
  have h (A A' : List (Layer Bool PEmpty.{1})) : TuraevMove not A A' ↔ Replaces Isotopy A A' := by
    constructor
    · rintro (⟨B, C, M, M', p, q, h, e⟩ | ⟨B, C, M, M', p, q, h, e⟩)
      exacts [⟨B, C, M, M', p, q, .inl h, e⟩, ⟨B, C, M, M', p, q, .inr h, e⟩]
    · rintro ⟨B, C, M, M', p, q, h | h, e⟩
      exacts [.inl ⟨B, C, M, M', p, q, h, e⟩, .inr ⟨B, C, M, M', p, q, h, e⟩]
  simp only [IsIsotopic, h]
  exact ⟨fun h => ⟨D.2, D'.2, h⟩, fun h => h.2.2⟩

theorem source_unique (h : IsPath not PEmpty.elim PEmpty.elim s A t)
    (h' : IsPath not PEmpty.elim PEmpty.elim u A t) : s = u := by
  cases A with
  | nil => exact Eq.trans h (Eq.symm h')
  | cons l A => exact h.1.trans h'.1.symm

theorem generated_of_windowStep (h : WindowStep t s w w') :
    Generated not PEmpty.elim PEmpty.elim Isotopy s t (layersBelow t w) (layersBelow t w') := by
  obtain ⟨h, h', before, x, y, after, hxy, rfl, rfl⟩ := h
  simp only [lineAfter_append, Option.bind_eq_some_iff] at h h'
  obtain ⟨m, ⟨n, hb, hx⟩, ha⟩ := h
  obtain ⟨m', ⟨n', hb', hy⟩, ha'⟩ := h'
  obtain rfl : n = n' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨r, hr⟩ := exists_generated hxy hx
  obtain rfl := source_unique hr.1 (isPath_layersBelow hx)
  obtain rfl := source_unique hr.2.1 (isPath_layersBelow hy)
  rw [layersBelow_append (w := before ++ x) (by rw [lineAfter_append, hb, Option.bind_some, hx]),
    layersBelow_append (w := before ++ y) (by rw [lineAfter_append, hb, Option.bind_some, hy]),
    layersBelow_append hb, layersBelow_append hb]
  have := hr.inside (p := []) (q := []) (by simpa using isPath_layersBelow ha)
    (by simpa using isPath_layersBelow hb)
  have e : (whisker [] [] : Layer Bool PEmpty.{1} → _) = id := funext fun l => by simp [whisker]
  simpa [e] using this

/-- **The moves of pieces generate the official isotopy** of oriented tangle diagrams: two layered
diagrams with the same ends are joined by Turaev's moves exactly if their words of pieces are joined
by moves of pieces, through words that fit between these ends. -/
theorem windowEquiv_iff
    (D D' : {A : List (Layer Bool PEmpty.{1}) // IsPath not PEmpty.elim PEmpty.elim u A v}) :
    WindowEquiv v u (pieces D.1) (pieces D'.1) ↔ IsIsotopic D D' := by
  rw [isIsotopic_iff_generated]
  refine ⟨fun h => ?_, windowEquiv_of_isotopy⟩
  have key : ∀ w w', WindowEquiv v u w w' → w = w' ∨
      Generated not PEmpty.elim PEmpty.elim Isotopy u v (layersBelow v w) (layersBelow v w') := by
    intro w w' h
    induction h with
    | rel w w' h => exact .inr (generated_of_windowStep h)
    | refl w => exact .inl rfl
    | symm w w' _ ih => exact ih.imp Eq.symm .symm
    | trans w w' w'' _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      · rcases ih' with rfl | ih'
        exacts [.inr ih, .inr (ih.trans ih')]
  have := key _ _ h
  rw [layersBelow_pieces D.2, layersBelow_pieces D'.2] at this
  refine this.elim (fun e => ?_) id
  rw [← layersBelow_pieces D.2, e, layersBelow_pieces D'.2]
  exact .refl D'.2

end Published2.Links.BorderedMoves
