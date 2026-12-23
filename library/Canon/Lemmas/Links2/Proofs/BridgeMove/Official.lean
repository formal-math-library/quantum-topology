import Canon.Lemmas.Links2.Proofs.BridgeMove.Pictures
import Canon.Lemmas.Links2.Proofs.BridgeMove.Windows

/-!
# The official moves as moves of pieces

Every official picture of a bridge move or a Reidemeister move, read as a word of pieces with their
positions, is a chain of the local moves of pieces used in the proofs.

## Main results

* `Published2.Links.BridgeMove.markedEquiv_of_isMarkedMove`: an official move of marked diagrams is
  a chain of moves of words.
-/

open BorderedKnot Diagram Diagram.Sliced BorderedKnot.StateSum
open Published2.BridgeMove

namespace Published2.Links.BridgeMove

variable {x y : List Piece} {k m : List Bool}

/-- The first piece of a word is read off from its first row. -/
theorem exists_eq_cons {l r a b : ℕ} {e : Elementary} {N : List (List Elementary)}
    (hp : IsPlain x) (hx : lineAfter x k = some m)
    (h : rowsBelow x k = pad l r (pad a b [e]) :: N) :
    ∃ u w n, x = (e, l + a + 1, u) :: w ∧ (e ≠ .max → u = false) ∧
      Piece.nextLine (e, l + a + 1, u) k = some n ∧ lineAfter w n = some m ∧ rowsBelow w n = N ∧
        IsPlain w := by
  rcases x with _ | ⟨⟨e', c, u⟩, w⟩
  · simp [rowsBelow] at h
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨he, hc, -⟩ := Piece.nextLine_spec hn
  simp only [rowsBelow, hn, Option.getD_some, List.cons.injEq] at h
  obtain ⟨h, h'⟩ := h
  rw [pad_pad, pieceRow] at h
  obtain rfl : e' = e := by simpa only [pieceKind_pad] using congrArg pieceKind h
  obtain rfl : c = l + a + 1 := by
    have := congrArg pieceIndex h
    rw [pieceIndex_pad _ _ he, pieceIndex_pad _ _ he] at this
    simp only at hc this
    omega
  exact ⟨u, w, n, rfl, hp _ List.mem_cons_self, hn, hx, h', fun y hy =>
    hp y (List.mem_cons_of_mem _ hy)⟩

/-- A word of two pieces is read off from its rows. -/
theorem exists_eq_pair {l r : ℕ} (a b a' b' : ℕ) (e e' : Elementary) (hp : IsPlain x)
    (hx : lineAfter x k = some m)
    (h : rowsBelow x k = [pad l r (pad a b [e]), pad l r (pad a' b' [e'])]) :
    ∃ u u' n, x = [(e, l + a + 1, u), (e', l + a' + 1, u')] ∧ (e ≠ .max → u = false) ∧
      (e' ≠ .max → u' = false) ∧ Piece.nextLine (e, l + a + 1, u) k = some n ∧
        Piece.nextLine (e', l + a' + 1, u') n = some m := by
  obtain ⟨u, w, n, rfl, hu, hn, hw, h, hp⟩ := exists_eq_cons hp hx h
  obtain ⟨u', w, n', rfl, hu', hn', hw, h, -⟩ := exists_eq_cons hp hw h
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length h)
  obtain rfl : n' = m := Option.some.inj hw
  exact ⟨u, u', n, rfl, hu, hu', hn, hn'⟩

/-- The directions below a piece. -/
theorem lineDirections_nextLine {e : Elementary} {c : ℕ} {u : Bool} {n : List Bool}
    (h : Piece.nextLine (e, c, u) k = some n) :
    (∀ t < c, lineDirections n t = lineDirections k t) ∧
      (∀ i, lineDirections n (c + e.ends false + i) = lineDirections k (c + e.ends true + i)) ∧
        (e = .max → lineDirections n c = u ∧ lineDirections n (c + 1) = !u) ∧
          (e.isCross = true → lineDirections n c = lineDirections k (c + 1)) := by
  obtain ⟨he, -, -, -, hd, -⟩ := Piece.nextLine_spec h
  simp only at he
  rw [hd]
  generalize lineDirections k = δ
  cases e with
  | id => exact absurd rfl he
  | max =>
    refine ⟨fun t ht => ?_, fun i => ?_, fun _ => ?_, by simp [Elementary.isCross]⟩
    · simp [Piece.directionStep, fillEnds, dropEnds, ht, show t ≠ c by omega,
        show t ≠ c + 1 by omega]
    · simp [Piece.directionStep, fillEnds, dropEnds, Elementary.ends, show ¬ c + 2 + i < c by omega,
        show c + 2 + i ≠ c by omega, show c + 2 + i ≠ c + 1 by omega,
        show c + 2 + i - 2 = c + i by omega]
    · simp [Piece.directionStep, fillEnds]
  | min =>
    refine ⟨fun t ht => ?_, fun i => ?_, by simp, by simp [Elementary.isCross]⟩
    · simp [Piece.directionStep, shiftUp, ht]
    · simp [Piece.directionStep, shiftUp, Elementary.ends, Nat.add_right_comm c i]
  | crossPos | crossNeg =>
    refine ⟨fun t ht => ?_, fun i => ?_, by simp, fun _ => ?_⟩
    · simp [Piece.directionStep, Equiv.swap_apply_of_ne_of_ne, show t ≠ c by omega,
        show t ≠ c + 1 by omega]
    · simp [Piece.directionStep, Equiv.swap_apply_of_ne_of_ne, Elementary.ends,
        show c + 2 + i ≠ c by omega, show c + 2 + i ≠ c + 1 by omega]
    · simp [Piece.directionStep]

/-- A move between two lines. -/
theorem windowEquiv_of_move (h : PieceMove x y) (hx : lineAfter x k = some m)
    (hy : lineAfter y k = some m) : WindowEquiv k m x y := by
  simpa using h.windowEquiv k m [] [] (by simpa using hx) (by simpa using hy)

/-- A crossing of an official picture. -/
theorem exists_crossing_eq {e : Elementary} (he : e.isCross = true) : ∃ p, e = crossing p := by
  cases e <;> simp [Elementary.isCross] at he
  exacts [⟨true, rfl⟩, ⟨false, rfl⟩]

/-- **The pictures of bridge moves** are moves of pieces. -/
theorem windowEquiv_of_bridgePicture {M M' : List (List Elementary)} (h : BridgePicture M M')
    {l r : ℕ} (hpx : IsPlain x) (hpy : IsPlain y) (hx : lineAfter x k = some m)
    (hy : lineAfter y k = some m) (hM : rowsBelow x k = M.map (pad l r))
    (hM' : rowsBelow y k = M'.map (pad l r)) : WindowEquiv k m x y := by
  cases h with
  | pair =>
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length hM)
    obtain ⟨u, u', -, rfl, -, hu', -⟩ := exists_eq_pair 0 1 1 0 .max .min hpy hy hM'
    obtain rfl := hu' (by simp)
    exact .symm _ _ (windowEquiv_of_move (.zag (l + 1) u) hy hx)
  | pair' =>
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length hM)
    obtain ⟨u, u', -, rfl, -, hu', -⟩ := exists_eq_pair 1 0 0 1 .max .min hpy hy hM'
    obtain rfl := hu' (by simp)
    exact .symm _ _ (windowEquiv_of_move (.zig (l + 1) u) hy hx)
  | tridentMax e e' he he' h =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq he
    obtain ⟨q, rfl⟩ := exists_crossing_eq he'
    obtain rfl : q = !p := by revert h; cases p <;> cases q <;> simp
    obtain ⟨u, u', n, rfl, -, hu, hn, hn'⟩ := exists_eq_pair 1 0 0 1 .max _ hpx hx hM
    obtain ⟨v, v', o, rfl, -, hv, ho, ho'⟩ := exists_eq_pair 0 1 1 0 .max _ hpy hy hM'
    obtain rfl := hu (by cases p <;> simp [crossing])
    obtain rfl := hv (by cases p <;> simp [crossing])
    obtain rfl : u = v := by
      rw [← ((lineDirections_nextLine hn).2.2.1 rfl).1,
        ← ((lineDirections_nextLine ho).2.2.1 rfl).1]
      exact ((lineDirections_nextLine hn').2.2.2 (crossing_isCross p)).symm.trans
        ((lineDirections_nextLine ho').1 _ (by omega))
    exact windowEquiv_of_move (.tridentMax p (l + 1) u) hx hy
  | tridentMin e e' he he' h =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq he
    obtain ⟨q, rfl⟩ := exists_crossing_eq he'
    obtain rfl : q = !p := by revert h; cases p <;> cases q <;> simp
    obtain ⟨u, u', n, rfl, hu, hu', -⟩ := exists_eq_pair 0 1 1 0 _ .min hpx hx hM
    obtain ⟨v, v', o, rfl, hv, hv', -⟩ := exists_eq_pair 1 0 0 1 _ .min hpy hy hM'
    obtain rfl := hu (by cases p <;> simp [crossing])
    obtain rfl := hv (by cases p <;> simp [crossing])
    obtain rfl := hu' (by simp)
    obtain rfl := hv' (by simp)
    exact windowEquiv_of_move (.tridentMin p (l + 1)) hx hy
  | commutation e e' j =>
    obtain ⟨u, u', n, rfl, hu, hu', hn, hn'⟩ := exists_eq_pair _ _ _ _ _ _ hpx hx hM
    obtain ⟨v', v, o, rfl, hv', hv, ho, ho'⟩ := exists_eq_pair _ _ _ _ _ _ hpy hy hM'
    obtain rfl : u = v := by
      by_cases h : e = .max
      · subst h
        rw [← ((lineDirections_nextLine hn).2.2.1 rfl).1,
          ← ((lineDirections_nextLine ho').2.2.1 rfl).1]
        exact ((lineDirections_nextLine hn').1 _ (by simp [Elementary.ends]; omega)).symm
      · rw [hu h, hv h]
    obtain rfl : u' = v' := by
      by_cases h : e' = .max
      · subst h
        rw [← ((lineDirections_nextLine hn').2.2.1 rfl).1,
          ← ((lineDirections_nextLine ho).2.2.1 rfl).1]
        have := (lineDirections_nextLine ho').2.1 j
        rwa [show l + 0 + 1 + e.ends false + j = l + (e.ends false + j) + 1 by omega,
          show l + 0 + 1 + e.ends true + j = l + (e.ends true + j) + 1 by omega] at this
      · rw [hu' h, hv' h]
    have h := PieceMove.commute e e' (l + 0 + 1) (l + (e.ends false + j) + 1) u u' (by omega)
      (Piece.nextLine_spec hn).1 (Piece.nextLine_spec hn').1
    rw [show l + (e.ends false + j) + 1 + e.ends true - e.ends false =
      l + (e.ends true + j) + 1 by omega] at h
    exact windowEquiv_of_move h hx hy

/-- A chain of moves between three or fewer strands may be made anywhere. -/
theorem windowEquiv_of_small {k₀ m₀ A B : List Bool} {x₀ y₀ : List Piece}
    (h : WindowEquiv k₀ m₀ x₀ y₀) (h₀ : lineAfter x₀ k₀ = some m₀)
    (hx : lineAfter (x₀.map (Piece.shift A.length)) (A ++ (k₀ ++ B)) = some m) :
    WindowEquiv (A ++ (k₀ ++ B)) m (x₀.map (Piece.shift A.length))
      (y₀.map (Piece.shift A.length)) := by
  obtain rfl := Option.some.inj ((lineAfter_shift h₀ A B).symm.trans hx)
  exact h.shift A B

/-- The line above a minimum. -/
theorem exists_eq_of_min {c : ℕ} {u : Bool} (h : Piece.nextLine (.min, c + 1, u) k = some m) :
    ∃ A a B, k = A ++ ([a, !a] ++ B) ∧ A.length = c := by
  simp only [Piece.nextLine, Nat.add_sub_cancel] at h
  split at h
  · rename_i a b B hr
    obtain ⟨⟨-, rfl⟩, -⟩ := Option.ite_none_right_eq_some.1 h
    refine ⟨k.take c, a, B, (hr ▸ List.take_append_drop c k).symm, List.length_take_of_le ?_⟩
    have := congrArg List.length hr
    simp only [List.length_drop, List.length_cons] at this
    omega
  · simp at h

/-- Three neighbouring strands of a line. -/
theorem exists_eq_three {c : ℕ} (h : c + 3 ≤ k.length) :
    ∃ A a b d B, k = A ++ ([a, b, d] ++ B) ∧ A.length = c := by
  have hlen : 3 ≤ (k.drop c).length := by
    rw [List.length_drop]
    omega
  rcases hd : k.drop c with _ | ⟨a, _ | ⟨b, _ | ⟨d, B⟩⟩⟩ <;> rw [hd] at hlen
  iterate 3 simp at hlen
  exact ⟨k.take c, a, b, d, B, (hd ▸ List.take_append_drop c k).symm,
    List.length_take_of_le (by omega)⟩

/-- **The pictures of Reidemeister moves** are chains of moves of pieces. -/
theorem windowEquiv_of_reidemeisterPicture {M M' : List (List Elementary)}
    (h : ReidemeisterPicture M M') {l r : ℕ} (hpx : IsPlain x) (hpy : IsPlain y)
    (hx : lineAfter x k = some m) (hy : lineAfter y k = some m)
    (hM : rowsBelow x k = M.map (pad l r)) (hM' : rowsBelow y k = M'.map (pad l r)) :
    WindowEquiv k m x y := by
  cases h with
  | firstMax e he =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq he
    obtain ⟨u, w, n, rfl, -, hn, hw, h, -⟩ := exists_eq_cons (a := 0) (b := 0) (e := .max) hpx hx hM
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length h)
    obtain rfl : n = m := Option.some.inj hw
    obtain ⟨v, v', o, rfl, -, hv, ho, ho'⟩ := exists_eq_pair 0 0 0 0 .max _ hpy hy hM'
    obtain rfl := hv (by cases p <;> simp [crossing])
    obtain rfl : u = !v := by
      rw [← ((lineDirections_nextLine hn).2.2.1 rfl).1,
        ← ((lineDirections_nextLine ho).2.2.1 rfl).2]
      exact (lineDirections_nextLine ho').2.2.2 (crossing_isCross p)
    exact .symm _ _ (windowEquiv_of_move (.curl p (l + 1) v) hy hx)
  | firstMin e he =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq he
    obtain ⟨u, w, n, rfl, hu, hn, hw, h, -⟩ :=
      exists_eq_cons (a := 0) (b := 0) (e := .min) hpx hx hM
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length h)
    obtain ⟨v, v', o, rfl, hv, hv', -⟩ := exists_eq_pair 0 0 0 0 _ .min hpy hy hM'
    obtain rfl := hu (by simp)
    obtain rfl := hv (by cases p <;> simp [crossing])
    obtain rfl := hv' (by simp)
    obtain ⟨A, a, B, rfl, rfl⟩ := exists_eq_of_min hn
    exact windowEquiv_of_small (windowEquiv_min p a) (by cases a <;> rfl) hx
  | second e e' he he' h =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq he
    obtain ⟨q, rfl⟩ := exists_crossing_eq he'
    obtain rfl : q = !p := by revert h; cases p <;> cases q <;> simp
    obtain rfl : x = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length hM)
    obtain ⟨u, u', -, rfl, hu, hu', -⟩ := exists_eq_pair 0 0 0 0 _ _ hpy hy hM'
    obtain rfl := hu (by cases p <;> simp [crossing])
    obtain rfl := hu' (by cases p <;> simp [crossing])
    exact .symm _ _ (windowEquiv_of_move (.cancel p (l + 1)) hy hx)
  | third e₁ e₂ e₃ h₁ h₂ h₃ h =>
    obtain ⟨p, rfl⟩ := exists_crossing_eq h₁
    obtain ⟨q, rfl⟩ := exists_crossing_eq h₂
    obtain ⟨s, rfl⟩ := exists_crossing_eq h₃
    have hm : ∀ p, crossing p ≠ .max := fun p => by cases p <;> simp [crossing]
    have hi : ∀ {p q}, crossing p = crossing q → p = q := fun {p q} => by
      cases p <;> cases q <;> simp [crossing]
    obtain ⟨u, w, n, rfl, hu, hn, hw, hM, hp⟩ := exists_eq_cons (a := 0) (b := 1) hpx hx hM
    obtain ⟨u', v', n', rfl, hu', hv', hn', ho'⟩ := exists_eq_pair 1 0 0 1 _ _ hp hw hM
    obtain ⟨v, w, o, rfl, hv, ho, hw, hM', hp⟩ := exists_eq_cons (a := 1) (b := 0) hpy hy hM'
    obtain ⟨t, t', o', rfl, ht, ht', -⟩ := exists_eq_pair 0 1 1 0 _ _ hp hw hM'
    obtain rfl := hu (hm _)
    obtain rfl := hu' (hm _)
    obtain rfl := hv' (hm _)
    obtain rfl := hv (hm _)
    obtain rfl := ht (hm _)
    obtain rfl := ht' (hm _)
    obtain ⟨-, -, -, h1, -⟩ := Piece.nextLine_spec hn
    obtain ⟨-, -, h2, -⟩ := Piece.nextLine_spec hn'
    simp only [crossing_ends] at h1 h2
    obtain ⟨A, a, b, d, B, rfl, rfl⟩ := exists_eq_three (k := k) (c := l) (by omega)
    exact windowEquiv_of_small (isThird (h.imp hi hi) a b d)
      (by cases p <;> cases q <;> cases s <;> rfl) hx

variable {D D' : MarkedSlicedDiagram} {M M' B : List (List Elementary)}

/-- Rows replaced above the marked minimum are a chain of moves of words if their pieces are joined
by moves. -/
theorem markedEquiv_of_isReplacement (hB : B ≠ []) (h : IsReplacement M M' B D D')
    (H : ∀ {x y : List Piece} {k m : List Bool} {l r : ℕ}, IsPlain x → IsPlain y →
      lineAfter x k = some m → lineAfter y k = some m → rowsBelow x k = M.map (pad l r) →
        rowsBelow y k = M'.map (pad l r) → WindowEquiv k m x y) :
    MarkedEquiv D.pieces D'.pieces := by
  obtain ⟨v, x, y, w, k, m, l, r, e, e', hk, hm, hm', hM, hM', rfl⟩ := isReplacement_iff.1 h
  obtain ⟨-, -, -, hp⟩ := diagram_eq D
  obtain ⟨-, -, -, hp'⟩ := diagram_eq D'
  obtain ⟨a, ha⟩ := D.isMarkedWord_pieces
  rw [e] at hp
  rw [e'] at hp'
  rcases List.eq_nil_or_concat' w with rfl | ⟨w, z, rfl⟩
  · exact absurd rfl hB
  rw [← List.append_assoc] at e e'
  obtain ⟨e, -⟩ := List.append_inj' e rfl
  obtain ⟨e', -⟩ := List.append_inj' e' rfl
  rw [e] at ha ⊢
  rw [e']
  rw [lineAfter_append, lineAfter_append, hk, Option.bind_some, hm, Option.bind_some] at ha
  exact ((H (fun z hz => hp z (by simp [hz])) (fun z hz => hp' z (by simp [hz])) hm hm' hM
    hM').inside hk ha).markedEquiv

/-- A crossing drawn above the marked minimum. -/
theorem markedEquiv_of_closing {e : Elementary} (he : e.isCross = true)
    (h : IsReplacement [[.min]] [[e], [.min]] [] D D') : MarkedEquiv D.pieces D'.pieces := by
  obtain ⟨p, rfl⟩ := exists_crossing_eq he
  obtain ⟨v, x, y, w, k, m, l, r, e, e', hk, hm, hm', hM, hM', hw⟩ := isReplacement_iff.1 h
  obtain ⟨-, -, -, hp⟩ := diagram_eq D
  obtain ⟨-, -, -, hp'⟩ := diagram_eq D'
  rw [e] at hp
  rw [e'] at hp'
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length hw)
  obtain ⟨u, w, n, rfl, -, -, -, h, -⟩ := exists_eq_cons (a := 0) (b := 0) (e := .min)
    (fun z hz => hp z (by simp [hz])) hm hM
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by simpa using congrArg List.length h)
  obtain ⟨t, t', -, rfl, ht, -⟩ := exists_eq_pair 0 0 0 0 _ .min
    (fun z hz => hp' z (by simp [hz])) hm' hM'
  obtain rfl := ht (by cases p <;> simp [crossing])
  rw [List.append_nil] at e e'
  obtain ⟨hv, h⟩ := List.append_inj' e rfl
  obtain ⟨rfl, -⟩ : l = 0 ∧ u = false := by simpa using h
  rw [show v ++ [(crossing p, 0 + 0 + 1, false), (.min, 0 + 0 + 1, t')] =
    v ++ [Piece.crossing p 1] ++ [(.min, 1, t')] by simp; rfl] at e'
  obtain ⟨e', -⟩ := List.append_inj' e' rfl
  refine .rel _ _ ⟨D.isMarkedWord_pieces, D'.isMarkedWord_pieces, ?_⟩
  rw [e', hv]
  exact .closing p v

/-- **Official moves are chains of moves of words.** -/
theorem markedEquiv_of_isMarkedMove (h : IsMarkedMove D D') : MarkedEquiv D.pieces D'.pieces := by
  rcases h with ⟨M, M', B, h | h, hB, hR⟩ | ⟨M, M', B, h | h, hB, hR⟩ | ⟨e, he, h | h⟩
  · exact markedEquiv_of_isReplacement hB hR (windowEquiv_of_bridgePicture h)
  · exact markedEquiv_of_isReplacement hB hR fun hx hy hm hm' hM hM' =>
      .symm _ _ (windowEquiv_of_bridgePicture h hy hx hm' hm hM' hM)
  · exact markedEquiv_of_isReplacement hB hR (windowEquiv_of_reidemeisterPicture h)
  · exact markedEquiv_of_isReplacement hB hR fun hx hy hm hm' hM hM' =>
      .symm _ _ (windowEquiv_of_reidemeisterPicture h hy hx hm' hm hM' hM)
  · exact markedEquiv_of_closing he h
  · obtain ⟨A, l, r, h1, h2, h3, h4⟩ := h
    exact .symm _ _ (markedEquiv_of_closing he ⟨A, l, r, h2, h1, h3.symm, h4.symm⟩)

end Published2.Links.BridgeMove
