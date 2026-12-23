/-
Moves of words at arbitrary places and the passage of maxima and minima through rows.
-/
import Canon.Lemmas.Khovanov.CableBound.BraidMove
import Canon.Lemmas.Khovanov.CableBound.CableWord

/-!
# Calculating with moves of words

The local moves at arbitrary places, and their consequences for rows of crossings: a maximum
inside a row moves one place to the left through it, two rows cancel on a maximum that one
strand of each passes, and the same for minima from below.

## Main results

* `KhovanovB.PlatWord.same_peak_row`, `KhovanovB.PlatWord.same_row_valley`
* `KhovanovB.PlatWord.same_peak_rows`, `KhovanovB.PlatWord.same_rows_valley`
* `KhovanovB.PlatWord.Fits`: words between given numbers of strands, with
  `Fits.same_peak` and `Fits.same_valley`: pieces on the right pass them.
-/

namespace KhovanovB

namespace PlatWord

/-- Replacing one part of a word by the other keeps every bidegree. -/
abbrev Same (p q : List Piece) : Prop := Moves p q 0

theorem Same.trans {p q q' : List Piece} (h : Same p q) (h' : Same q q') : Same p q' :=
  by simpa using Moves.trans h h'

theorem Moves.trans_same {p q q' : List Piece} {d : ℤ × ℤ} (h : Moves p q d) (h' : Same q q') :
    Moves p q' d :=
  add_zero d ▸ h.trans h'

theorem Same.trans_moves {p q q' : List Piece} {d : ℤ × ℤ} (h : Same p q) (h' : Moves q q' d) :
    Moves p q' d :=
  zero_add d ▸ Moves.trans h h'

/-- A move inside a word that is written as a concatenation. -/
theorem Moves.mid {p q : List Piece} {d : ℤ × ℤ} (h : Moves p q d) (u v : List Piece)
    {a b : List Piece} (ha : a = u ++ p ++ v) (hb : b = u ++ q ++ v) : Moves a b d :=
  ha ▸ hb ▸ h.append u v

theorem Moves.left {p q : List Piece} {d : ℤ × ℤ} (h : Moves p q d) (u : List Piece) :
    Moves (u ++ p) (u ++ q) d :=
  h.mid u [] (List.append_nil _).symm (List.append_nil _).symm

theorem Moves.right {p q : List Piece} {d : ℤ × ℤ} (h : Moves p q d) (v : List Piece) :
    Moves (p ++ v) (q ++ v) d :=
  h.mid [] v rfl rfl

theorem Same.mid {p q : List Piece} (h : Same p q) (u v : List Piece) {a b : List Piece}
    (ha : a = u ++ p ++ v) (hb : b = u ++ q ++ v) : Same a b :=
  Moves.mid h u v ha hb

theorem Same.left {p q : List Piece} (h : Same p q) (u : List Piece) : Same (u ++ p) (u ++ q) :=
  Moves.left h u

theorem Same.right {p q : List Piece} (h : Same p q) (v : List Piece) : Same (p ++ v) (q ++ v) :=
  Moves.right h v

/-! ### The local moves at a place -/

/-- Two opposite crossings cancel at a place. -/
theorem same_bigon (i : ℕ) (v : Bool) : Same [.cross i v, .cross i (!v)] [] :=
  moves_bigon i v

theorem same_zigzag_left (i : ℕ) : Same [.peak i, .valley (i + 1)] [] :=
  (planar_zigzag_left.shift i).moves

theorem same_zigzag_right (i : ℕ) : Same [.peak (i + 1), .valley i] [] :=
  (planar_zigzag_right.shift i).moves

theorem same_turn_peak (i : ℕ) (v : Bool) :
    Same [.peak (i + 1), .cross i v] [.peak i, .cross (i + 1) (!v)] :=
  ((planar_turn_peak v).shift i).moves

theorem same_turn_peak' (i : ℕ) (v : Bool) :
    Same [.peak i, .cross (i + 1) v] [.peak (i + 1), .cross i (!v)] :=
  ((planar_turn_peak' v).shift i).moves

theorem same_turn_valley (i : ℕ) (v : Bool) :
    Same [.cross i v, .valley (i + 1)] [.cross (i + 1) (!v), .valley i] :=
  ((planar_turn_valley v).shift i).moves

theorem same_turn_valley' (i : ℕ) (v : Bool) :
    Same [.cross (i + 1) v, .valley i] [.cross i (!v), .valley (i + 1)] :=
  ((planar_turn_valley' v).shift i).moves

/-- The left piece may come second. -/
theorem same_commute {P : Piece} (hP : P.IsLeft) (Q : Piece) (i : ℕ) :
    Same [P.shift i, Q.shift (i + P.outSize)] [Q.shift (i + P.inSize), P.shift i] := by
  simpa [Piece.shift_shift] using ((planar_commute hP Q).shift i).moves

/-- The left piece may come first. -/
theorem same_commute' {P : Piece} (hP : P.IsLeft) (Q : Piece) (i : ℕ) :
    Same [Q.shift (i + P.inSize), P.shift i] [P.shift i, Q.shift (i + P.outSize)] := by
  simpa [Piece.shift_shift] using ((planar_commute' hP Q).shift i).moves

/-- Distant crossings commute. -/
theorem same_cross_cross {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) (v v' : Bool) :
    Same [.cross i v, .cross j v'] [.cross j v', .cross i v] := by
  rcases h with h | h <;> obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  · simpa [Piece.shift, Piece.inSize, Piece.outSize] using
      same_commute (P := .cross 0 v) rfl (.cross t v') i
  · simpa [Piece.shift, Piece.inSize, Piece.outSize] using
      same_commute' (P := .cross 0 v') rfl (.cross t v) j

/-- A crossing to the right of a maximum moves above it. -/
theorem same_peak_cross_right {i j : ℕ} (h : i ≤ j) (v : Bool) :
    Same [.peak i, .cross (j + 2) v] [.cross j v, .peak i] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_comm 2] using
    same_commute (P := .peak 0) rfl (.cross t v) i

/-- A crossing to the left of a maximum moves above it. -/
theorem same_peak_cross_left {i j : ℕ} (h : j + 2 ≤ i) (v : Bool) :
    Same [.peak i, .cross j v] [.cross j v, .peak i] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize] using
    same_commute' (P := .cross 0 v) rfl (.peak t) j

/-- A crossing to the right of a minimum moves below it. -/
theorem same_cross_valley_right {i j : ℕ} (h : i ≤ j) (v : Bool) :
    Same [.cross (j + 2) v, .valley i] [.valley i, .cross j v] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_comm 2] using
    same_commute' (P := .valley 0) rfl (.cross t v) i

/-- A crossing to the left of a minimum moves below it. -/
theorem same_cross_valley_left {i j : ℕ} (h : j + 2 ≤ i) (v : Bool) :
    Same [.cross j v, .valley i] [.valley i, .cross j v] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize] using
    same_commute (P := .cross 0 v) rfl (.valley t) j

/-- A minimum to the right of a maximum moves above it. -/
theorem same_peak_valley_right {i j : ℕ} (h : i ≤ j) :
    Same [.peak i, .valley (j + 2)] [.valley j, .peak i] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_comm 2] using
    same_commute (P := .peak 0) rfl (.valley t) i

/-- A minimum to the left of a maximum moves above it. -/
theorem same_peak_valley_left {i j : ℕ} (h : i ≤ j) :
    Same [.peak (j + 2), .valley i] [.valley i, .peak j] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_comm 2] using
    same_commute' (P := .valley 0) rfl (.peak t) i

/-- A piece passes a word when it passes every piece, changing it by `f`. -/
theorem same_past {x : Piece} (f : Piece → Piece) :
    ∀ {w : List Piece}, (∀ p ∈ w, Same [x, p] [f p, x]) → Same ([x] ++ w) (w.map f ++ [x]) := by
  intro w
  induction w with
  | nil => exact fun _ => Moves.refl [x]
  | cons p w ih =>
    intro h
    refine ((h p List.mem_cons_self).mid [] w rfl rfl).trans ?_
    exact (ih fun q hq => h q (List.mem_cons_of_mem p hq)).left [f p]

/-- A piece passes a word from below when it passes every piece, changing it by `f`. -/
theorem same_past' {x : Piece} (f : Piece → Piece) :
    ∀ {w : List Piece}, (∀ p ∈ w, Same [p, x] [x, f p]) → Same (w ++ [x]) ([x] ++ w.map f) := by
  intro w
  induction w with
  | nil => exact fun _ => Moves.refl [x]
  | cons p w ih =>
    intro h
    refine ((ih fun q hq => h q (List.mem_cons_of_mem p hq)).left [p]).trans ?_
    exact (h p List.mem_cons_self).mid [] (w.map f) rfl rfl

/-! ### Rows -/

@[simp]
theorem row_zero (p : ℕ) : row p 0 = [] :=
  rfl

theorem row_succ (p m : ℕ) : row p (m + 1) = row p m ++ [σ (p + m)] := by
  simp [row, List.range_succ]

theorem row_succ' (p m : ℕ) : row p (m + 1) = σ p :: row (p + 1) m := by
  simp only [row, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 2
  funext b
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem row_add (p a b : ℕ) : row p (a + b) = row p a ++ row (p + a) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, row_succ, ih, row_succ, List.append_assoc, Nat.add_assoc]

theorem mem_row {p m : ℕ} {x : Piece} :
    x ∈ row p m ↔ ∃ b, p ≤ b ∧ b < p + m ∧ x = .cross b true := by
  simp only [row, List.mem_map, List.mem_range, σ]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨p + b, by omega, by omega, rfl⟩
  · rintro ⟨b, h1, h2, rfl⟩
    exact ⟨b - p, by omega, by congr 1; omega⟩

/-- The crossing in the place `b + k`, seen `k` places to the left. -/
def Piece.lower (k : ℕ) : Piece → Piece
  | .cross i v => .cross (i - k) v
  | .peak i => .peak (i - k)
  | .valley i => .valley (i - k)

theorem map_lower_row {p m k : ℕ} (h : k ≤ p) : (row p m).map (Piece.lower k) = row (p - k) m := by
  simp only [row, σ, List.map_map]
  congr 1
  funext b
  simp only [Function.comp_apply, Piece.lower]
  congr 1
  omega

/-- A row to the left of a maximum moves above it. -/
theorem same_peak_row_left {i p m : ℕ} (h : p + m + 1 ≤ i) :
    Same ([Piece.peak i] ++ row p m) (row p m ++ [.peak i]) := by
  simpa using same_past (x := .peak i) id (w := row p m) fun x hx => by
    obtain ⟨b, -, hb, rfl⟩ := mem_row.1 hx
    exact same_peak_cross_left (by omega) true

/-- A row to the right of a maximum moves above it. -/
theorem same_peak_row_right {i p m : ℕ} (h : i ≤ p) :
    Same ([Piece.peak i] ++ row (p + 2) m) (row p m ++ [.peak i]) := by
  have h' := same_past (x := .peak i) (Piece.lower 2) (w := row (p + 2) m) fun x hx => by
    obtain ⟨b, hb, -, rfl⟩ := mem_row.1 hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Piece.lower, show p + 2 + j - 2 = p + j by omega,
      show p + 2 + j = p + j + 2 by omega]
    exact same_peak_cross_right (by omega) true
  rwa [map_lower_row (by omega), Nat.add_sub_cancel] at h'

/-- A row to the left of a minimum moves below it. -/
theorem same_row_valley_left {i p m : ℕ} (h : p + m + 1 ≤ i) :
    Same (row p m ++ [.valley i]) ([Piece.valley i] ++ row p m) := by
  simpa using same_past' (x := .valley i) id (w := row p m) fun x hx => by
    obtain ⟨b, -, hb, rfl⟩ := mem_row.1 hx
    exact same_cross_valley_left (by omega) true

/-- A row to the right of a minimum moves below it. -/
theorem same_row_valley_right {i p m : ℕ} (h : i ≤ p) :
    Same (row (p + 2) m ++ [.valley i]) ([Piece.valley i] ++ row p m) := by
  have h' := same_past' (x := .valley i) (Piece.lower 2) (w := row (p + 2) m) fun x hx => by
    obtain ⟨b, hb, -, rfl⟩ := mem_row.1 hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Piece.lower, show p + 2 + j - 2 = p + j by omega,
      show p + 2 + j = p + j + 2 by omega]
    exact same_cross_valley_right (by omega) true
  rwa [map_lower_row (by omega), Nat.add_sub_cancel] at h'

/-- **A maximum inside a row** moves one place to the left through it. -/
theorem same_peak_row (p a b : ℕ) :
    Same ([Piece.peak (p + a + 1)] ++ row p (a + 2 + b))
      (row p (a + b) ++ [.peak (p + a)]) := by
  rw [row_add p (a + 2) b, row_succ, row_succ, row_add p a b, show p + (a + 2) = p + a + 2 by omega,
    show p + (a + 1) = p + a + 1 by omega]
  have h1 : Same ([Piece.peak (p + a + 1)] ++ row p a) (row p a ++ [.peak (p + a + 1)]) :=
    same_peak_row_left le_rfl
  have h2 : Same [Piece.peak (p + a + 1), σ (p + a), σ (p + a + 1)] [.peak (p + a)] :=
    ((same_turn_peak (p + a) true).mid [] [σ (p + a + 1)] rfl rfl).trans
      (by simpa [σ] using (same_bigon (p + a + 1) false).left [.peak (p + a)])
  refine (h1.mid [] ([σ (p + a)] ++ [σ (p + a + 1)] ++ row (p + a + 2) b) (by simp) rfl).trans ?_
  refine (h2.mid (row p a) (row (p + a + 2) b) (by simp) rfl).trans ?_
  exact (same_peak_row_right (m := b) (le_refl (p + a))).mid (row p a) [] (by simp) (by simp)

/-- **A minimum inside a row** moves one place to the right through it. -/
theorem same_row_valley (p a b : ℕ) :
    Same (row p (a + 2 + b) ++ [.valley (p + a)])
      ([Piece.valley (p + a + 1)] ++ row p (a + b)) := by
  rw [row_add p (a + 2) b, row_succ, row_succ, row_add p a b, show p + (a + 2) = p + a + 2 by omega,
    show p + (a + 1) = p + a + 1 by omega]
  have h1 : Same (row (p + a + 2) b ++ [.valley (p + a)])
      ([Piece.valley (p + a)] ++ row (p + a) b) :=
    same_row_valley_right le_rfl
  have h2 : Same [σ (p + a), σ (p + a + 1), .valley (p + a)] [.valley (p + a + 1)] :=
    ((same_turn_valley' (p + a) true).mid [σ (p + a)] [] rfl rfl).trans
      (by simpa [σ] using (same_bigon (p + a) true).right [.valley (p + a + 1)])
  refine (h1.mid (row p a ++ [σ (p + a)] ++ [σ (p + a + 1)]) [] (by simp) rfl).trans ?_
  refine (h2.mid (row p a) (row (p + a) b) (by simp) rfl).trans ?_
  exact (same_row_valley_left (le_refl (p + a + 1))).mid [] (row (p + a) b) (by simp) (by simp)

/-- Crossings with the smoothing `0` horizontal in the places `p + m - 1, ..., p + 1, p`. -/
def negRow (p : ℕ) : ℕ → List Piece
  | 0 => []
  | m + 1 => .cross (p + m) false :: negRow p m

theorem mem_negRow {p m : ℕ} {x : Piece} (h : x ∈ negRow p m) :
    ∃ b, p ≤ b ∧ b < p + m ∧ x = .cross b false := by
  induction m with
  | zero => simp [negRow] at h
  | succ m ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨p + m, by omega, by omega, rfl⟩
    · obtain ⟨b, h1, h2, e⟩ := ih h
      exact ⟨b, h1, by omega, e⟩

/-- A row turned over a maximum. -/
theorem same_peak_negRow (p m : ℕ) :
    Same ([Piece.peak p] ++ row (p + 1) m) ([Piece.peak (p + m)] ++ negRow p m) := by
  induction m with
  | zero => exact Moves.refl _
  | succ m ih =>
    rw [row_succ]
    refine (ih.mid [] [σ (p + 1 + m)] (by simp) rfl).trans ?_
    have h1 : Same (negRow p m ++ [σ (p + 1 + m)]) ([σ (p + 1 + m)] ++ negRow p m) := by
      simpa using same_past' (x := σ (p + 1 + m)) id (w := negRow p m) fun x hx => by
        obtain ⟨b, -, hb, rfl⟩ := mem_negRow hx
        exact same_cross_cross (Or.inl (by omega)) false true
    refine (h1.mid [Piece.peak (p + m)] [] (by simp) rfl).trans ?_
    exact (same_turn_peak' (p + m) true).mid [] (negRow p m)
      (by simp [σ, Nat.add_assoc, Nat.add_comm 1]) (by simp [negRow, Nat.add_assoc])

/-- A row turned under a minimum. -/
theorem same_negRow_valley (p m : ℕ) :
    Same (row p m ++ [.valley (p + m)]) (negRow (p + 1) m ++ [.valley p]) := by
  induction m with
  | zero => exact Moves.refl _
  | succ m ih =>
    rw [row_succ]
    refine ((same_turn_valley (p + m) true).mid (row p m) [] (by simp [σ, Nat.add_assoc])
      rfl).trans ?_
    have h1 : Same (row p m ++ [Piece.cross (p + m + 1) false])
        ([Piece.cross (p + m + 1) false] ++ row p m) := by
      simpa using same_past' (x := .cross (p + m + 1) false) id (w := row p m) fun x hx => by
        obtain ⟨b, -, hb, rfl⟩ := mem_row.1 hx
        exact same_cross_cross (Or.inl (by omega)) true false
    refine (h1.mid [] [Piece.valley (p + m)] (by simp) rfl).trans ?_
    exact ih.mid [Piece.cross (p + m + 1) false] [] (by simp)
      (by simp [negRow, Nat.add_right_comm p m 1])

/-- A row undoes the row with horizontal smoothings. -/
theorem same_negRow_row (p m : ℕ) : Same (negRow p m ++ row p m) [] := by
  induction m with
  | zero => exact Moves.refl _
  | succ m ih =>
    rw [row_succ]
    refine (ih.mid [Piece.cross (p + m) false] [σ (p + m)] (by simp [negRow]) rfl).trans ?_
    exact same_bigon (p + m) false

/-- A row is undone by the row with horizontal smoothings. -/
theorem same_row_negRow (p m : ℕ) : Same (row p m ++ negRow p m) [] := by
  induction m with
  | zero => exact Moves.refl _
  | succ m ih =>
    rw [row_succ]
    refine ((same_bigon (p + m) true).mid (row p m) (negRow p m) (by simp [negRow, σ])
      rfl).trans ?_
    simpa using ih

/-- **Two rows cancel on a maximum** whose two strands they move. -/
theorem same_peak_rows (p m : ℕ) :
    Same ([Piece.peak p] ++ row (p + 1) m ++ row p m) [.peak (p + m)] :=
  ((same_peak_negRow p m).right (row p m)).trans
    ((same_negRow_row p m).mid [Piece.peak (p + m)] [] (by simp) (by simp))

/-- **Two rows cancel on a minimum** whose two strands they move. -/
theorem same_rows_valley (p m : ℕ) :
    Same (row (p + 1) m ++ row p m ++ [.valley (p + m)]) [.valley p] :=
  ((same_negRow_valley p m).mid (row (p + 1) m) [] (by simp) rfl).trans
    ((same_row_negRow (p + 1) m).mid [] [Piece.valley p] (by simp) (by simp))

/-- A crossing moves from the bottom of a row to the top, one place to the right. -/
theorem same_row_cross {p a b : ℕ} :
    Same (row p (a + 2 + b) ++ [σ (p + a)]) ([σ (p + a + 1)] ++ row p (a + 2 + b)) := by
  rw [row_add p (a + 2) b, row_succ, row_succ, show p + (a + 2) = p + a + 2 by omega,
    show p + (a + 1) = p + a + 1 by omega]
  have h1 : Same (row (p + a + 2) b ++ [σ (p + a)]) ([σ (p + a)] ++ row (p + a + 2) b) := by
    simpa using same_past' (x := σ (p + a)) id (w := row (p + a + 2) b) fun x hx => by
      obtain ⟨c, hc, -, rfl⟩ := mem_row.1 hx
      exact same_cross_cross (Or.inr (by omega)) true true
  have h2 : Same (row p a ++ [σ (p + a + 1)]) ([σ (p + a + 1)] ++ row p a) := by
    simpa using same_past' (x := σ (p + a + 1)) id (w := row p a) fun x hx => by
      obtain ⟨c, -, hc, rfl⟩ := mem_row.1 hx
      exact same_cross_cross (Or.inl (by omega)) true true
  refine (h1.mid (row p a ++ [σ (p + a)] ++ [σ (p + a + 1)]) [] (by simp) rfl).trans ?_
  refine (Same.mid (moves_braid (p + a)) (row p a) (row (p + a + 2) b)
    (by simp [σ, Nat.add_assoc]) rfl).trans ?_
  exact h2.mid [] ([σ (p + a)] ++ [σ (p + a + 1)] ++ row (p + a + 2) b) (by simp [σ])
    (by simp [σ, Nat.add_assoc])

/-! ### Words between given numbers of strands -/

/-- The word starts on `a` strands and ends on `b`, all of its pieces inside. -/
inductive Fits : ℕ → List Piece → ℕ → Prop
  /-- The empty word. -/
  | nil (a : ℕ) : Fits a [] a
  /-- A crossing of two of the strands. -/
  | cross {a b i : ℕ} {v : Bool} {w : List Piece} :
      i + 2 ≤ a → Fits a w b → Fits a (.cross i v :: w) b
  /-- A new pair among the strands. -/
  | peak {a b i : ℕ} {w : List Piece} : i ≤ a → Fits (a + 2) w b → Fits a (.peak i :: w) b
  /-- Two of the strands joined. -/
  | valley {a b i : ℕ} {w : List Piece} : i ≤ a → Fits a w b → Fits (a + 2) (.valley i :: w) b

theorem Fits.append {a b c : ℕ} {w w' : List Piece} (h : Fits a w b) (h' : Fits b w' c) :
    Fits a (w ++ w') c := by
  induction h with
  | nil a => exact h'
  | cross hi _ ih => exact .cross hi (ih h')
  | peak hi _ ih => exact .peak hi (ih h')
  | valley hi _ ih => exact .valley hi (ih h')

theorem fits_row {a p m : ℕ} (h : p + m + 1 ≤ a) : Fits a (row p m) a := by
  induction m with
  | zero => exact .nil a
  | succ m ih =>
    rw [row_succ]
    exact (ih (by omega)).append (.cross (by omega) (.nil a))

/-- **A maximum to the right passes a word downwards.** -/
theorem Fits.same_peak {a b : ℕ} {w : List Piece} (h : Fits a w b) (q : ℕ) :
    Same ([Piece.peak (a + q)] ++ w) (w ++ [.peak (b + q)]) := by
  induction h with
  | nil a => exact Moves.refl _
  | @cross a b i v w hi _ ih =>
    exact ((same_peak_cross_left (i := a + q) (j := i) (by omega) v).mid [] w rfl rfl).trans
      (ih.left [_])
  | @peak a b i w hi _ ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 : Same [Piece.peak (i + t + q), .peak i] [.peak i, .peak (i + t + 2 + q)] := by
      simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_left_comm _ 2,
        Nat.add_comm 2] using same_commute' (P := .peak 0) rfl (.peak (t + q)) i
    exact (h1.mid [] w rfl rfl).trans (ih.left [_])
  | @valley a b i w hi _ ih =>
    have h1 : Same [Piece.peak (a + 2 + q), .valley i] [.valley i, .peak (a + q)] := by
      rw [show a + 2 + q = a + q + 2 by omega]
      exact same_peak_valley_left (by omega)
    exact (h1.mid [] w rfl rfl).trans (ih.left [_])

/-- **A minimum to the right passes a word upwards.** -/
theorem Fits.same_valley {a b : ℕ} {w : List Piece} (h : Fits a w b) (q : ℕ) :
    Same (w ++ [Piece.valley (b + q)]) ([Piece.valley (a + q)] ++ w) := by
  induction h with
  | nil a => exact Moves.refl _
  | @cross a b i v w hi _ ih =>
    exact (ih.left [Piece.cross i v]).trans
      ((same_cross_valley_left (i := a + q) (j := i) (by omega) v).mid [] w rfl rfl)
  | @peak a b i w hi _ ih =>
    have h1 : Same [Piece.peak i, .valley (a + 2 + q)] [.valley (a + q), .peak i] := by
      rw [show a + 2 + q = a + q + 2 by omega]
      exact same_peak_valley_right (by omega)
    exact (ih.left [Piece.peak i]).trans (h1.mid [] w rfl rfl)
  | @valley a b i w hi _ ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 : Same [Piece.valley i, .valley (i + t + q)] [.valley (i + t + 2 + q), .valley i] := by
      simpa [Piece.shift, Piece.inSize, Piece.outSize, Nat.add_assoc, Nat.add_left_comm _ 2,
        Nat.add_comm 2] using same_commute (P := .valley 0) rfl (.valley (t + q)) i
    exact (ih.left [Piece.valley i]).trans (h1.mid [] w rfl rfl)

end PlatWord

end KhovanovB
