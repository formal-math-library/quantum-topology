/-
Turnbacks slide through a grid of crossings whose old crossings are marked.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedExchange

/-!
# Turnbacks and marked grids

A turnback that joins two unmarked neighbours above a grid of crossings goes below it.  The marked
crossings only pass the turnback; the two rows or columns of the unmarked pair disappear or appear.

## Main definitions

* `FoamCat.IsMarkedTurn`: an unmarked pair is inserted in a list of marks, or taken out.

## Main results

* `FoamCat.markedGrid_turnback_right`, `FoamCat.markedGrid_turnback_left`: turnbacks on the crossed
  and on the crossing strands.
-/

namespace FoamCat

open PlanarPiece
open MarkedWord (plain)

variable (o : Bool)

theorem word_markedRow (x : Bool) : ∀ ys : List Bool,
    (markedRow o x ys).word = crossingRow o ys.length
  | [] => rfl
  | y :: ys => by
    rw [markedRow, MarkedWord.word, List.map_cons, ← MarkedWord.word, MarkedWord.word_move,
      word_markedRow x ys]
    rfl

theorem word_markedGrid (ys : List Bool) : ∀ xs : List Bool,
    (markedGrid o xs ys).word = grid o xs.length ys.length
  | [] => rfl
  | x :: xs => by
    rw [markedGrid, MarkedWord.word, List.map_append, ← MarkedWord.word, ← MarkedWord.word,
      MarkedWord.word_move, word_markedGrid ys xs, word_markedRow]
    rfl

theorem IsCrossingList.move {W : MarkedWord} (h : IsCrossingList W) (c : ℕ) :
    IsCrossingList (W.move c) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  obtain ⟨i, o', h'⟩ := h p hp
  exact ⟨c + i, o', by simp [h']⟩

theorem isCrossingList_markedRow (x : Bool) : ∀ ys : List Bool, IsCrossingList (markedRow o x ys)
  | [] => by simp [markedRow]
  | y :: ys => by
    rw [markedRow]
    exact List.forall_mem_cons.2 ⟨⟨0, o, rfl⟩, (isCrossingList_markedRow x ys).move 1⟩

theorem isCrossingList_markedGrid (ys : List Bool) : ∀ xs : List Bool,
    IsCrossingList (markedGrid o xs ys)
  | [] => by simp [markedGrid]
  | x :: xs => by
    rw [markedGrid]
    exact List.forall_mem_append.2
      ⟨(isCrossingList_markedGrid ys xs).move 1, isCrossingList_markedRow o x ys⟩

/-- A strand without mark has no marked crossings. -/
theorem markedRow_false : ∀ ys : List Bool, markedRow o false ys = plain (crossingRow o ys.length)
  | [] => rfl
  | y :: ys => by
    rw [markedRow, markedRow_false ys, MarkedWord.move_plain]
    rfl

theorem fits_markedRow (x : Bool) (ys : List Bool) :
    Fits (ys.length + 1) (markedRow o x ys).word := by
  rw [word_markedRow]
  exact (fits_crossingRow o ys.length).1

/-! ### Turnbacks and one row -/

/-- The crossings with an unmarked pair come first. -/
theorem markedRow_false_false (x : Bool) (v : List Bool) : markedRow o x (false :: false :: v) =
    plain [.cross 0 o, .cross 1 o] ++ (markedRow o x v).move 2 := by
  rw [markedRow, markedRow, Bool.and_false, MarkedWord.move, List.map_cons, ← MarkedWord.move,
    MarkedWord.move_move]
  rfl

/-- A cap on an unmarked pair of the crossed strands above a row goes below it. -/
theorem markedRow_cap (x : Bool) (v : List Bool) : ∀ u : List Bool,
    MarkedMove (u.length + v.length + 3)
      (markedRow o x (u ++ false :: false :: v) ++ plain [.cap u.length])
      ((.cap (u.length + 1), false) :: markedRow o x (u ++ v))
  | [] => by
    have hI := MarkedMove.interchange (m := 2) (w := [.cap 0]) (by simp [PlanarPiece.crossings])
      ⟨by simp [place, ins], trivial⟩ (isCrossingList_markedRow o x v) (fits_markedRow o x v)
    simp only [wordAfter, PlanarPiece.after, Nat.sub_self, MarkedWord.move_zero] at hI
    have h₁ : MarkedMove (v.length + 3) (plain [.cross 0 o, .cross 1 o] ++
          ((markedRow o x v).move 2 ++ plain [.cap 0]))
        (plain [.cross 0 o, .cross 1 o] ++ (plain [.cap 0] ++ markedRow o x v)) := by
      refine MarkedMove.append_left ⟨by simp [place, ins], by simp [place, ins, PlanarPiece.after],
        trivial⟩ ?_
      simpa [wordAfter, PlanarPiece.after, show v.length + 3 = 2 + (v.length + 1) by omega] using
        hI.symm
    have h₂ := (MarkedMove.plain (WordMove.pairCap (n := v.length + 3) (i := 0) (j := 1) o
      (Or.inr rfl) (by omega) (by omega))).append (markedRow o x v)
    rw [List.nil_append, List.length_nil, Nat.zero_add, markedRow_false_false, List.append_assoc]
    exact h₁.trans h₂
  | y :: u => by
    have ih := (markedRow_cap x v u).move 1
    have h₁ := MarkedMove.cons (n := u.length + v.length + 4) (.cross 0 o, x && y)
      (by simp [place, ins]) (by
        rw [show PlanarPiece.after (.cross 0 o, x && y).1 (u.length + v.length + 4) =
          1 + (u.length + v.length + 3) by simp [PlanarPiece.after]; omega]
        exact ih)
    have h₂ := (MarkedMove.exchange_left (n := u.length + v.length + 4) (.cap u.length)
      rfl 0 o (x && y) (by simp [place, ins]; omega)).append ((markedRow o x (u ++ v)).move 1)
    rw [show (y :: u).length + v.length + 3 = u.length + v.length + 4 by simp; omega]
    refine (MarkedMove.of_eq ?_).trans (h₁.trans ((MarkedMove.of_eq ?_).trans
      (h₂.trans (MarkedMove.of_eq ?_))))
    · simp [markedRow, Nat.add_comm 1]
    · simp [Nat.add_comm 1, Nat.add_comm 2]
    · simp [markedRow, Nat.add_comm 2]

/-- A cup on the crossed strands above a row goes below it as an unmarked pair. -/
theorem markedRow_cup (x : Bool) (v : List Bool) : ∀ u : List Bool,
    MarkedMove (u.length + v.length + 1) (markedRow o x (u ++ v) ++ plain [.cup u.length])
      ((.cup (u.length + 1), false) :: markedRow o x (u ++ false :: false :: v))
  | [] => by
    have hI := MarkedMove.interchange (m := 0) (w := [.cup 0]) (by simp [PlanarPiece.crossings])
      ⟨by simp [place, ins], trivial⟩ (isCrossingList_markedRow o x v) (fits_markedRow o x v)
    simp only [wordAfter, PlanarPiece.after, MarkedWord.move_zero, Nat.zero_add] at hI
    have h₂ := (MarkedMove.plain (WordMove.pairCup (n := v.length + 1) (i := 1) (j := 0) o
      (Or.inl rfl) (by omega) (by omega))).append ((markedRow o x v).move 2)
    rw [List.nil_append, List.length_nil, Nat.zero_add, List.nil_append, markedRow_false_false]
    exact (h₂.trans hI).symm
  | y :: u => by
    have h₁ := MarkedMove.cons (n := u.length + v.length + 2) (.cross 0 o, x && y)
      (by simp [place, ins]) (by
        rw [show PlanarPiece.after (.cross 0 o, x && y).1 (u.length + v.length + 2) =
          1 + (u.length + v.length + 1) by simp [PlanarPiece.after]; omega]
        exact (markedRow_cup x v u).move 1)
    have h₂ := (MarkedMove.exchange_left (n := u.length + v.length + 2) (.cup u.length)
      rfl 0 o (x && y) (by simp [place, ins]; omega)).append
        ((markedRow o x (u ++ false :: false :: v)).move 1)
    rw [show (y :: u).length + v.length + 1 = u.length + v.length + 2 by simp; omega]
    refine (MarkedMove.of_eq ?_).trans (h₁.trans ((MarkedMove.of_eq ?_).trans
      (h₂.trans (MarkedMove.of_eq ?_))))
    · simp [markedRow, Nat.add_comm 1]
    · simp [Nat.add_comm 1, Nat.add_comm 2]
    · simp [markedRow, Nat.add_comm 2]

/-- An unmarked pair is inserted at the place `c` of a list of marks, or taken out there. -/
def IsMarkedTurn (c : ℕ) (ys ys' : List Bool) : Prop :=
  ys' = ys ∨ ∃ u v, u.length = c ∧ (ys = u ++ v ∧ ys' = u ++ false :: false :: v ∨
    ys = u ++ false :: false :: v ∧ ys' = u ++ v)

theorem IsMarkedTurn.isTurnback {c : ℕ} {ys ys' : List Bool} (h : IsMarkedTurn c ys ys') :
    IsTurnback c ys.length ys'.length := by
  rcases h with rfl | ⟨u, v, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨by simp; omega, by simp⟩)
  · exact Or.inr (Or.inr ⟨by simp; omega, by simp⟩)

theorem turnback_cap (c B : ℕ) : turnback c (B + 2) B = [.cap c] := by
  rw [turnback, if_neg (by omega), if_pos rfl]

theorem length_append_pair (u v : List Bool) :
    (u ++ false :: false :: v).length = (u ++ v).length + 2 := by
  simp [Nat.add_assoc]

/-- **A turnback on the crossed strands above a row goes below it.** -/
theorem markedRow_turnback {c : ℕ} {ys ys' : List Bool} (h : IsMarkedTurn c ys ys') (x : Bool) :
    MarkedMove (ys.length + 1) (markedRow o x ys ++ plain (turnback c ys.length ys'.length))
      (plain (turnback (c + 1) ys.length ys'.length) ++ markedRow o x ys') := by
  rcases h with rfl | ⟨u, v, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simpa [turnback] using MarkedMove.refl _ _
  · have := markedRow_cup o x v u
    simpa [turnback, ← Nat.add_assoc] using this
  · rw [length_append_pair, turnback_cap, turnback_cap, List.length_append]
    exact markedRow_cap o x v u

/-! ### Turnbacks and grids -/

theorem fits_markedGrid (xs ys : List Bool) :
    Fits (xs.length + ys.length) (markedGrid o xs ys).word ∧
      wordAfter (xs.length + ys.length) (markedGrid o xs ys).word = xs.length + ys.length := by
  rw [word_markedGrid]
  exact fits_grid o xs.length ys.length

/-- **A turnback on the crossed strands above a grid goes below it.** -/
theorem markedGrid_turnback_right {c : ℕ} {ys ys' : List Bool} (h : IsMarkedTurn c ys ys') :
    ∀ xs : List Bool, MarkedMove (xs.length + ys.length)
      (markedGrid o xs ys ++ plain (turnback c ys.length ys'.length))
      (plain (turnback (xs.length + c) ys.length ys'.length) ++ markedGrid o xs ys')
  | [] => by simpa [markedGrid] using MarkedMove.refl _ _
  | x :: xs => by
    obtain ⟨g, g'⟩ := fits_markedGrid o xs ys
    have e : (x :: xs).length + ys.length = 1 + (xs.length + ys.length) := by simp; omega
    have h₁ : MarkedMove ((x :: xs).length + ys.length)
        (markedGrid o (x :: xs) ys ++ plain (turnback c ys.length ys'.length))
        ((markedGrid o xs ys).move 1 ++
          (plain (turnback (c + 1) ys.length ys'.length) ++ markedRow o x ys')) := by
      rw [markedGrid, List.append_assoc]
      refine MarkedMove.append_left (by rw [MarkedWord.word_move, e]; exact g.move 1) ?_
      rw [MarkedWord.word_move, e, g.wordAfter_move 1, g',
        show 1 + (xs.length + ys.length) = ys.length + 1 + xs.length by omega]
      exact (markedRow_turnback o h x).pad xs.length
    refine h₁.trans ?_
    have h₂ := ((markedGrid_turnback_right h xs).move 1).append (markedRow o x ys')
    have hm : ∀ d, (plain (turnback d ys.length ys'.length)).move 1 =
        plain (turnback (1 + d) ys.length ys'.length) := fun d => by
      rw [MarkedWord.move_plain, map_move_turnback]
    rw [MarkedWord.move, MarkedWord.move, List.map_append, List.map_append, ← MarkedWord.move,
      ← MarkedWord.move, ← MarkedWord.move, ← MarkedWord.move, hm, hm, List.append_assoc,
      List.append_assoc] at h₂
    rw [e, markedGrid, Nat.add_comm c 1, show (x :: xs).length + c = 1 + (xs.length + c) by
      simp; omega]
    exact h₂

/-- A turnback on the crossing strands passes one more of them. -/
theorem markedGrid_step {xs xs' ys : List Bool} {t t' : PlanarPiece} (ht : t.crossings = 0)
    (hf : t.place + t.ins ≤ xs.length)
    (h : MarkedMove (xs.length + ys.length) (markedGrid o xs ys ++ [(t.move ys.length, false)])
      ((t', false) :: markedGrid o xs' ys)) (x : Bool) :
    MarkedMove ((x :: xs).length + ys.length)
      (markedGrid o (x :: xs) ys ++ [(t.move (ys.length + 1), false)])
      ((t'.move 1, false) :: markedGrid o (x :: xs') ys) := by
  obtain ⟨g, g'⟩ := fits_markedGrid o xs ys
  have e : (x :: xs).length + ys.length = 1 + (xs.length + ys.length) := by simp; omega
  have hI := MarkedMove.interchange_left (w := [t])
    (fun p hp => (List.mem_singleton.1 hp).symm ▸ ht) ⟨hf, trivial⟩
    (isCrossingList_markedRow o x ys) (fits_markedRow o x ys)
  have h₁ : MarkedMove ((x :: xs).length + ys.length)
      (markedGrid o (x :: xs) ys ++ [(t.move (ys.length + 1), false)])
      ((markedGrid o xs ys).move 1 ++ ((t.move (ys.length + 1), false) :: markedRow o x ys)) := by
    rw [markedGrid, List.append_assoc]
    refine MarkedMove.append_left (by rw [MarkedWord.word_move, e]; exact g.move 1) ?_
    rw [MarkedWord.word_move, e, g.wordAfter_move 1, g',
      show 1 + (xs.length + ys.length) = ys.length + 1 + xs.length by omega]
    exact hI
  refine h₁.trans ?_
  have h₂ := (h.move 1).append (markedRow o x ys)
  rw [e, markedGrid]
  simpa [Nat.add_comm 1] using h₂

/-- A cap on an unmarked pair of the crossing strands above a grid goes below it. -/
theorem markedGrid_cap (ys v : List Bool) : ∀ u : List Bool,
    MarkedMove ((u ++ false :: false :: v).length + ys.length)
      (markedGrid o (u ++ false :: false :: v) ys ++ [(.cap (ys.length + u.length), false)])
      ((.cap u.length, false) :: markedGrid o (u ++ v) ys)
  | [] => by
    obtain ⟨g, g'⟩ := fits_markedGrid o v ys
    have e : (false :: false :: v).length + ys.length = 2 + (v.length + ys.length) := by
      simp; omega
    have h₁ : MarkedMove ((false :: false :: v).length + ys.length)
        ((markedGrid o v ys).move 2 ++ plain ((crossingRow o ys.length).map (PlanarPiece.move 1) ++
          crossingRow o ys.length ++ [.cap ys.length]))
        ((markedGrid o v ys).move 2 ++ plain [.cap 0]) := by
      refine MarkedMove.append_left (by rw [MarkedWord.word_move, e]; exact g.move 2) ?_
      rw [MarkedWord.word_move, e, g.wordAfter_move 2, g',
        show 2 + (v.length + ys.length) = ys.length + 2 + v.length by omega]
      exact MarkedMove.plain ((crossingRow_crossingRow_cap o ys.length).pad v.length)
    have h₂ := MarkedMove.interchange (m := 2) (w := [.cap 0]) (by simp [PlanarPiece.crossings])
      ⟨by simp [place, ins], trivial⟩ (isCrossingList_markedGrid o ys v) g
    simp only [wordAfter, PlanarPiece.after, Nat.sub_self, MarkedWord.move_zero] at h₂
    rw [← e] at h₂
    refine (MarkedMove.of_eq ?_).trans (h₁.trans h₂.symm)
    rw [List.nil_append, markedGrid, markedGrid, markedRow_false]
    simp [Function.comp_def]
  | x :: u => by
    have := markedGrid_step o (xs := u ++ false :: false :: v) (t := .cap u.length)
      (t' := .cap u.length) rfl (by simp [place, ins]) (by simpa using markedGrid_cap ys v u) x
    simpa [Nat.add_comm 1, Nat.add_assoc] using this

/-- A cup on the crossing strands above a grid goes below it as an unmarked pair. -/
theorem markedGrid_cup (ys v : List Bool) : ∀ u : List Bool,
    MarkedMove ((u ++ v).length + ys.length)
      (markedGrid o (u ++ v) ys ++ [(.cup (ys.length + u.length), false)])
      ((.cup u.length, false) :: markedGrid o (u ++ false :: false :: v) ys)
  | [] => by
    obtain ⟨g, g'⟩ := fits_markedGrid o v ys
    have h₁ := MarkedMove.interchange (m := 0) (w := [.cup 0]) (by simp [PlanarPiece.crossings])
      ⟨by simp [place, ins], trivial⟩ (isCrossingList_markedGrid o ys v) g
    simp only [wordAfter, PlanarPiece.after, MarkedWord.move_zero, Nat.zero_add] at h₁
    have h₂ : MarkedMove (v.length + ys.length) (markedGrid o v ys ++ plain (.cup 0 ::
        ((crossingRow o ys.length).map (PlanarPiece.move 1) ++ crossingRow o ys.length)))
        (markedGrid o v ys ++ plain [.cup ys.length]) := by
      refine MarkedMove.append_left g ?_
      rw [g', Nat.add_comm]
      exact MarkedMove.plain ((cup_crossingRow_crossingRow o ys.length).pad v.length)
    have h₃ := h₁.append (plain ((crossingRow o ys.length).map (PlanarPiece.move 1) ++
      crossingRow o ys.length))
    refine ((MarkedMove.of_eq ?_).trans (h₃.trans ((MarkedMove.of_eq ?_).trans h₂))).symm
    · rw [List.nil_append, markedGrid, markedGrid, markedRow_false]
      simp [Function.comp_def]
    · simp
  | x :: u => by
    have := markedGrid_step o (xs := u ++ v) (t := .cup u.length) (t' := .cup u.length) rfl
      (by simp [place, ins]) (by simpa using markedGrid_cup ys v u) x
    simpa [Nat.add_comm 1, Nat.add_assoc] using this

/-- **A turnback on the crossing strands above a grid goes below it.** -/
theorem markedGrid_turnback_left {c : ℕ} {xs xs' : List Bool} (h : IsMarkedTurn c xs xs')
    (ys : List Bool) : MarkedMove (xs.length + ys.length)
      (markedGrid o xs ys ++ plain (turnback (ys.length + c) xs.length xs'.length))
      (plain (turnback c xs.length xs'.length) ++ markedGrid o xs' ys) := by
  rcases h with rfl | ⟨u, v, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simpa [turnback] using MarkedMove.refl _ _
  · have := markedGrid_cup o ys v u
    simpa [turnback, ← Nat.add_assoc] using this
  · have := markedGrid_cap o ys v u
    rw [length_append_pair] at this ⊢
    rw [turnback_cap, turnback_cap]
    exact this

end FoamCat
