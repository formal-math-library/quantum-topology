/-
Turnbacks slide through a cabled crossing whose old crossings are marked.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockSlide
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedGrid

/-!
# Turnbacks below a marked grid

The crossings of old parallels of a cabled crossing are marked.  The junction above it goes below
it by moves in which the marked crossings only pass turnbacks.

## Main results

* `FoamCat.marked_crossing_slide`: the junction above a cabled crossing.
* `FoamCat.markedGrid_getElem`: the marked crossings.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece
open MarkedWord (plain)

variable {r a : ℕ}

/-- The parallels of a strand with `b` old ones; a new pair is not marked. -/
def strandMarks (a : ℕ) (x : TangleStrand r) (b n : ℕ) : List Bool :=
  if n = b then List.replicate b true
  else
    List.replicate (turnbackPlace a x b n) true ++ [false, false] ++
      List.replicate (b - turnbackPlace a x b n) true

theorem turnbackPlace_le_left (a : ℕ) (x : TangleStrand r) (A B : ℕ) :
    turnbackPlace a x A B ≤ A := by
  unfold turnbackPlace
  split_ifs <;> omega

theorem strandMarks_self (a : ℕ) (x : TangleStrand r) (b : ℕ) :
    strandMarks a x b b = List.replicate b true :=
  if_pos rfl

theorem strandMarks_add_two (a : ℕ) (x : TangleStrand r) (b : ℕ) : strandMarks a x b (b + 2) =
    List.replicate (turnbackPlace a x b (b + 2)) true ++
      false :: false :: List.replicate (b - turnbackPlace a x b (b + 2)) true := by
  rw [strandMarks, if_neg (by omega), List.append_assoc]
  rfl

theorem length_strandMarks (a : ℕ) (x : TangleStrand r) {b n : ℕ} (h : n = b ∨ n = b + 2) :
    (strandMarks a x b n).length = n := by
  have := turnbackPlace_le_left a x b (b + 2)
  rcases h with h | h
  · rw [h, strandMarks_self, List.length_replicate]
  · rw [h, strandMarks_add_two]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega

/-- The old parallels stay when the new pair appears or disappears. -/
theorem isMarkedTurn_strandMarks (a : ℕ) (x : TangleStrand r) {b n n' : ℕ} (h : n = b ∨ n = b + 2)
    (h' : n' = b ∨ n' = b + 2) :
    IsMarkedTurn (turnbackPlace a x n n') (strandMarks a x b n) (strandMarks a x b n') := by
  have hb : strandMarks a x b b = List.replicate (turnbackPlace a x b (b + 2)) true ++
      List.replicate (b - turnbackPlace a x b (b + 2)) true := by
    have := turnbackPlace_le_left a x b (b + 2)
    rw [strandMarks_self, ← List.replicate_add]
    congr 1
    omega
  rcases h with h | h <;> rcases h' with h' | h' <;> subst n n'
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, List.length_replicate, Or.inl ⟨hb, strandMarks_add_two a x b⟩⟩
  · refine Or.inr ⟨_, _, List.length_replicate.trans ?_, Or.inr ⟨strandMarks_add_two a x b, hb⟩⟩
    rw [turnbackPlace, turnbackPlace, Nat.min_comm b]
  · exact Or.inl rfl

theorem isTurnWord_turnback (c A B : ℕ) : IsTurnWord (turnback c A B) := by
  unfold turnback
  split_ifs <;> simp [PlanarPiece.crossings]

theorem IsTurnWord.move {w : List PlanarPiece} (h : IsTurnWord w) (c : ℕ) :
    IsTurnWord (w.map (PlanarPiece.move c)) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [crossings_move]
  exact h q hq

/-- A junction consists of turnbacks. -/
theorem isTurnWord_rowWord : ∀ {w : List (TangleStrand r)} {As Bs : List ℕ},
    IsTurnRow a w As Bs → IsTurnWord (rowWord a w As Bs)
  | [], [], [], _ => by simp [rowWord, junctionWord]
  | x :: w, A :: As, B :: Bs, h => by
    rw [rowWord_cons]
    exact List.forall_mem_append.2 ⟨isTurnWord_turnback _ A B, (isTurnWord_rowWord h.2).move B⟩
  | [], _ :: _, _, h => h.elim
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

/-- **The two turnbacks above a marked grid go below it.** -/
theorem markedGrid_rowWord (o : Bool) {X X' Y Y' : List Bool} {x y : TangleStrand r}
    (hX : IsMarkedTurn (turnbackPlace a x X.length X'.length) X X')
    (hY : IsMarkedTurn (turnbackPlace a y Y.length Y'.length) Y Y') :
    MarkedMove (X.length + Y.length)
      (markedGrid o X Y ++ plain (rowWord a [y, x] [Y.length, X.length] [Y'.length, X'.length]))
      (plain (rowWord a [x, y] [X.length, Y.length] [X'.length, Y'.length]) ++
        markedGrid o X' Y') := by
  obtain ⟨fx, fx'⟩ := hX.isTurnback.fits
  obtain ⟨fy, fy'⟩ := hY.isTurnback.fits
  simp only [rowWord_cons, slotWord, map_move_turnback, show rowWord a ([] : List (TangleStrand r))
    [] [] = [] from rfl, List.map_nil, List.append_nil]
  have h₁ := (markedGrid_turnback_right o hY X).append
    (plain (turnback (Y'.length + turnbackPlace a x X.length X'.length) X.length X'.length))
  have h₂ := MarkedMove.append_left (n := X.length + Y.length)
    (U := plain ((turnback (turnbackPlace a y Y.length Y'.length) Y.length Y'.length).map
      (PlanarPiece.move X.length)))
    (by rw [MarkedWord.word_plain]; exact fy.move X.length) (by
      rw [MarkedWord.word_plain, fy.wordAfter_move, fy']
      exact markedGrid_turnback_left o hX Y')
  have h₃ := (MarkedMove.plain (WordMove.interchange fx fy).symm).append (markedGrid o X' Y')
  rw [fx'] at h₃
  simp only [map_move_turnback, plain, List.map_append, List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- A word of crossings in the middle passes turnbacks on its two sides, after turning turnbacks on
top of it into ones below. -/
theorem marked_slide_middle {p p' q m m' : ℕ} {u v T T' : List PlanarPiece} {W W' : MarkedWord}
    (hu : Fits p u) (hu' : wordAfter p u = p') (hut : IsTurnWord u) (hv : Fits q v)
    (hvt : IsTurnWord v) (hW : Fits m W.word) (hWc : IsCrossingList W) (hT : Fits m T')
    (hT' : wordAfter m T' = m') (hW' : Fits m' W'.word) (hWc' : IsCrossingList W')
    (h : MarkedMove m (W ++ plain T) (plain T' ++ W')) :
    MarkedMove (p + m + q)
      (W.move p ++ plain (u ++ (T ++ v.map (PlanarPiece.move m')).map (PlanarPiece.move p')))
      (plain (u ++ (T' ++ v.map (PlanarPiece.move m')).map (PlanarPiece.move p')) ++
        W'.move p') := by
  have e₁ : MarkedMove (p + m + q) (W.move p ++ plain u) (plain u ++ W.move p') :=
    (hu' ▸ (MarkedMove.interchange hut hu hWc hW).symm).pad q
  have h₁ := e₁.append (plain ((T ++ v.map (PlanarPiece.move m')).map (PlanarPiece.move p')))
  have h₂ : MarkedMove (m + q) (W ++ plain (T ++ v.map (PlanarPiece.move m')))
      (plain T' ++ (W' ++ plain (v.map (PlanarPiece.move m')))) := by
    simpa [List.append_assoc] using (h.pad q).append (plain (v.map (PlanarPiece.move m')))
  have h₃ : MarkedMove (m + q) (plain T' ++ (W' ++ plain (v.map (PlanarPiece.move m'))))
      (plain T' ++ (plain (v.map (PlanarPiece.move m')) ++ W')) := by
    refine MarkedMove.append_left (by rw [MarkedWord.word_plain]; exact hT.pad q) ?_
    rw [MarkedWord.word_plain, hT.wordAfter_pad, hT']
    exact MarkedMove.interchange_left hvt hv hWc' hW'
  have h₄ : MarkedMove (p + m + q) (plain u ++
      MarkedWord.move p' (W ++ plain (T ++ v.map (PlanarPiece.move m'))))
      (plain u ++
        MarkedWord.move p' (plain T' ++ (plain (v.map (PlanarPiece.move m')) ++ W'))) := by
    refine MarkedMove.append_left (by
      rw [MarkedWord.word_plain]; exact (hu.pad m).pad q) ?_
    rw [MarkedWord.word_plain, (hu.pad m).wordAfter_pad, hu.wordAfter_pad, hu', Nat.add_assoc]
    exact (h₂.trans h₃).move p'
  refine (MarkedMove.of_eq ?_).trans (h₁.trans ((MarkedMove.of_eq ?_).trans
    (h₄.trans (MarkedMove.of_eq ?_))))
  all_goals simp [Function.comp_def, List.append_assoc]

/-- **The junction above a cabled crossing goes below it**, and the old crossings only pass
turnbacks. -/
theorem marked_crossing_slide (o : Bool) {pw qw : List (TangleStrand r)} {P P' Q Q' : List ℕ}
    {b c α α' β β' : ℕ} (hP : IsTurnRow a pw P P') (hQ : IsTurnRow a qw Q Q')
    (hα : α = b ∨ α = b + 2 ∧ a ≤ b) (hα' : α' = b ∨ α' = b + 2 ∧ a ≤ b)
    (hβ : β = c ∨ β = c + 2 ∧ a ≤ c) (hβ' : β' = c ∨ β' = c + 2 ∧ a ≤ c)
    (x y : TangleStrand r) :
    MarkedMove (P.sum + (α + β) + Q.sum)
      ((markedGrid o (strandMarks a x b α) (strandMarks a y c β)).move P.sum ++
        plain (rowWord a (pw ++ [y, x] ++ qw) (P ++ [β, α] ++ Q) (P' ++ [β', α'] ++ Q')))
      (plain (rowWord a (pw ++ [x, y] ++ qw) (P ++ [α, β] ++ Q) (P' ++ [α', β'] ++ Q')) ++
        (markedGrid o (strandMarks a x b α') (strandMarks a y c β')).move P'.sum) := by
  have turn : ∀ {b n n' : ℕ}, (n = b ∨ n = b + 2 ∧ a ≤ b) → (n' = b ∨ n' = b + 2 ∧ a ≤ b) →
      IsTurnback a n n' := by
    unfold IsTurnback
    omega
  have two : ∀ {b n : ℕ}, (n = b ∨ n = b + 2 ∧ a ≤ b) → n = b ∨ n = b + 2 := by omega
  have h₁ : IsTurnRow a [y, x] [β, α] [β', α'] := ⟨turn hβ hβ', turn hα hα', trivial⟩
  have h₂ : IsTurnRow a [x, y] [α, β] [α', β'] := ⟨turn hα hα', turn hβ hβ', trivial⟩
  have lα := length_strandMarks a x (two hα)
  have lα' := length_strandMarks a x (two hα')
  have lβ := length_strandMarks a y (two hβ)
  have lβ' := length_strandMarks a y (two hβ')
  have hm : [α, β].sum = α + β := by simp
  have hm' : [β', α'].sum = α' + β' := by simp [Nat.add_comm]
  have hm'' : [α', β'].sum = α' + β' := by simp
  have hX := isMarkedTurn_strandMarks a x (two hα) (two hα')
  have hY := isMarkedTurn_strandMarks a y (two hβ) (two hβ')
  have hg := markedGrid_rowWord (a := a) o (X := strandMarks a x b α) (X' := strandMarks a x b α')
    (Y := strandMarks a y c β) (Y' := strandMarks a y c β') (x := x) (y := y)
    (by rwa [lα, lα']) (by rwa [lβ, lβ'])
  have f := fits_markedGrid o (strandMarks a x b α) (strandMarks a y c β)
  have f' := fits_markedGrid o (strandMarks a x b α') (strandMarks a y c β')
  rw [lα, lβ] at f
  rw [lα', lβ'] at f'
  rw [lα, lβ, lα', lβ'] at hg
  rw [List.append_assoc pw, List.append_assoc P, List.append_assoc P', rowWord_append hP,
    rowWord_append h₁, List.append_assoc pw, List.append_assoc P, List.append_assoc P',
    rowWord_append hP, rowWord_append h₂, hm', hm'']
  exact marked_slide_middle (fits_rowWord hP).1 (fits_rowWord hP).2 (isTurnWord_rowWord hP)
    (fits_rowWord hQ).1 (isTurnWord_rowWord hQ) f.1 (isCrossingList_markedGrid o _ _)
    (hm ▸ (fits_rowWord h₂).1) (hm ▸ hm'' ▸ (fits_rowWord h₂).2) f'.1
    (isCrossingList_markedGrid o _ _) hg

theorem length_markedRow (o x : Bool) (ys : List Bool) : (markedRow o x ys).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [markedRow, ih]

theorem markedRow_getElem (o x : Bool) : ∀ (ys : List Bool) (v : ℕ),
    (markedRow o x ys)[v]? = ys[v]?.map fun y => (.cross v o, x && y)
  | [], _ => rfl
  | y :: ys, 0 => rfl
  | y :: ys, v + 1 => by
    rw [markedRow, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_map,
      markedRow_getElem o x ys v, Option.map_map]
    simp [Function.comp_def, Nat.add_comm 1]

theorem take_markedRow (o x : Bool) : ∀ (ys : List Bool) (v : ℕ),
    (markedRow o x ys).take v = markedRow o x (ys.take v)
  | [], _ => by simp [markedRow]
  | y :: ys, 0 => rfl
  | y :: ys, v + 1 => by simp [markedRow, ← List.map_take, take_markedRow o x ys v]

theorem countP_move (c : ℕ) (W : MarkedWord) : (W.move c).countP Prod.snd = W.countP Prod.snd := by
  simp [Function.comp_def]

theorem countP_markedRow (o x : Bool) (ys : List Bool) :
    (markedRow o x ys).countP Prod.snd = [x].count true * ys.count true := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [markedRow, List.countP_cons, countP_move, ih]
    cases x <;> cases y <;> simp

theorem length_markedGrid (o : Bool) (ys : List Bool) : ∀ xs : List Bool,
    (markedGrid o xs ys).length = xs.length * ys.length
  | [] => by simp [markedGrid]
  | x :: xs => by
    simp [markedGrid, length_markedGrid o ys xs, length_markedRow, Nat.succ_mul]

theorem countP_markedGrid (o : Bool) (ys : List Bool) : ∀ xs : List Bool,
    (markedGrid o xs ys).countP Prod.snd = xs.count true * ys.count true
  | [] => by simp [markedGrid]
  | x :: xs => by
    rw [markedGrid, List.countP_append, countP_move, countP_markedGrid o ys xs, countP_markedRow,
      ← Nat.add_mul, Nat.add_comm, ← List.count_append, List.singleton_append]

/-- The crossing of two marked strands, and the marked crossings below it. -/
theorem markedGrid_getElem (o : Bool) {xs ys : List Bool} {u v : ℕ} (hu : xs[u]? = some true)
    (hv : ys[v]? = some true) :
    (markedGrid o xs ys)[(xs.length - 1 - u) * ys.length + v]? = some (.cross (u + v) o, true) ∧
      ((markedGrid o xs ys).take ((xs.length - 1 - u) * ys.length + v)).countP Prod.snd =
        (xs.drop (u + 1)).count true * ys.count true + (ys.take v).count true := by
  induction xs generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    have hl : ((markedGrid o xs ys).move 1).length = xs.length * ys.length := by
      rw [List.length_map, length_markedGrid]
    rw [markedGrid]
    cases u with
    | zero =>
      obtain rfl : x = true := by simpa using hu
      rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, ← hl]
      constructor
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, markedRow_getElem, hv]
        simp
      · rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
          List.countP_append, countP_move, countP_markedGrid, take_markedRow, countP_markedRow]
        simp
    | succ u =>
      rw [List.getElem?_cons_succ] at hu
      obtain ⟨h₁, h₂⟩ := ih hu
      have hu' : u < xs.length := (List.getElem?_eq_some_iff.1 hu).1
      have hv' : v < ys.length := (List.getElem?_eq_some_iff.1 hv).1
      have hlt : (xs.length - 1 - u) * ys.length + v < ((markedGrid o xs ys).move 1).length :=
        calc _ < (xs.length - 1 - u) * ys.length + ys.length := by omega
          _ = (xs.length - 1 - u + 1) * ys.length := (Nat.succ_mul _ _).symm
          _ ≤ _ := by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)
      rw [List.length_cons, Nat.add_sub_cancel,
        show xs.length - (u + 1) = xs.length - 1 - u by omega]
      constructor
      · rw [List.getElem?_append_left hlt, List.getElem?_map, h₁]
        simp [Nat.add_comm 1, Nat.add_right_comm]
      · rw [List.take_append, Nat.sub_eq_zero_of_le hlt.le, List.take_zero, List.append_nil,
          ← List.map_take, countP_move, h₂, List.drop_succ_cons]

end FoamCat
