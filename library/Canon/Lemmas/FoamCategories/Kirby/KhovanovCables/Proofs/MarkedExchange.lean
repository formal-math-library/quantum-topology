/-
Turnbacks pass words of crossings, marked or not, on other strands.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedMove

/-!
# Exchange of turnbacks and marked crossings

The moves of marked words are kept when strands are added on either side or pieces below, and a word
of turnbacks passes a word of crossings on other strands.

## Main results

* `FoamCat.MarkedMove.move`, `FoamCat.MarkedMove.pad`: strands may be added on either side.
* `FoamCat.MarkedMove.interchange`, `FoamCat.MarkedMove.interchange_left`: turnbacks pass crossings.
-/

namespace FoamCat

open PlanarPiece
open MarkedWord (plain)

namespace MarkedWord

@[simp] theorem word_plain (w : List PlanarPiece) : (plain w).word = w := by
  simp [Function.comp_def]

theorem word_move (c : ℕ) (W : MarkedWord) :
    (W.move c).word = W.word.map (PlanarPiece.move c) := by
  simp [Function.comp_def]

theorem move_plain (c : ℕ) (w : List PlanarPiece) :
    (plain w).move c = plain (w.map (PlanarPiece.move c)) := by
  simp [Function.comp_def]

theorem move_move (c d : ℕ) (W : MarkedWord) : (W.move d).move c = W.move (c + d) := by
  simp [Function.comp_def, Prod.map]

theorem move_zero (W : MarkedWord) : W.move 0 = W := by
  have : Prod.map (PlanarPiece.move 0) (id : Bool → Bool) = id :=
    funext fun p => Prod.ext (PlanarPiece.move_zero p.1) rfl
  rw [MarkedWord.move, this, List.map_id]

end MarkedWord

namespace MarkedMove

variable {n : ℕ} {W W' : MarkedWord}

/-- Equal words are equivalent. -/
theorem of_eq (h : W = W') : MarkedMove n W W' := h ▸ refl n W

/-- A move behind a word that fits. -/
theorem append_left : ∀ {n : ℕ} {U W W' : MarkedWord}, Fits n U.word →
    MarkedMove (wordAfter n U.word) W W' → MarkedMove n (U ++ W) (U ++ W')
  | _, [], _, _, _, h => h
  | _, p :: _, _, _, hU, h => cons p hU.1 (append_left hU.2 h)

/-- Strands may be added on the left. -/
theorem move (c : ℕ) (h : MarkedMove n W W') : MarkedMove (c + n) (W.move c) (W'.move c) := by
  induction h with
  | @plain n w w' h =>
    rw [MarkedWord.move_plain, MarkedWord.move_plain]
    exact plain (h.move c)
  | @right n t i o ht h =>
    simpa [Nat.add_assoc] using right (n := c + n) (t.move c) i o (by simpa using ht)
      (by simp only [place_move, ins_move]; omega)
  | @left n t i o ht h h' =>
    exact left (n := c + n) (t.move c) (c + i) o (by simpa using ht)
      (by simp only [place_move]; omega) (by simp only [place_move, ins_move]; omega)
  | refl => exact refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @cons n p _ _ hp _ ih =>
    refine cons (Prod.map (PlanarPiece.move c) id p)
      (by simp only [Prod.map_fst, place_move, ins_move]; omega) ?_
    rw [Prod.map_fst, after_move hp]
    exact ih
  | append V _ ih =>
    rw [MarkedWord.move, MarkedWord.move, List.map_append, List.map_append]
    exact ih.append _

/-- Strands may be added on the right. -/
theorem pad (m : ℕ) (h : MarkedMove n W W') : MarkedMove (n + m) W W' := by
  induction h with
  | plain h => exact plain (h.pad m)
  | right t i o ht h => exact right t i o ht (by omega)
  | left t i o ht h h' => exact left t i o ht h (by omega)
  | refl => exact refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @cons n p _ _ hp _ ih =>
    refine cons p (by omega) ?_
    rw [after_pad hp]
    exact ih
  | append V _ ih => exact ih.append V

end MarkedMove

/-- A word of turnbacks. -/
abbrev IsTurnWord (w : List PlanarPiece) : Prop := ∀ p ∈ w, p.crossings = 0

/-- A word of crossings, marked or not. -/
abbrev IsCrossingList (W : MarkedWord) : Prop := ∀ q ∈ W, ∃ i o, q.1 = .cross i o

namespace MarkedMove

/-- A turnback passes a crossing on its right. -/
theorem exchange {n : ℕ} (t : PlanarPiece) (ht : t.crossings = 0) (i : ℕ) (o m : Bool)
    (h : t.place + t.ins + (i + 2) ≤ n) :
    MarkedMove n [(t, false), (.cross (t.place + t.outs + i) o, m)]
      [(.cross (t.place + t.ins + i) o, m), (t, false)] := by
  cases m with
  | true => exact right t i o ht h
  | false => exact plain (WordMove.exchange t (.cross i o) (by simpa [place, ins] using h))

/-- A turnback passes a crossing on its left. -/
theorem exchange_left {n : ℕ} (t : PlanarPiece) (ht : t.crossings = 0) (i : ℕ) (o m : Bool)
    (h : i + 2 + (t.place + t.ins) ≤ n) :
    MarkedMove n [(.cross i o, m), (t.move (i + 2), false)]
      [(t.move (i + 2), false), (.cross i o, m)] := by
  cases m with
  | true =>
    exact (left (t.move (i + 2)) i o (by simpa using ht) (by simp)
      (by simp only [place_move, ins_move]; omega)).symm
  | false => exact plain (WordMove.exchange (.cross i o) t (by simpa [place, ins] using h))

/-- A turnback passes a word of crossings on the strands to its right. -/
theorem piece_interchange {m : ℕ} {t : PlanarPiece} (ht : t.crossings = 0)
    (hp : t.place + t.ins ≤ m) : ∀ {m' : ℕ} {V : MarkedWord}, IsCrossingList V → Fits m' V.word →
      MarkedMove (m + m') ((t, false) :: MarkedWord.move (t.after m) V)
        (MarkedWord.move m V ++ [(t, false)])
  | _, [], _, _ => refl _ _
  | m', (q, b) :: V, hV, hv => by
    obtain ⟨i, o, rfl : q = .cross i o⟩ := hV _ List.mem_cons_self
    have ha := after_add_ins hp
    have hq : i + 2 ≤ m' := hv.1
    have h₁ := exchange t ht (m - (t.place + t.ins) + i) o b (n := m + m') (by omega)
    rw [show t.place + t.outs + (m - (t.place + t.ins) + i) = t.after m + i by omega,
      show t.place + t.ins + (m - (t.place + t.ins) + i) = m + i by omega] at h₁
    exact (h₁.append (MarkedWord.move (t.after m) V)).trans
      (cons (.cross (m + i) o, b) (by simp only [place, ins]; omega)
        (piece_interchange ht hp (fun q hq => hV q (List.mem_cons_of_mem _ hq)) hv.2))

/-- **A word of turnbacks passes a word of crossings on its right.** -/
theorem interchange : ∀ {m m' : ℕ} {w : List PlanarPiece} {V : MarkedWord}, IsTurnWord w →
    Fits m w → IsCrossingList V → Fits m' V.word →
      MarkedMove (m + m') (MarkedWord.plain w ++ V.move (wordAfter m w))
        (V.move m ++ MarkedWord.plain w)
  | _, _, [], _, _, _, _, _ => of_eq (List.append_nil _).symm
  | m, m', p :: w, V, hw, hf, hV, hv => by
    have h₁ : MarkedMove (m + m')
        ((p, false) :: (MarkedWord.plain w ++ V.move (wordAfter m (p :: w))))
        ((p, false) :: (V.move (p.after m) ++ MarkedWord.plain w)) := by
      refine cons (p, false) (by have := hf.1; simp only; omega) ?_
      rw [after_pad hf.1]
      exact interchange (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hf.2 hV hv
    refine h₁.trans ?_
    have h₂ := (piece_interchange (hw p List.mem_cons_self) hf.1 hV hv).append (MarkedWord.plain w)
    simpa using h₂

/-- A crossing passes a word of turnbacks on the strands to its right. -/
theorem crossing_interchange {m i : ℕ} (o b : Bool) (hi : i + 2 ≤ m) :
    ∀ {m' : ℕ} {w : List PlanarPiece}, IsTurnWord w → Fits m' w →
      MarkedMove (m + m') ((.cross i o, b) :: MarkedWord.plain (w.map (PlanarPiece.move m)))
        (MarkedWord.plain (w.map (PlanarPiece.move m)) ++ [(.cross i o, b)])
  | _, [], _, _ => refl _ _
  | m', p :: w, hw, hf => by
    have hp := hf.1
    have h₁ := exchange_left (n := m + m') (p.move (m - (i + 2)))
      (by simpa using hw p List.mem_cons_self) i o b (by simp only [place_move, ins_move]; omega)
    rw [move_move, show i + 2 + (m - (i + 2)) = m by omega] at h₁
    refine (h₁.append (MarkedWord.plain (w.map (PlanarPiece.move m)))).trans
      (cons (p.move m, false) (by simp only [place_move, ins_move]; omega) ?_)
    rw [after_move hp]
    exact crossing_interchange o b hi (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hf.2

/-- **A word of turnbacks passes a word of crossings on its left.** -/
theorem interchange_left {m m' : ℕ} {w : List PlanarPiece} (hw : IsTurnWord w) (hf : Fits m' w) :
    ∀ {V : MarkedWord}, IsCrossingList V → Fits m V.word →
      MarkedMove (m + m') (V ++ MarkedWord.plain (w.map (PlanarPiece.move m)))
        (MarkedWord.plain (w.map (PlanarPiece.move m)) ++ V)
  | [], _, _ => of_eq (List.append_nil _).symm
  | (q, b) :: V, hV, hv => by
    obtain ⟨i, o, rfl : q = .cross i o⟩ := hV _ List.mem_cons_self
    have hi : i + 2 ≤ m := hv.1
    have h₁ : MarkedMove (m + m')
        ((.cross i o, b) :: (V ++ MarkedWord.plain (w.map (PlanarPiece.move m))))
        ((.cross i o, b) :: (MarkedWord.plain (w.map (PlanarPiece.move m)) ++ V)) :=
      cons (.cross i o, b) (by simp only [place, ins]; omega)
        (interchange_left hw hf (fun q hq => hV q (List.mem_cons_of_mem _ hq)) hv.2)
    refine h₁.trans ?_
    simpa using (crossing_interchange o b hi hw hf).append V

end MarkedMove

end FoamCat
