/-
The crossings and the points of old parallels when a component has two parallels more.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedWindow
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StraightDots

/-!
# Old parallels

An annulus that is born between two parallels keeps the crossings and the points of the old ones.
Here are their places in the towers of its movie.

## Main definitions

* `FoamCat.OldSpot`: a crossing or a point of old parallels.
* `FoamCat.OldSpot.place`: its place.

## Main results

* `FoamCat.marks_markedLayer`: the crossings of old parallels are those that are marked.
-/

open Diagram.Layered

namespace FoamCat

variable {r a : ℕ} {u v : List Bool}

/-- The marked piece number `q` of a word, among its marked pieces. -/
theorem MarkedWord.marks_getElem : ∀ {W : MarkedWord} {q : ℕ} {p : PlanarPiece},
    W[q]? = some (p, true) → W.marks[(W.take q).countP Prod.snd]? = some (q, p.place)
  | [], _, _, h => by simp at h
  | (t, m) :: W, 0, p, h => by
    obtain ⟨rfl, rfl⟩ : t = p ∧ m = true := by simpa using h
    rfl
  | (t, m) :: W, q + 1, p, h => by
    have ih := marks_getElem (W := W) (q := q) (p := p) (by simpa using h)
    cases m <;> simp [marks, ih]

theorem MarkedWord.marks_move (c : ℕ) : ∀ W : MarkedWord,
    (W.move c).marks = W.marks.map (Prod.map id (c + ·))
  | [] => rfl
  | (t, m) :: W => by
    cases m <;> simp [marks, marks_move c W, Function.comp_def]

theorem count_strandMarks (a : ℕ) (x : TangleStrand r) {b n : ℕ} (h : n = b ∨ n = b + 2) :
    (strandMarks a x b n).count true = b := by
  have hc := turnbackPlace_le_left a x b (b + 2)
  rcases h with rfl | rfl
  · rw [strandMarks_self, List.count_replicate_self]
  · rw [strandMarks_add_two, List.count_append]
    simp
    omega

/-- The mark of an old parallel. -/
theorem strandMarks_oldPlace (x : TangleStrand r) {b n U : ℕ} (h : n = b ∨ n = b + 2)
    (hU : U < b) : (strandMarks a x b n)[oldPlace a x b n U]? = some true ∧
      ((strandMarks a x b n).take (oldPlace a x b n U)).count true = U := by
  have hc := turnbackPlace_le_left a x b (b + 2)
  rcases h with rfl | rfl
  · rw [strandMarks_self, oldPlace, if_pos (Or.inl rfl), List.getElem?_replicate, if_pos hU,
      List.take_replicate, List.count_replicate_self]
    exact ⟨rfl, by omega⟩
  · rw [strandMarks_add_two, oldPlace]
    set c := turnbackPlace a x b (b + 2)
    by_cases h : U < c
    · rw [if_pos (Or.inr h), List.getElem?_append_left (by simpa using h), List.getElem?_replicate,
        if_pos h, List.take_append_of_le_length (by simpa using h.le), List.take_replicate,
        List.count_replicate_self]
      exact ⟨rfl, by omega⟩
    · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega), List.take_append,
        List.take_of_length_le (by simp; omega), List.count_append, List.count_replicate_self,
        List.length_replicate, show U + 2 - c = U - c + 1 + 1 by omega]
      simp only [List.getElem?_cons_succ, List.take_succ_cons, List.getElem?_replicate,
        List.take_replicate]
      rw [if_pos (by omega)]
      simp
      omega

theorem count_drop_true {l : List Bool} {i : ℕ} (h : l[i]? = some true) :
    (l.drop (i + 1)).count true = l.count true - 1 - (l.take i).count true := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  have := congrArg (List.count true) (List.take_append_drop i l)
  rw [List.count_append, List.drop_eq_getElem_cons hi, e, List.count_cons_self] at this
  omega

/-- The number and the place of the crossing of two old parallels in a cabled layer. -/
def oldCrossing (a : ℕ) (b : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (j : ℕ)
    (pw : List (TangleStrand r)) (x y : TangleStrand r) (U V : ℕ) : ℕ × ℕ :=
  let A := μ (j, pw.length)
  let B := μ (j, pw.length + 1)
  let U' := oldPlace a x (b x.1) A U
  let V' := oldPlace a y (b y.1) B V
  ((A - 1 - U') * B + V', ((List.range pw.length).map fun s => μ (j, s)).sum + (U' + V'))

theorem marks_markedLayer {b : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {j : ℕ}
    {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
    (hA : IsOldCount a (b x.1) (μ (j, pw.length)))
    (hB : IsOldCount a (b y.1) (μ (j, pw.length + 1))) {U V : ℕ} (hU : U < b x.1)
    (hV : V < b y.1) :
    (markedLayer a b μ (pw, .inr (.inr (.inr (x, y, o))), qw) j).marks[
      (b x.1 - 1 - U) * b y.1 + V]? = some (oldCrossing a b μ j pw x y U V) := by
  have hA' := hA.imp_right And.left
  have hB' := hB.imp_right And.left
  obtain ⟨h₁, h₂⟩ := strandMarks_oldPlace (a := a) x hA' hU
  obtain ⟨h₃, h₄⟩ := strandMarks_oldPlace (a := a) y hB' hV
  obtain ⟨h₅, h₆⟩ := markedGrid_getElem o h₁ h₃
  have h := MarkedWord.marks_getElem h₅
  rw [h₆, count_drop_true h₁, h₂, h₄, count_strandMarks a x hA', count_strandMarks a y hB',
    length_strandMarks a x hA', length_strandMarks a y hB'] at h
  have e : markedLayer a b μ (pw, .inr (.inr (.inr (x, y, o))), qw) j =
    (markedGrid o (strandMarks a x (b x.1) (μ (j, pw.length)))
      (strandMarks a y (b y.1) (μ (j, pw.length + 1)))).move
        ((List.range pw.length).map fun s => μ (j, s)).sum := rfl
  rw [e, MarkedWord.marks_move, List.getElem?_map, h]
  rfl

/-- There are no strands above the last level. -/
theorem le_length_of_getElem?_levelWord {ls : List (TangleLayer r)} {j s : ℕ} {x : TangleStrand r}
    (h : (levelWord u ls j)[s]? = some x) : j ≤ ls.length := by
  rcases j with _ | j
  · exact Nat.zero_le _
  · by_contra hj
    rw [levelWord, List.getElem?_eq_none (l := ls) (i := j) (by omega)] at h
    simp at h

/-- What an annulus between two parallels keeps: a crossing of old parallels with its corners, or a
point of an old parallel at a level. -/
inductive OldSpot (T : FramedTangle r u v) (b : Option (Fin r) → ℕ) : Type
  | crossing (j : ℕ) (pw qw : List (TangleStrand r)) (x y : TangleStrand r) (o : Bool)
      (hl : T.layers[j]? = some (pw, .inr (.inr (.inr (x, y, o))), qw)) (U : Fin (b x.1))
      (V : Fin (b y.1)) (c : Corner)
  | point (j s : ℕ) (x : TangleStrand r) (hx : (levelWord u T.layers j)[s]? = some x)
      (U : Fin (b x.1))

/-- Its place in the tower of the cable with the multiplicities `μ`. -/
def OldSpot.place {T : FramedTangle r u v} {b : Option (Fin r) → ℕ} (a : ℕ) (μ : ℕ × ℕ → ℕ) :
    OldSpot T b → ℕ × WordSpot
  | .crossing j pw _ x y _ _ U V c => (2 * j + 1, c.spot (oldCrossing a b μ j pw x y U V))
  | .point j s _ _ U => (2 * j, .inr (0, rowPlace a b (levelWord u T.layers j)
      (belowMultiplicities u T.layers b μ j) s U))

end FoamCat
