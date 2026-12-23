import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.BasicMoves
import Canon.Lemmas.BorderedKnot.StateSum.Row
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# The piece of a maximum is a cap

`BorderedKnot.Piece.cap c u` names a row of a sliced diagram whose only piece besides vertical
strands is a maximum, with its left end at the place `c`, counted from `1`, and directed upwards
when `u` is true.  The strands of such a row are those of the cap `BarNatan.capDiagram` at the
places `c - 1` and `c`, counted from `0`, and no other row with one such piece has these strands.

## Main definitions and results

* `Published3.Links.BorderedKnot.HasStrandsOf`: a row has the strands of a crossingless diagram.
* `Published3.Links.BorderedKnot.pieceOfRow_eq_cap_iff`: the rows of `BorderedKnot.Piece.cap c u`.
-/

namespace Published3.Links.BorderedKnot

open _root_.BorderedKnot Diagram

variable {a b : ℕ}

/-- An end point of a crossingless diagram as an end of a row: its side, `true` for the top, and its
number from the left. -/
def endOfPoint : Fin a ⊕ Fin b → Bool × ℕ
  | .inl i => (false, i)
  | .inr i => (true, i)

/-- The row `s` has as many ends as the crossingless diagram `D`, and its strands join the same
ones. -/
def HasStrandsOf (s : List Elementary) (D : TemperleyLiebB.Diagram a b) : Prop :=
  simpleEnds s false = a ∧ simpleEnds s true = b ∧
    ∀ x, simpleThrough s (endOfPoint x) = endOfPoint (D.1 x)

/-- The strands of a row with a maximum behind `p` vertical strands. -/
lemma simpleThrough_max (p q : ℕ) (side : Bool) (i : ℕ)
    (hi : i < p + (Elementary.max.ends side + q)) :
    simpleThrough (List.replicate p .id ++ .max :: List.replicate q .id) (side, i) =
      if side then (false, if i < p then i else i + 2)
      else if i < p then (true, i) else if i = p then (false, p + 1)
      else if i = p + 1 then (false, p) else (true, i - 2) := by
  by_cases h : i < p
  · rw [simpleThrough_replicate_left p _ side i h]
    cases side <;> simp [h]
  obtain ⟨j, rfl⟩ : ∃ j, i = p + j := ⟨i - p, by omega⟩
  rw [simpleThrough_replicate_right]
  by_cases hj : j < Elementary.max.ends side
  · cases side
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by simp [Elementary.ends] at hj; omega
      all_goals simp [simpleThrough, Elementary.ends, Elementary.through]
    · simp [Elementary.ends] at hj
  · obtain ⟨r, rfl⟩ : ∃ r, j = Elementary.max.ends side + r :=
      ⟨j - Elementary.max.ends side, by omega⟩
    rw [simpleThrough_cons_replicate _ _ _ _ (by omega)]
    cases side
    · simp [Elementary.ends, show 2 + r ≠ 1 by omega]
      omega
    · simp [Elementary.ends]
      omega

/-- A row with a maximum behind `p` vertical strands has the strands of the cap at `p`. -/
lemma hasStrandsOf_capDiagram (p q : ℕ) :
    HasStrandsOf (List.replicate p .id ++ .max :: List.replicate q .id)
      (BarNatan.capDiagram (p + q + 2) p (by omega)) := by
  have hends : ∀ side, simpleEnds (List.replicate p .id ++ .max :: List.replicate q .id) side =
      p + (Elementary.max.ends side + q) := fun side => by
    rw [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate]
  refine ⟨by rw [hends]; simp [Elementary.ends]; omega, by rw [hends]; simp [Elementary.ends], ?_⟩
  show ∀ x : Fin (p + q + 2) ⊕ Fin (p + q), simpleThrough _ (endOfPoint x) =
    endOfPoint (TemperleyLiebB.capAtPartner p (Nat.le_add_right p q) x)
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · rw [endOfPoint, simpleThrough_max _ _ _ _ (by simp [Elementary.ends]; omega)]
    simp only [TemperleyLiebB.capAtPartner]
    split_ifs <;> simp_all [endOfPoint]
  · rw [endOfPoint, simpleThrough_max _ _ _ _ (by simp [Elementary.ends]; omega)]
    simp only [TemperleyLiebB.capAtPartner, TemperleyLiebB.skipTwo]
    split_ifs <;> simp_all [endOfPoint]

/-- A row with one piece besides vertical strands is the piece `Piece.cap (c + 1) u` exactly when
its strands are those of the cap at the places `c` and `c + 1`, counted from `0`, and the left end
of the maximum has the direction `u`. -/
theorem pieceOfRow_eq_cap_iff {s : List Elementary}
    (hs : s.countP (fun e => e ≠ Elementary.id) = 1) (below : List Bool) (c : ℕ) (u : Bool) :
    pieceOfRow s below = Piece.cap (c + 1) u ↔
      (∃ (n : ℕ) (h : c + 1 < n), HasStrandsOf s (BarNatan.capDiagram n c h)) ∧
        below.getD c false = u := by
  obtain ⟨q, he, hrow⟩ := StateSum.exists_eq_replicate hs
  generalize StateSum.turnAt s = p at hrow
  generalize StateSum.turnPiece s = e at hrow he
  subst hrow
  have hk : pieceKind (List.replicate p .id ++ e :: List.replicate q .id) = e := by
    simp [pieceKind, List.find?_append, he]
  have hi : pieceIndex (List.replicate p .id ++ e :: List.replicate q .id) = p + 1 := by
    have h : (List.replicate p Elementary.id).findIdx (fun e => decide (e ≠ Elementary.id)) = p :=
      (List.findIdx_eq_length.2 (by simp)).trans (by simp)
    simp only [pieceIndex, List.findIdx_append, h, List.length_replicate, lt_irrefl, if_false]
    simp [List.findIdx_cons, he]
  have hends : ∀ side, simpleEnds (List.replicate p .id ++ e :: List.replicate q .id) side =
      p + (e.ends side + q) := fun side => by
    rw [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate]
  rw [pieceOfRow, hk, hi, Nat.add_sub_cancel]
  constructor
  · intro h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, rfl, h⟩ := h
    exact ⟨⟨p + q + 2, by omega, hasStrandsOf_capDiagram p q⟩, by simpa using h⟩
  · rintro ⟨⟨n, hn, h0, h1, h⟩, rfl⟩
    rw [hends] at h0 h1
    obtain rfl : e = .max := by
      cases e <;> simp [Elementary.ends] at h0 h1 he ⊢ <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hc := h (.inl ⟨c, by omega⟩)
    rw [endOfPoint, simpleThrough_max _ _ _ _ (by omega)] at hc
    have hcap : (BarNatan.capDiagram (m + 2) c hn).1 (.inl ⟨c, by omega⟩) = .inl ⟨c + 1, hn⟩ :=
      TemperleyLiebB.capAtPartner_inl_left (by omega)
    rw [hcap] at hc
    obtain rfl : c = p := by
      simp only [endOfPoint, Bool.false_eq_true, if_false] at hc
      split_ifs at hc with h₁ h₂ h₃
      · simp at hc
      · exact h₂
      · simp only [Prod.mk.injEq, true_and] at hc
        omega
      · simp at hc
    simp

end Published3.Links.BorderedKnot
