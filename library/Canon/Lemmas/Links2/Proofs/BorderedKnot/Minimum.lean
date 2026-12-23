/-
The minima of marked words of pieces and the official cups.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.BasicMoves
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# Minima and cups

In the words of pieces of a sliced knot diagram `BorderedKnot.Piece.cup c` is a minimum whose two
ends are the points `c` and `c + 1` of the line above it, counted from `1`. The official
`BarNatan.cupDiagram n i` is the tangle with `n` top points of which the points `i` and `i + 1`,
counted from `0`, are joined by an arc. The row of the minimum, filled up with vertical strands to
`n` points above it, joins its ends as the official cup does.

## Main results

* `Published2.Links.BorderedMinimum.simpleThrough_row_cup`
-/

open Diagram BarNatan TemperleyLiebB

namespace Published2.Links.BorderedMinimum

/-- The boundary points of a Temperley–Lieb diagram as the ends of a row of pieces: the bottom and
the top, each counted from the left. -/
def rowEnd {m n : ℕ} : Fin m ⊕ Fin n → Bool × ℕ :=
  Sum.elim (fun i => (false, i)) fun j => (true, j)

/-- **A minimum is a cup.** For all `i` and `n` with `i + 1 < n`, the strands of the row with the
minimum at `i + 1` and with `n` points above it, all other strands being vertical, join the ends of
the row as the official cup at `i` among `n` top points does. -/
theorem simpleThrough_row_cup {n i : ℕ} (h : i + 1 < n) (x : Fin (n - 2) ⊕ Fin n) :
    simpleThrough ((BorderedKnot.Piece.cup (i + 1)).row ++ List.replicate (n - 2 - i) .id)
      (rowEnd x) = rowEnd ((cupDiagram n i h).1 x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hi : i ≤ m := by omega
  have hrow : (BorderedKnot.Piece.cup (i + 1)).row ++ List.replicate (m + 2 - 2 - i) .id =
      List.replicate i .id ++ (.min :: List.replicate (m - i) .id) := by
    simp [BorderedKnot.Piece.row]
  have hcup : (cupDiagram (m + 2) i h).1 = flipPartner (capAtPartner i hi) := rfl
  rw [hrow, hcup]
  rcases x with k | k
  · have hk : flipPartner (capAtPartner i hi) (Sum.inl k) = Sum.inr (skipTwo i k) := rfl
    rw [hk]
    show simpleThrough _ (false, (k : ℕ)) = (true, (skipTwo i k : ℕ))
    rw [skipTwo_val]
    have hkm : (k : ℕ) < m := k.isLt
    by_cases hki : (k : ℕ) < i
    · rw [simpleThrough_replicate_left i _ _ _ hki, if_pos hki]
      rfl
    · obtain ⟨a, ha⟩ : ∃ a, (k : ℕ) = i + a := ⟨k - i, by omega⟩
      have h1 : simpleThrough (.min :: List.replicate (m - i) .id) (false, a) = (true, 2 + a) := by
        have h2 := simpleThrough_cons_replicate .min (m - i) false a (by omega)
        simpa [Elementary.ends] using h2
      rw [if_neg hki, ha, simpleThrough_replicate_right, h1, Nat.add_comm 2 a, Nat.add_assoc]
  · have hkm : (k : ℕ) < m + 2 := k.isLt
    have hmin : ∀ a < 2, simpleThrough (.min :: List.replicate (m - i) .id) (true, a) =
        (true, 1 - a) := fun a ha => by
      rw [simpleThrough, if_pos (by simpa [Elementary.ends] using ha)]
      rfl
    show simpleThrough _ (true, (k : ℕ)) = _
    rcases eq_or_eq_or_exists_skipTwo hi k with rfl | rfl | ⟨a, rfl⟩
    · have h1 : flipPartner (capAtPartner i hi) (Sum.inr ⟨i, by omega⟩) =
          Sum.inr ⟨i + 1, by omega⟩ := by
        simp [flipPartner, capAtPartner_inl_left hi]
      rw [h1]
      exact (simpleThrough_replicate_right i _ true 0).trans (by rw [hmin 0 (by omega)]; rfl)
    · have h1 : flipPartner (capAtPartner i hi) (Sum.inr ⟨i + 1, by omega⟩) =
          Sum.inr ⟨i, by omega⟩ := by
        simp [flipPartner, capAtPartner_inl_right hi]
      rw [h1]
      exact (simpleThrough_replicate_right i _ true 1).trans (by rw [hmin 1 (by omega)]; rfl)
    · have h1 : flipPartner (capAtPartner i hi) (Sum.inr (skipTwo i a)) = Sum.inl a := by
        simp [flipPartner, capAtPartner_inl_skipTwo hi]
      rw [h1]
      show _ = (false, (a : ℕ))
      have ham : (a : ℕ) < m := a.isLt
      rw [skipTwo_val]
      by_cases hai : (a : ℕ) < i
      · rw [if_pos hai, simpleThrough_replicate_left i _ _ _ hai]
        rfl
      · obtain ⟨b, hb⟩ : ∃ b, (a : ℕ) = i + b := ⟨a - i, by omega⟩
        have h2 : simpleThrough (.min :: List.replicate (m - i) .id) (true, 2 + b) =
            (false, b) := by
          have h3 := simpleThrough_cons_replicate .min (m - i) true b (by omega)
          simpa [Elementary.ends] using h3
        rw [if_neg hai, hb, show i + b + 2 = i + (2 + b) by omega, simpleThrough_replicate_right,
          h2]

end Published2.Links.BorderedMinimum
