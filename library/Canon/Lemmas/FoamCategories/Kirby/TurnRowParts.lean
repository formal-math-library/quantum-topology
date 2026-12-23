/-
Junctions of parallels in two parts side by side.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockSlide

/-!
# Junctions side by side

A junction of parallels over two rows of points side by side consists of two junctions.

## Main results

* `FoamCat.IsTurnRow.of_append`
-/

namespace FoamCat

variable {r a : ℕ}

/-- A junction in two parts side by side. -/
theorem IsTurnRow.of_append : ∀ {w w' : List (TangleStrand r)} {A A' B B' : List ℕ},
    IsTurnRow a (w ++ w') (A ++ A') (B ++ B') → A.length = w.length → B.length = w.length →
      IsTurnRow a w A B ∧ IsTurnRow a w' A' B'
  | [], _, [], _, [], _, h, _, _ => ⟨trivial, h⟩
  | _ :: _, _, _ :: _, _, _ :: _, _, h, hA, hB => by
    obtain ⟨h₁, h₂⟩ := IsTurnRow.of_append h.2 (by simpa using hA) (by simpa using hB)
    exact ⟨⟨h.1, h₁⟩, h₂⟩
  | [], _, _ :: _, _, _, _, _, hA, _ => by simp at hA
  | [], _, [], _, _ :: _, _, _, _, hB => by simp at hB
  | _ :: _, _, [], _, _, _, _, hA, _ => by simp at hA
  | _ :: _, _, _ :: _, _, [], _, _, _, hB => by simp at hB

end FoamCat
