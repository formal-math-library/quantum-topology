/-
Listings of the word of three walls around a line.
-/
import Canon.Lemmas.DefectTQFT.Gray.ThreeWalls

/-!
# Listings of a word of three walls

The cyclic word of the line on which three walls end may be listed from any of its letters. In every
listing each wall is followed by the one before it on the circle around the line.

## Main results

* `DefectTQFT.ThreeWalls.exists_listing`
-/

namespace DefectTQFT.ThreeWalls

/-- The letter of a wall: the sign is opposite to that of its point. -/
def letter (i : Fin 3) : Labels 2 × ℤˣ :=
  ((walls i).1, -(walls i).2)

theorem eq_of_letter_fst_eq {i j : Fin 3} (h : (letter i).1 = (walls j).1) : i = j := by
  have hw : ∀ k : Fin 3, (walls k).1 = k := fun k => by fin_cases k <;> rfl
  exact (hw i).symm.trans (h.trans (hw j))

/-- A listing of the cyclic word starts at some wall and goes against the orientation of the
circle. -/
theorem exists_listing {l : List (Labels 2 × ℤˣ)}
    (hl : Cycle.ofList letters = Cycle.ofList l) :
    ∃ i : Fin 3, l = [letter i, letter (i + 2), letter (i + 1)] := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 (Cycle.coe_eq_coe.1 hl)
  have h3 : n ≤ 3 := hn
  interval_cases n
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

end DefectTQFT.ThreeWalls
