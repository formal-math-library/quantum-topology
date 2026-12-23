import Canon.Lemmas.Graph.Transfer.NetworkWordProgram

/-!
# The dual of a word of raw letters

A word of letters on a row of sites, with edges between neighbouring sites and new vertices over
sites, has a dual word on the row of the gaps between the sites: an edge between the sites `p`
and `p + 1` becomes a new vertex over the gap `p`, and a new vertex over the site `p` an edge
between the gaps `p - 1` and `p`. This file writes the dual on raw letters.

* `Graph.Transfer.dualLetter`: the dual of a raw letter.
* `Graph.Transfer.dualLetter_lt`: the dual letters of a word on a row have their gaps in the row
  of the gaps.
* `Graph.Transfer.one_le_of_mem_netWord`: the word of a list of code operators has no new vertex
  over the site `0` when no cell word has one.
-/

namespace Graph.Transfer

open JonesDichotomy

/-- The dual of a raw letter: an edge between the sites `p` and `p + 1` becomes a new vertex
over the gap `p`, and a new vertex over the site `p` an edge between the gaps `p - 1` and `p`;
the class is kept. -/
def dualLetter (l : RawLetter) : RawLetter :=
  (!l.1, bif l.1 then l.2.1 - 1 else l.2.1, l.2.2)

/-- The dual of a letter of a word on a row of sites `0, …, m`, no new vertex being over the
site `0`, is a letter on the row of the gaps `0, …, m - 1`. -/
theorem dualLetter_lt {m : ℕ} {l : RawLetter} (hl : l.2.1 < m) (h : l.1 = true → 1 ≤ l.2.1) :
    (dualLetter l).2.1 < m ∧ ((dualLetter l).1 = false → (dualLetter l).2.1 + 1 < m) := by
  obtain ⟨b, p, c⟩ := l
  cases b
  · exact ⟨hl, fun h' => by simp [dualLetter] at h'⟩
  · have hp : 1 ≤ p := h rfl
    have hl' : p < m := hl
    exact ⟨by simp only [dualLetter, cond_true]; omega,
      fun _ => by simp only [dualLetter, cond_true]; omega⟩

/-- The word of a list of code operators has no new vertex over the site `0` when no cell word
has one. -/
theorem one_le_of_mem_netWord {T : Fin 9 → List RawLetter}
    (hT : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1) {B : ℕ} {ops : List CodeOp} :
    ∀ l ∈ netWord T B ops, l.1 = true → 1 ≤ l.2.1 := by
  intro l hl h
  obtain ⟨op, -, hl⟩ := List.mem_flatMap.1 hl
  rcases exists_mem_of_mem_opWord hl with ⟨-, hl⟩ | ⟨-, ⟨j, -, -, hl⟩ | hl⟩ <;>
  · obtain ⟨l', hl', rfl⟩ := mem_place.1 hl
    exact (hT _ l' hl' h).trans (Nat.le_add_right _ _)

end Graph.Transfer

