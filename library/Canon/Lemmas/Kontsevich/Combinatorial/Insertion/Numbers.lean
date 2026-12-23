/-
Every component of a diagram has a place for a ring.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Cuts

/-!
# A place for a ring on every component

A closed component of a diagram cannot be directed upwards at all its points, so it passes a cut
downwards somewhere, and a ring can be put round it there.

* `Kontsevich.ParenthesizedDiagram.exists_isRingSite`.
-/

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- A component is directed downwards at one of its points. -/
theorem exists_isUp_eq_false (i : Fin k) :
    ∃ s : D.Strand, D.componentOf s = i ∧ D.isUp s.1 = false := by
  classical
  by_contra hno
  simp only [not_exists, not_and, Bool.not_eq_false] at hno
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (D.walk_ne_nil i)
  have hex : ∃ n, ∃ s : D.Strand, D.componentOf s = i ∧ s.1.1 = n :=
    ⟨x.1, ⟨x, D.mem_cutPoints_of_mem_walk hx⟩,
      (D.componentOf_eq_iff _ _).2 hx, rfl⟩
  obtain ⟨s, hs, hn⟩ := Nat.find_spec hex
  obtain ⟨s', hc, h⟩ := D.exists_follows s
  have hu := hno s hs
  have hu' := hno s' (hc.trans hs)
  rcases h with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · rw [if_pos hu] at h
    have := Nat.find_min' hex ⟨s', hc.trans hs, rfl⟩
    omega
  · simp [hu'] at h
  · simp [hu] at h

/-- **A ring can be put round every component.** -/
theorem exists_isRingSite (i : Fin k) :
    ∃ (j : ℕ) (t : FreeMagma Unit) (p : ℕ), D.IsRingSite j t p ∧ (j, p) ∈ D.walk i := by
  obtain ⟨⟨⟨j, p⟩, hmem⟩, hc, hu⟩ := D.exists_isUp_eq_false i
  obtain ⟨hj, hp⟩ := D.mem_cutPoints_iff.1 hmem
  rw [Level.Shape.cutWidth_eq hj] at hp
  have hne : D.levels[j].above ≠ 1 := fun h => by
    rw [h, NonAssocWord.length_one] at hp
    omega
  obtain ⟨t, ht⟩ : ∃ t : FreeMagma Unit, (t : NonAssocWord Unit) = D.levels[j].above :=
    WithOne.ne_one_iff_exists.1 hne
  rw [← ht] at hp
  exact ⟨j, t, p, ⟨hj, ht.symm, hp, hu⟩, (D.componentOf_eq_iff _ _).1 hc⟩

end Kontsevich.ParenthesizedDiagram
