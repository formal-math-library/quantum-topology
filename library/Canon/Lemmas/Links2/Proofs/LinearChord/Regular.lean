import Canon.Published2.Fishburn
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# Regular linearised chord diagrams

The proofs forbid two nested chords with neighbouring left ends or with neighbouring right ends, end
by end. Officially the condition is on the nested pairs of chords.

## Main results

* `Published2.Links.LinearChord.isRegular_iff`: the two conditions agree.
* `Published2.Links.LinearChord.regularCount_eq`: so do the numbers of regular diagrams.
-/

namespace Published2.Links.LinearChord

/-- **Regular linearised chord diagrams** are the official ones. -/
theorem isRegular_iff (D : LinearChordDiagram) : D.IsRegular ↔ Fishburn.IsRegular D := by
  have lt {i : ℕ} (h : D.pair i ≠ i) : i < 2 * D.degree :=
    lt_of_not_ge fun h' => h ((D.pair_eq_self i).2 h')
  constructor
  · intro h i j hij hj hji
    have hi := lt (i := j) hj.ne'
    have hpi := lt (i := D.pair i) (by rw [D.pair_pair]; omega)
    refine ⟨(Nat.succ_le_of_lt hij).lt_of_ne ?_, (Nat.succ_le_of_lt hji).lt_of_ne ?_⟩
    · rintro rfl
      exact (h i (by omega)).1 ⟨hj, hji⟩
    · intro e
      refine (h (D.pair j) (by omega)).2 ?_
      rw [D.pair_pair, show D.pair j + 1 = D.pair i from e, D.pair_pair]
      exact ⟨hij, hj⟩
  · refine fun h i _ => ⟨fun h' => ?_, fun h' => ?_⟩
    · exact (h i (i + 1) i.lt_succ_self h'.1 h'.2).1.ne rfl
    · have := (h (D.pair (i + 1)) (D.pair i) h'.1 (by rw [D.pair_pair]; exact h'.2)
        (by rw [D.pair_pair, D.pair_pair]; exact i.lt_succ_self)).2
      rw [D.pair_pair, D.pair_pair] at this
      exact this.ne rfl

/-- The **number of regular linearised chord diagrams** is the official one. -/
theorem regularCount_eq (d : ℕ) :
    LinearChordDiagram.regularCount d = Fishburn.regularNumber d := by
  simp only [LinearChordDiagram.regularCount, Fishburn.regularNumber, isRegular_iff]

end Published2.Links.LinearChord
