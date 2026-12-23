import Canon.Lemmas.Fishburn.RegularCount
import Canon.Lemmas.Links2.Proofs.LinearChord.Regular

/-!
# Regular matchings

The count of regular linearised chord diagrams in the proofs works with fixed-point-free involutions
of finitely many points.  These are the same as linearised chord diagrams, and regular means the
same for both.

## Main result

* `Published2.Links.LinearChord.isRegularMatching_iff`
-/

namespace Published2.Links.LinearChord

/-- A map of the points `0, …, 2 n - 1` is a regular matching in the sense of the proofs exactly
when it is the matching of an officially regular linearised chord diagram with `n` chords. -/
theorem isRegularMatching_iff {n : ℕ} {f : Fin (2 * n) → Fin (2 * n)} :
    Fishburn.IsRegularMatching f ↔ ∃ D : LinearChordDiagram,
      D.degree = n ∧ (∀ i : Fin (2 * n), D.pair i = f i) ∧ Published2.Fishburn.IsRegular D := by
  constructor
  · intro h
    let p (i : ℕ) : ℕ := if hi : i < 2 * n then f ⟨i, hi⟩ else i
    have hp (i : Fin (2 * n)) : p i = f i := dif_pos i.2
    have hp' {i : ℕ} (hi : 2 * n ≤ i) : p i = i := dif_neg hi.not_gt
    refine ⟨⟨n, p, fun i => ?_, fun i => ?_⟩, rfl, hp, (isRegular_iff _).1 fun i hi => ?_⟩
    · rcases lt_or_ge i (2 * n) with hi | hi
      · lift i to Fin (2 * n) using hi
        rw [hp, hp, h.1]
      · rw [hp' hi, hp' hi]
    · rcases lt_or_ge i (2 * n) with hi | hi
      · lift i to Fin (2 * n) using hi
        exact iff_of_false (fun h' => h.2.1 i (Fin.ext ((hp i).symm.trans h'))) i.2.not_ge
      · exact iff_of_true (hp' hi) hi
    · change i < 2 * n - 1 at hi
      have hr := h.2.2 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
      simp only [Fin.lt_def, ← hp] at hr
      change ¬(i + 1 < p (i + 1) ∧ p (i + 1) < p i) ∧ ¬(p (i + 1) < p i ∧ p i < i)
      omega
  · rintro ⟨D, hn, hf, hD⟩
    convert D.isRegularMatching_pair hn ((isRegular_iff D).2 hD)
    exact (hf _).symm

end Published2.Links.LinearChord
