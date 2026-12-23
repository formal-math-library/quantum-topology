/-
The last letter of a braid word crossing at a position: how it changes from level to level and
around the closure.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks
import Canon.Lemmas.Braid.ClosureDiagram.Edge

/-!
# The last letter crossing at a position

For a braid word `w`, a strand position `p` and a level `l`, `lastLetterBelow w p l` is the last
letter of index less than `l` that crosses at `p`, and `prevLetter w p l` is the last letter
crossing at `p` that is met going up the braid from the level `l` and around the closure.  This
file describes the first by its properties and follows the second along the braid: it does not
change across a letter that does not cross at `p`, it becomes the letter itself just below a
letter that crosses at `p`, it is the same at the top and at the bottom, and just above a letter
`k` that crosses at `p` it is the letter of which `k` is the cyclic successor among the letters
crossing at `p`.

* `KhovanovRozansky.Rasmussen.lastLetterBelow_eq_some_iff`: the characterization.
* `KhovanovRozansky.Rasmussen.prevLetter_succ_of_touches`,
  `KhovanovRozansky.Rasmussen.prevLetter_succ_of_not_touches`,
  `KhovanovRozansky.Rasmussen.prevLetter_zero`: from level to level.
* `KhovanovRozansky.Rasmussen.isCyclicNext_of_prevLetter`: the cyclic successor.
-/

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- The last letter of index less than `l` crossing at `p` is the letter `j` exactly when `j`
has index less than `l`, crosses at `p`, and no later letter of index less than `l` crosses
at `p`. -/
theorem lastLetterBelow_eq_some_iff {p l : ℕ} {j : Fin w.length} :
    lastLetterBelow w p l = some j ↔ j.val < l ∧ Braid.Touches w p j ∧
      ∀ j' : Fin w.length, j < j' → j'.val < l → ¬ Braid.Touches w p j' := by
  induction l with
  | zero => simp [lastLetterBelow]
  | succ l ih =>
    rw [lastLetterBelow]
    split_ifs with h ht
    · rw [Option.some_inj]
      constructor
      · rintro rfl
        refine ⟨Nat.lt_succ_self l, ht, fun j' hj hj' => ?_⟩
        have hlj : l < j'.val := hj
        omega
      · rintro ⟨hj, -, hlast⟩
        by_contra hne
        have hlt : j.val < l := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
          · exact h1
          · exact absurd (Fin.ext h1.symm) hne
        exact hlast ⟨l, h⟩ (Fin.lt_def.2 hlt) (Nat.lt_succ_self l) ht
    · rw [ih]
      constructor
      · rintro ⟨hj, hjt, hlast⟩
        refine ⟨Nat.lt_succ_of_lt hj, hjt, fun j' hjj' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h1 | h1
        · exact hlast j' hjj' h1
        · rwa [show j' = ⟨l, h⟩ from Fin.ext h1]
      · rintro ⟨hj, hjt, hlast⟩
        have hlt : j.val < l := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
          · exact h1
          · rw [show j = ⟨l, h⟩ from Fin.ext h1] at hjt
            exact absurd hjt ht
        exact ⟨hlt, hjt, fun j' hjj' hj' => hlast j' hjj' (Nat.lt_succ_of_lt hj')⟩
    · rw [ih]
      constructor
      · rintro ⟨hj, hjt, hlast⟩
        exact ⟨Nat.lt_succ_of_lt hj, hjt,
          fun j' hjj' _ => hlast j' hjj' (by have := j'.isLt; omega)⟩
      · rintro ⟨-, hjt, hlast⟩
        exact ⟨by have := j.isLt; omega, hjt,
          fun j' hjj' hj' => hlast j' hjj' (Nat.lt_succ_of_lt hj')⟩

/-- Just below a letter that crosses at `p`, the last letter of smaller index crossing at `p`
is this letter. -/
theorem lastLetterBelow_succ_of_touches {p : ℕ} {j : Fin w.length} (h : Braid.Touches w p j) :
    lastLetterBelow w p (j.val + 1) = some j := by
  rw [lastLetterBelow, dif_pos j.isLt, if_pos h]

/-- A letter that does not cross at `p` has the same last letter of smaller index crossing at
`p` above and below. -/
theorem lastLetterBelow_succ_of_not_touches {p : ℕ} {j : Fin w.length}
    (h : ¬ Braid.Touches w p j) :
    lastLetterBelow w p (j.val + 1) = lastLetterBelow w p j.val := by
  rw [lastLetterBelow, dif_pos j.isLt, if_neg h]

/-- Just below a letter that crosses at `p`, the last letter crossing at `p` is this
letter. -/
theorem prevLetter_succ_of_touches {p : ℕ} {j : Fin w.length} (h : Braid.Touches w p j) :
    prevLetter w p (j.val + 1) = some j := by
  rw [prevLetter, lastLetterBelow_succ_of_touches h, Option.some_or]

/-- A letter that does not cross at `p` has the same last letter crossing at `p` above and
below. -/
theorem prevLetter_succ_of_not_touches {p : ℕ} {j : Fin w.length} (h : ¬ Braid.Touches w p j) :
    prevLetter w p (j.val + 1) = prevLetter w p j.val := by
  rw [prevLetter, prevLetter, lastLetterBelow_succ_of_not_touches h]

/-- The top level and the bottom level of the braid have the same last letter crossing at
`p`: they are joined by a closing arc. -/
theorem prevLetter_zero (p : ℕ) : prevLetter w p 0 = prevLetter w p w.length := by
  rw [prevLetter, prevLetter, lastLetterBelow, Option.none_or, Option.or_self]

/-- Above a letter `k` that crosses at `p`, the last letter crossing at `p` is the letter
of which `k` is the cyclic successor among the letters crossing at `p`. -/
theorem isCyclicNext_of_prevLetter {p : ℕ} {j k : Fin w.length} (hk : Braid.Touches w p k)
    (h : prevLetter w p k.val = some j) :
    Braid.Touches w p j ∧ Braid.IsCyclicNext (Braid.Touches w p) j k := by
  rw [prevLetter] at h
  cases hb : lastLetterBelow w p k.val with
  | some j' =>
    rw [hb, Option.some_or, Option.some_inj] at h
    subst h
    obtain ⟨hlt, hjt, hlast⟩ := lastLetterBelow_eq_some_iff.1 hb
    exact ⟨hjt, hk, Or.inl ⟨Fin.lt_def.2 hlt, fun i hji hik => hlast i hji (Fin.lt_def.1 hik)⟩⟩
  | none =>
    rw [hb, Option.none_or] at h
    obtain ⟨-, hjt, hlast⟩ := lastLetterBelow_eq_some_iff.1 h
    have hnone := lastLetterBelow_eq_none_iff.1 hb
    refine ⟨hjt, hk, Or.inr ⟨?_, fun i hji => hlast i hji i.isLt,
      fun i hik => hnone i (Fin.lt_def.1 hik)⟩⟩
    by_contra hkj
    exact hnone j (Fin.lt_def.1 (not_le.1 hkj)) hjt

end Rasmussen

end KhovanovRozansky
