/-
The strands of two words placed side by side.
-/
import Canon.Lemmas.Braid.ShiftedStrand

/-!
# The strands of two braids side by side

The word `sideBySide u v` on `a + b` strands carries out `u` on the slots `0, …, a - 1` and
then `v` on the slots `a, …, a + b - 1`.  Its strands are those of `u` in the first slots, and
those of `v`, later by the length of `u`, in the last ones.

## Main results

* `Braid.sideBySide`, `Braid.strand_sideBySide_castAdd`, `Braid.strand_sideBySide_natAdd`,
  `Braid.strandPerm_sideBySide_castAdd`, `Braid.strandPerm_sideBySide_natAdd`.
-/

noncomputable section

namespace Braid

variable {a b : ℕ}

/-- The word which carries out `u` on the first `a` slots and then `v` on the last `b`. -/
def sideBySide (u : List (Fin (a - 1) × Bool)) (v : List (Fin (b - 1) × Bool)) :
    List (Fin (a + b - 1) × Bool) :=
  u.map (shiftLetter 0 (by omega)) ++ v.map (shiftLetter a le_rfl)

variable (u : List (Fin (a - 1) × Bool)) (v : List (Fin (b - 1) × Bool))

/-- The length of two words side by side. -/
theorem length_sideBySide : (sideBySide u v).length = u.length + v.length := by
  simp [sideBySide]

/-- In the first slots the strands are those of `u`. -/
theorem strand_sideBySide_castAdd (k : Fin a) (t : ℝ) :
    strand (sideBySide u v) (Fin.castAdd b k) t = strand u k t := by
  have h0 : (Fin.castAdd b k).val = 0 + k.val := by simp
  have hp : (strandPerm (u.map (shiftLetter 0 (show 0 + a ≤ a + b by omega)))
      (Fin.castAdd b k)).val = (strandPerm u k).val := by
    simpa using strandPerm_map_shiftLetter_val _ _ u h0
  rcases le_total t (u.length : ℝ) with ht | ht
  · rw [sideBySide, strand_append_of_le _ _ _ (by simpa using ht),
      strand_map_shiftLetter _ _ u h0, Nat.cast_zero, zero_add]
  · rw [sideBySide, strand_append_of_ge _ _ _ (by simpa using ht),
      strand_map_shiftLetter_of_notMem _ _ v (Or.inl (by rw [hp]; exact (strandPerm u k).isLt)),
      strand_of_length_le _ _ ht, hp]

/-- In the last slots the strands are those of `v`, later by the length of `u`. -/
theorem strand_sideBySide_natAdd (k : Fin b) (t : ℝ) :
    strand (sideBySide u v) (Fin.natAdd a k) t = (a : ℂ) + strand v k (t - u.length) := by
  have hK : 0 + a ≤ (Fin.natAdd a k).val := by simp
  rcases le_total t (u.length : ℝ) with ht | ht
  · rw [sideBySide, strand_append_of_le _ _ _ (by simpa using ht),
      strand_map_shiftLetter_of_notMem _ _ u (Or.inr hK), strand_of_nonpos _ _ (by linarith)]
    simp
  · rw [sideBySide, strand_append_of_ge _ _ _ (by simpa using ht),
      strandPerm_map_shiftLetter_of_notMem _ _ u (Or.inr hK),
      strand_map_shiftLetter _ _ v (j := k) (by simp), List.length_map]

/-- The permutation in the first slots. -/
theorem strandPerm_sideBySide_castAdd (k : Fin a) :
    strandPerm (sideBySide u v) (Fin.castAdd b k) = Fin.castAdd b (strandPerm u k) := by
  have e := strand_sideBySide_castAdd u v k (sideBySide u v).length
  rw [strand_length, strand_of_length_le u k (by rw [length_sideBySide]; simp)] at e
  exact Fin.ext (by simpa using Nat.cast_injective e)

/-- The permutation in the last slots. -/
theorem strandPerm_sideBySide_natAdd (k : Fin b) :
    strandPerm (sideBySide u v) (Fin.natAdd a k) = Fin.natAdd a (strandPerm v k) := by
  have e := strand_sideBySide_natAdd u v k (sideBySide u v).length
  rw [strand_length, strand_of_length_le v k (by rw [length_sideBySide]; push_cast; linarith),
    ← Nat.cast_add] at e
  exact Fin.ext (by simpa using Nat.cast_injective e)

end Braid
