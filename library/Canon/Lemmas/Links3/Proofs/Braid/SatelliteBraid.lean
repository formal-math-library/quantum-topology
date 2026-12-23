import Canon.Lemmas.Links3.Proofs.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Words
import Canon.Published2.Braid.Satellite

/-!
# The braid of a satellite

`Canon.CableFormula.satelliteLetters` puts a pattern on the first of several bands of equal size and
replaces every letter of the companion by a grid of crossings of two bands.  It spells the braid of
the official satellite word with the pattern at the first place.

## Main results

* `Published3.Links.SatelliteBraid.satelliteLetters_agreement`
-/

open Finset Function

namespace Published3.Links.SatelliteBraid

open Braid Canon.BraidWord Canon.CableFormula Garside Published2.Braid

variable {m n : ℕ}

/-- The cable with equal numbers of parallels is the cable with blocks of one size. -/
theorem cableLetters_eq_blockLetters (r : ℕ) (w : List (Fin (n - 1) × Bool)) :
    cableLetters r (w.map fun y => (y.1.val, y.2)) = blockLetters w fun _ => r := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, cableLetters, List.flatMap_cons, blockLetters_cons]
    refine congrArg₂ (· ++ ·) ?_ ih
    have h : r * x.1 = blockStart (fun _ : Fin n => r) (Canon.BraidGroup.left x.1) := by
      simp [blockStart, Canon.BraidGroup.left, Nat.mul_comm]
    rw [blockGrid, h]

/-- A pattern at the first place keeps its letters. -/
theorem map_sideBySide [NeZero n] (p : List (Fin (m - 1) × Bool)) :
    (sideBySide (fun _ : Fin n => m) (update (fun _ => []) 0 p)).map (fun y => (y.1.val, y.2)) =
      p.map fun y => (y.1.val, y.2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [sideBySide, List.finRange_succ, List.flatMap_cons, List.flatMap_eq_nil_iff.2, List.append_nil]
  · simp [comp_def]
  · intro i hi
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hi
    simp

/-- **Satellites of closed braids.** For a pattern `p` on `m` strands and a companion `w` on `n`
strands, the numbered letters of the satellite spell the braid of the official satellite word. -/
theorem satelliteLetters_agreement [NeZero n] (p : List (Fin (m - 1) × Bool))
    (w : List (Fin (n - 1) × Bool)) :
    evalWord (BraidGroup.σNat _) (satelliteLetters m (p.map fun y => (y.1.val, y.2))
        (w.map fun y => (y.1.val, y.2))) =
      BraidGroup.mk _ (FreeGroup.mk
        (satelliteWord (fun _ : Fin n => m) (update (fun _ => []) 0 p) w)) := by
  rw [BlockCable.mk_eq_evalWord, satelliteWord, satelliteLetters, List.map_append, evalWord_append,
    evalWord_append, map_sideBySide, cableLetters_eq_blockLetters,
    BlockCable.evalWord_blockLetters w rfl]

end Published3.Links.SatelliteBraid
