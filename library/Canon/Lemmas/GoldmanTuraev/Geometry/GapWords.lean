/-
The pieces of a curve from gap to gap read as subwords of its cyclic word.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCrossings

/-!
# Subwords between gaps

A period of a curve from a gap is the word rotated there, and the piece from one gap forward to
another is the word between them.

## Main results

* `GoldmanTuraev.RayCurve.Crossings.hol_period`: once around from a gap.
* `GoldmanTuraev.RayCurve.Crossings.hol_between`: from a gap forward to another.
* `GoldmanTuraev.RayCurve.hol_eq_one_of_slit`: a curve off the rays.
-/

open Set
open scoped Real

noncomputable section

namespace GoldmanTuraev.RayCurve

variable {n : ℕ} {R : Rays n} (X : RayCurve R)

/-- A curve off the rays has trivial pieces. -/
theorem hol_eq_one_of_slit (hX : ∀ t, X.pos t ∈ R.slit) (a b : ℝ) : R.hol X.path a b = 1 :=
  R.hol_eq_one X.path fun t _ => hX t

namespace Crossings

variable {X} {k : ℕ} (c : X.Crossings k)

theorem length_word : c.word.length = k := List.length_ofFn

/-- The letters that follow a gap are the start of the rotated word. -/
theorem range_map_letter (P : Fin k) {m : ℕ} (hm : m ≤ k) :
    ((List.range m).map fun j : ℕ => c.letter ((P : ℕ) + (j : ℤ))) =
      (c.word.rotate P).take m := by
  refine List.ext_getElem (by simp [c.length_word, hm]) fun j h1 h2 => ?_
  rw [List.getElem_take, List.getElem_rotate, c.word_getElem, List.getElem_map, List.getElem_range]
  simp only [c.length_word]
  rw [Int.natCast_mod, c.letter_emod, Nat.cast_add, add_comm]

/-- Once around from a gap is the word rotated there. -/
theorem hol_period (P : Fin k) {s : ℝ} (hs : s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ))) :
    R.hol X.path s (s + 2 * π) = R.toPi (FreeGroup.mk (c.word.rotate P)) := by
  rw [c.hol_eq (m := k) hs ⟨?_, ?_⟩ (by linarith [Real.pi_pos]), c.range_map_letter P le_rfl,
    List.take_of_length_le (by simp [c.length_word])]
  · have h := c.time_add ((P : ℕ) - 1)
    rw [show ((P : ℕ) : ℤ) - 1 + k = (P : ℕ) + k - 1 by ring] at h
    linarith [hs.1]
  · rw [c.time_add]
    linarith [hs.2]

/-- From a gap forward to another the letters between them are read. -/
theorem hol_between {P Q : Fin c.word.length} (h : P ≠ Q) {s t : ℝ}
    (hs : s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)))
    (ht : t ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ))) :
    R.hol X.path s (if s < t then t else t + 2 * π) =
      R.toPi (FreeGroup.mk (Gap.between c.word P Q)) := by
  have hP : (P : ℕ) < k := P.2.trans_eq c.length_word
  have hQ : (Q : ℕ) < k := Q.2.trans_eq c.length_word
  have hne : (P : ℕ) ≠ Q := fun e => h (Fin.ext e)
  rcases hne.lt_or_gt with hlt | hlt
  · have hst : s < t :=
      hs.2.trans_le ((c.strictMono.monotone (by omega)).trans ht.1.le)
    rw [if_pos hst, c.hol_eq (m := (Q : ℕ) - P) hs ?_ hst.le, Gap.between,
      c.range_map_letter ⟨P, hP⟩ (by omega)]
    · simp only [c.length_word]
      rw [show (Q : ℕ) + (k - P) = Q - P + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (Q : ℕ) - P < k)]
    rwa [show ((P : ℕ) : ℤ) + ((Q : ℕ) - (P : ℕ) : ℕ) = (Q : ℕ) by omega]
  · have hts : t < s :=
      ht.2.trans_le ((c.strictMono.monotone (by omega)).trans hs.1.le)
    have hle : s ≤ t + 2 * π := by
      have h1 := c.time_add ((Q : ℕ) - 1)
      have h2 := c.strictMono.monotone (show ((P : ℕ) : ℤ) ≤ ((Q : ℕ) : ℤ) - 1 + k by omega)
      linarith [hs.2, ht.1]
    rw [if_neg hts.not_gt, c.hol_eq (m := (Q : ℕ) + (k - P)) hs ?_ hle, Gap.between,
      c.range_map_letter ⟨P, hP⟩ (by omega)]
    · simp only [c.length_word]
      rw [Nat.mod_eq_of_lt (by omega : (Q : ℕ) + (k - P) < k)]
    rw [show ((P : ℕ) : ℤ) + ((Q : ℕ) + (k - (P : ℕ)) : ℕ) = (Q : ℕ) + (k : ℤ) by omega,
      show ((Q : ℕ) : ℤ) + k - 1 = (Q : ℕ) - 1 + k by ring, c.time_add, c.time_add]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end Crossings

end GoldmanTuraev.RayCurve

end
