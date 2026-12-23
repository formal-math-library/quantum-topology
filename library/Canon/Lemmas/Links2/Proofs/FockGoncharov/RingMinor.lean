/-
The minors of three matrices over a ring and the minors of tuples of matrices.
-/
import Canon.Lemmas.FockGoncharov.Transition.CyclicFrames
import Canon.Published2.Ptolemy.Coordinates

/-!
# Minors of three matrices over a commutative ring

The determinant of the first `a` columns of a matrix, then the first `b` columns of a second one
and the first `c` columns of a third one, is written in two ways: `FockGoncharov.ringMinor` takes
three matrices and any three numbers, `Published2.Ptolemy.minor` takes any number of matrices and
numbers whose sum is their size. For three matrices the two agree whenever the second one is
defined, the first one vanishes when there are too few columns, and when there are too many it only
sees the first ones.
-/

open Matrix

namespace Published2.Links.FockGoncharov

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The minor `FockGoncharov.ringMinor` of three matrices is the minor `Published2.Ptolemy.minor`
of these matrices, for all numbers of columns `a`, `b` and `c` whose sum is the size. -/
theorem ringMinor_eq_minor (W : Fin 3 → Matrix (Fin m) (Fin m) R) (a b c : ℕ)
    (h : a + b + c = m) :
    FockGoncharov.ringMinor W a b c =
      Ptolemy.minor W ![a, b, c] (by simpa [Fin.sum_univ_three] using h) := by
  have hs : ∑ i, ![a, b, c] i = m := by simpa [Fin.sum_univ_three] using h
  rw [FockGoncharov.ringMinor, Ptolemy.minor, ← det_transpose]
  congr 1
  ext r j
  obtain ⟨⟨i, s⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hs)).surjective j
  have hv : (((finSigmaFinEquiv.trans (finCongr hs)) ⟨i, s⟩ : Fin m) : ℕ) =
      (∑ t : Fin i, ![a, b, c] (Fin.castLE i.2.le t)) + s := finSigmaFinEquiv_apply ⟨i, s⟩
  have hle : ∀ i, ![a, b, c] i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (![a, b, c] i)) (Finset.mem_univ i)).trans hs.le
  let f : ((i : Fin 3) × Fin (![a, b, c] i)) → R := fun p => W p.1 r (Fin.castLE (hle p.1) p.2)
  refine Eq.trans ?_
    (congrArg f ((finSigmaFinEquiv.trans (finCongr hs)).symm_apply_apply ⟨i, s⟩)).symm
  simp only [transpose_apply, of_apply, hv, f]
  have hsi := s.2
  have hm := hle i
  fin_cases i
  · have h1 : (s : ℕ) < a := hsi
    have h2 : (s : ℕ) < m := h1.trans_le hm
    simp [FockGoncharov.ringCol, h1, h2]
    rfl
  · have h1 : (s : ℕ) < b := hsi
    have h2 : (s : ℕ) < m := h1.trans_le hm
    simp [FockGoncharov.ringCol, h1, h2]
    rfl
  · have h1 : (s : ℕ) < c := hsi
    have h2 : (s : ℕ) < m := h1.trans_le hm
    simp [FockGoncharov.ringCol, h1, h2, Fin.sum_univ_two, show ¬ a + b + (s : ℕ) < a by omega,
      show a + b + (s : ℕ) - a - b = s by omega]
    rfl

/-- With fewer columns than the size the minor `FockGoncharov.ringMinor` is zero. -/
theorem ringMinor_eq_zero (W : Fin 3 → Matrix (Fin m) (Fin m) R) (a b c : ℕ)
    (h : a + b + c < m) : FockGoncharov.ringMinor W a b c = 0 := by
  refine det_eq_zero_of_row_eq_zero ⟨a + b + c, h⟩ fun j => ?_
  simp [show ¬ a + b + c < a by omega, show ¬ a + b + c < a + b by omega]

/-- With more columns than the size the minor `FockGoncharov.ringMinor` is that of the first
columns. -/
theorem ringMinor_eq_of_le (W : Fin 3 → Matrix (Fin m) (Fin m) R) (a b c : ℕ)
    (h : m ≤ a + b + c) : FockGoncharov.ringMinor W a b c =
      FockGoncharov.ringMinor W (min a m) (min b (m - a)) (m - a - b) := by
  refine congrArg det (ext fun i j => ?_)
  have hi := i.2
  simp only [of_apply]
  by_cases h1 : (i : ℕ) < a
  · rw [if_pos h1, if_pos (lt_min h1 hi)]
  · have ha : min a m = a := min_eq_left (by omega)
    rw [if_neg h1, ha, if_neg h1]
    by_cases h2 : (i : ℕ) < a + b
    · rw [if_pos h2, if_pos (show (i : ℕ) < a + min b (m - a) by omega)]
    · have hb : min b (m - a) = b := min_eq_left (by omega)
      rw [hb, if_neg h2, if_neg h2, if_pos (show (i : ℕ) < a + b + c by omega),
        if_pos (show (i : ℕ) < a + b + (m - a - b) by omega)]

end Published2.Links.FockGoncharov
