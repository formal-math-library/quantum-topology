import Canon.Lemmas.KhovanovRozansky.Rasmussen.OuterProjection
import Canon.Lemmas.KhovanovRozansky.Moves.QuotientCube

/-!
# The ideal of a resolution of a closed braid, letter by letter

The ideal `innerIdeal n w ε` of a resolution `ε` of the closed braid of a word `w` is generated
by the second entries of the Koszul pairs of the marks below the letters. Below the `j`-th
letter these are the two generators of the crossing, at its left and right positions, and the
difference of the marks below and above at every other position. The two generators of the
crossing span the ideal `QuotientCube.resolutionIdeal` of its resolution in the four marks around
it, so the ideal of the resolution of the braid is the sum of these ideals and of the ideals of
the arcs.

## Main results

* `KhovanovRozansky.Rasmussen.exists_below_eq`: a mark of a level other than `0` lies below a
  letter.
* `KhovanovRozansky.Rasmussen.innerIdeal_eq_iSup`: the ideal of a resolution as the sum over the
  letters.
-/

open MvPolynomial

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- A mark of a level other than `0` is the mark below a letter at some position. -/
theorem exists_below_eq {r : Mark w} (h : (ofLex r).1 ≠ 0) :
    ∃ (j : Fin w.length) (p : Fin m), r = below w j p := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h
  have hr : ofLex r = (j.succ, (ofLex r).2) := Prod.ext hj.symm rfl
  exact ⟨j, (ofLex r).2, (toLex_ofLex r).symm.trans (congrArg toLex hr)⟩

/-- The two generators of a crossing in a resolution of the closed braid lie in the ideal of the
resolution of the crossing in the marks around it. -/
theorem rowPair_below_snd_mem_resolutionIdeal (ε : Fin w.length → Bool) (j : Fin w.length)
    {p : Fin m} (hp : p = leftPos (w.get j).1 ∨ p = rightPos (w.get j).1) :
    (rowPair n w X ε (below w j p)).2 ∈
      QuotientCube.resolutionIdeal (ε j) (above w j (leftPos (w.get j).1))
        (above w j (rightPos (w.get j).1)) (below w j (rightPos (w.get j).1))
        (below w j (leftPos (w.get j).1)) := by
  rw [rowPair_below_snd]
  unfold QuotientCube.resolutionIdeal
  rcases hp with rfl | rfl
  · rw [if_pos rfl]
    cases ε j
    · exact Ideal.mem_span_pair.2 ⟨-1, -1, by ring⟩
    · exact Ideal.mem_span_pair.2 ⟨-1, 0, by ring⟩
  · rw [if_neg (leftPos_ne_rightPos _).symm, if_pos rfl]
    cases ε j
    · exact Ideal.mem_span_pair.2 ⟨0, -1, by simp⟩
    · exact Ideal.mem_span_pair.2 ⟨X (below w j (rightPos (w.get j).1)), -1, by simp; ring⟩

/-- The ideal of the resolution of a crossing in the marks around a letter lies in the ideal of
the resolution of the closed braid. -/
theorem resolutionIdeal_le_innerIdeal (ε : Fin w.length → Bool) (j : Fin w.length) :
    QuotientCube.resolutionIdeal (ε j) (above w j (leftPos (w.get j).1))
        (above w j (rightPos (w.get j).1)) (below w j (rightPos (w.get j).1))
        (below w j (leftPos (w.get j).1)) ≤ innerIdeal n w ε := by
  have h1 := rowPair_snd_mem_innerIdeal n w ε (r := below w j (leftPos (w.get j).1))
    (Fin.succ_ne_zero j)
  have h2 := rowPair_snd_mem_innerIdeal n w ε (r := below w j (rightPos (w.get j).1))
    (Fin.succ_ne_zero j)
  rw [rowPair_below_snd, if_pos rfl] at h1
  rw [rowPair_below_snd, if_neg (leftPos_ne_rightPos _).symm, if_pos rfl] at h2
  unfold QuotientCube.resolutionIdeal
  cases hε : ε j
  · rw [hε] at h2
    simp only [Bool.false_eq_true, if_false] at h2 ⊢
    rw [Ideal.span_le]
    rintro q (rfl | rfl)
    · have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (-1) h1) (Ideal.mul_mem_left _ 1 h2)
      show _ ∈ innerIdeal n w ε
      convert h using 1
      ring
    · have h := Ideal.mul_mem_left _ (-1) h2
      show _ ∈ innerIdeal n w ε
      convert h using 1
      ring
  · rw [hε] at h2
    simp only [if_true] at h2 ⊢
    rw [Ideal.span_le]
    rintro q (rfl | rfl)
    · have h := Ideal.mul_mem_left _ (-1) h1
      show _ ∈ innerIdeal n w ε
      convert h using 1
      ring
    · have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (-1) h2)
        (Ideal.mul_mem_left _ (-X (below w j (rightPos (w.get j).1))) h1)
      show _ ∈ innerIdeal n w ε
      convert h using 1
      ring

/-- **DICT-S1-IDEAL.** The ideal of a resolution of the closed braid is the sum, over the
letters, of the ideal of the resolution of the crossing (wide edge or oriented) in the marks
above and below the letter, and of the ideal of the arcs at the other positions. -/
theorem innerIdeal_eq_iSup (ε : Fin w.length → Bool) :
    innerIdeal n w ε = ⨆ j : Fin w.length,
      (QuotientCube.resolutionIdeal (ε j) (above w j (leftPos (w.get j).1))
          (above w j (rightPos (w.get j).1)) (below w j (rightPos (w.get j).1))
          (below w j (leftPos (w.get j).1)) ⊔
        Ideal.span ((fun p => (X (above w j p) - X (below w j p) : MvPolynomial (Mark w) ℚ)) ''
          {p | p ≠ leftPos (w.get j).1 ∧ p ≠ rightPos (w.get j).1})) := by
  apply le_antisymm
  · unfold innerIdeal
    rw [Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨j, p, rfl⟩ := exists_below_eq w hr
    refine Submodule.mem_iSup_of_mem j ?_
    by_cases hp : p = leftPos (w.get j).1 ∨ p = rightPos (w.get j).1
    · exact Ideal.mem_sup_left (rowPair_below_snd_mem_resolutionIdeal n w ε j hp)
    · rw [not_or] at hp
      refine Ideal.mem_sup_right ?_
      show (rowPair n w X ε (below w j p)).2 ∈ _
      rw [rowPair_below_snd, if_neg hp.1, if_neg hp.2, ← neg_sub]
      exact neg_mem (Ideal.subset_span ⟨p, hp, rfl⟩)
  · refine iSup_le fun j => sup_le (resolutionIdeal_le_innerIdeal n w ε j) ?_
    rw [Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have h := rowPair_snd_mem_innerIdeal n w ε (r := below w j p) (Fin.succ_ne_zero j)
    rw [rowPair_below_snd, if_neg hp.1, if_neg hp.2] at h
    have h' := neg_mem h
    rwa [neg_sub] at h'

end Rasmussen

end KhovanovRozansky
