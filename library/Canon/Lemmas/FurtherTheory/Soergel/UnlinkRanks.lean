import Canon.Lemmas.Soergel.Yified.ReducedRanks

/-!
# Reduced homology of unlinks

The closure of the empty word on `n + 1` strands is the unlink of `n + 1` components.  Its reduced
homology at any base point is the tensor product of a polynomial ring and an exterior algebra, one
variable and one exterior generator for each of the other components.

## Main results

* `FurtherTheory.finrank_basepointPiece_regular`: the ranks in the degrees of the complex.
* `FurtherTheory.finrank_reducedPiece_unlink`: the ranks in the normalised degrees.
-/

open Soergel

noncomputable section

namespace FurtherTheory

variable (k : Type) [Field k] [CharZero k] (n : ℕ) (r : Fin (n + 1))

/-- Two ranks at the base point of the polynomial ring in `n + 1` variables add up to the number of
exterior products times the number of monomials in `n` variables. -/
theorem finrank_basepointPiece_regular_add (a : ℤ) (j : ℕ) (b : ℤ) :
    Module.finrank k ↥((regular k (n + 1)).basepointPiece (Finset.univ.erase r) r a j b) +
        Module.finrank k
          ↥((regular k (n + 1)).basepointPiece (Finset.univ.erase r) r (a + 2) (j - 1) b) =
      if b = 0 ∧ 0 ≤ a + 2 * (j : ℤ) ∧ Even a then
        (n + 1).choose j * Nat.multichoose n ((a + 2 * (j : ℤ)) / 2).toNat else 0 := by
  have hH : ∀ a : ℤ, Module.finrank k
      (tripleHomology (rouquierEH k (n + 1) []) ((n + 1 : ℕ) - (j : ℤ)) (a + 2 * j) b) =
        if b = 0 ∧ 0 ≤ (j : ℤ) ∧ 0 ≤ a + 2 * j ∧ Even a then
          (n + 1).choose (j : ℤ).toNat * Nat.multichoose (n + 1) ((a + 2 * j) / 2).toNat
        else 0 := fun a =>
    (HHH.equivTripleHomology (rouquierEH k (n + 1) []) a j b).finrank_eq.symm.trans
      (HHH.finrank_regular_eq k (n + 1) a j b)
  have h := finrank_basepointPiece_sub_eq (k := k) (n := n + 1) [] r a j b
  rw [show a + 2 * (j : ℤ) - 2 = a - 2 + 2 * j by ring, hH, hH, Int.toNat_natCast] at h
  simp only [Int.even_iff] at h ⊢
  refine Nat.cast_injective (R := ℤ) ((Nat.cast_add _ _).trans (h.symm.trans ?_))
  by_cases hc : b = 0 ∧ 0 ≤ a + 2 * (j : ℤ) ∧ a % 2 = 0
  · obtain ⟨c, hc'⟩ : ∃ c : ℕ, a + 2 * (j : ℤ) = 2 * c := ⟨((a + 2 * j) / 2).toNat, by omega⟩
    rw [if_pos (by omega), if_pos hc, show a - 2 + 2 * (j : ℤ) = a + 2 * j - 2 by ring, hc',
      show (2 * (c : ℤ) / 2).toNat = c by omega]
    cases c with
    | zero =>
      rw [if_neg (by omega)]
      simp
    | succ c =>
      rw [if_pos (by omega), show ((2 * ((c + 1 : ℕ) : ℤ) - 2) / 2).toNat = c by omega,
        Nat.multichoose_succ_succ]
      push_cast
      ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg hc, sub_self, Nat.cast_zero]

/-- The ranks at the base point of the polynomial ring in `n + 1` variables: those of a polynomial
ring in `n` variables times an exterior algebra on `n` generators. -/
theorem finrank_basepointPiece_regular (a j b : ℤ) :
    Module.finrank k ↥((regular k (n + 1)).basepointPiece (Finset.univ.erase r) r a j b) =
      if b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a then
        n.choose j.toNat * Nat.multichoose n ((a + 2 * j) / 2).toNat
      else 0 := by
  by_cases hj : j < 0
  · rw [basepointPiece_erase_eq_bot r a j b (Or.inl hj), finrank_bot, if_neg (by omega)]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hj)
  clear hj
  induction j generalizing a with
  | zero =>
    have h := finrank_basepointPiece_regular_add k n r a 0 b
    rw [basepointPiece_erase_eq_bot r (a + 2) (((0 : ℕ) : ℤ) - 1) b (Or.inl (by omega)),
      finrank_bot, add_zero] at h
    simpa using h
  | succ j ih =>
    have h := finrank_basepointPiece_regular_add k n r a (j + 1) b
    have e : a + 2 + 2 * (j : ℤ) = a + 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, ih, e, Int.toNat_natCast] at h
    rw [Int.toNat_natCast]
    simp only [Int.even_iff] at h ⊢
    by_cases hc : b = 0 ∧ 0 ≤ a + 2 * ((j + 1 : ℕ) : ℤ) ∧ a % 2 = 0
    · rw [if_pos (by omega), if_pos hc, Nat.choose_succ_succ, add_mul, add_comm] at h
      rw [if_pos (by omega)]
      exact Nat.add_left_cancel h
    · rw [if_neg (by omega), if_neg hc, add_zero] at h
      rw [h, if_neg (by omega)]

/-- The ranks of the reduced homology of the unlink of `n + 1` components: the classes with `t`
exterior generators have `a`-degree `2 t - n` and homological degree `t`. -/
theorem finrank_reducedPiece_unlink (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k (n + 1) [] r a q t) =
      if 0 ≤ t ∧ a = 2 * t - n ∧ 0 ≤ q - n ∧ Even (q - n) then
        n.choose t.toNat * Nat.multichoose n ((q - n) / 2).toNat
      else 0 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk []))) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  simp only [Int.even_iff]
  by_cases ha : ∃ j : ℤ, 2 * j - n = a
  swap
  · rw [reducedPiece_eq_bot_of_parity r he (fun j h => ha ⟨j, by push_cast at h; omega⟩),
      finrank_bot, if_neg fun h => ha ⟨t, h.2.1.symm⟩]
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece r he (a' := q - 2 * j - n) (j := j) (b := j - t)
    (by push_cast; ring) (by push_cast; ring) (by ring)]
  refine (finrank_basepointPiece_regular k n r (q - 2 * j - n) j (j - t)).trans ?_
  simp only [Int.even_iff]
  rw [show q - 2 * j - n + 2 * j = q - n by ring]
  by_cases hj : j = t
  · subst hj
    exact if_congr (by omega) rfl rfl
  · rw [if_neg (by omega), if_neg (by omega)]

end FurtherTheory
