import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# Reduced homology of the torus knots on two strands

Over a field of characteristic zero the word `σ_1 ^ (2 s + 1)` on two strands has reduced homology
of rank one in `2 s + 1` degrees `(a, q, t)` and of rank zero in the others.

## Main results

* `FurtherNotions.finrank_reducedPiece_replicate_odd`: the rank in every degree.
-/

noncomputable section

namespace FurtherNotions

open Soergel

/-- A sum of indicators of which at most one is not zero. -/
theorem sum_range_ite_eq (N : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∃ l < N, p l)]
    (hp : ∀ l l', p l → p l' → l = l') :
    ∑ l ∈ Finset.range N, (if p l then 1 else 0) = if ∃ l < N, p l then 1 else 0 := by
  split_ifs with h
  · obtain ⟨l, hl, h⟩ := h
    rw [Finset.sum_eq_single l (fun b _ hb => if_neg fun h' => hb (hp _ _ h' h))
      fun h' => absurd (Finset.mem_range.mpr hl) h', if_pos h]
  · exact Finset.sum_eq_zero fun l hl => if_neg fun h' => h ⟨l, Finset.mem_range.mp hl, h'⟩

/-- The closure of an odd power of the generator on two strands has one component. -/
theorem sameCycle_toPerm_replicate_odd (s : ℕ) (i : Fin 2) :
    (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate (2 * s + 1) ((0 : Fin (2 - 1)), true)))))⁻¹.SameCycle 0 i := by
  have h : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate (2 * s + 1) ((0 : Fin (2 - 1)), true)))) = Equiv.swap 0 1 := by
    rw [Braid.BraidGroup.mk_mk_replicate_true, map_pow, Braid.BraidGroup.toPerm_σ_eq_swap,
      pow_succ, pow_mul, sq, Equiv.swap_mul_self, one_pow, one_mul]
    rfl
  rw [h, Equiv.Perm.sameCycle_inv]
  fin_cases i
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

variable (k : Type) [Field k]

/-- The ranks of the triply graded homology of `σ_1 ^ (2 s + 1)`. -/
theorem finrank_HHH_rouquierEH_replicate_odd (s : ℕ) (c h b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 (List.replicate (2 * s + 1) (0, true))) c h b) =
      ∑ l ∈ Finset.range (s + 1), (if b - (2 * s + 1) + 2 * l = 0 ∧ (h = 0 ∨ h = 1) ∧
          0 ≤ c + (2 * s + 1) - 4 * l + 2 * h ∧ Even (c + (2 * s + 1) - 4 * l) then 1 else 0) +
        ∑ l ∈ Finset.range s, if b - (2 * s + 1) + 2 * l + 2 = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧
          0 ≤ c + (2 * s + 1) - 4 * l + 2 * (h - 1) ∧ Even (c + (2 * s + 1) - 4 * l)
            then 1 else 0 := by
  obtain ⟨e⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k 2
    (List.replicate (2 * s + 1) (0, true)) c h b
  have hs : ((List.replicate (2 * s + 1) ((0 : Fin (2 - 1)), true)).map
      fun x => if x.2 then (1 : ℤ) else -1).sum = 2 * s + 1 := by
    simp
  rw [hs] at e
  simp only [e.finrank_eq, TwoStrand.finrank_HHH_rouquierHM_replicate_odd,
    TwoStrand.finrank_HHH_regular_one_eq]

/-- The first differences of the ranks of the triply graded homology. -/
theorem finrank_HHH_rouquierEH_replicate_odd_sub_two (s : ℕ) (c h b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 (List.replicate (2 * s + 1) (0, true))) c h b) =
      Module.finrank k (HHH (rouquierEH k 2 (List.replicate (2 * s + 1) (0, true))) (c - 2) h b) +
        ((if ∃ l < s + 1, b - (2 * s + 1) + 2 * l = 0 ∧ (h = 0 ∨ h = 1) ∧
            c + (2 * s + 1) - 4 * l + 2 * h = 0 then 1 else 0) +
          if ∃ l < s, b - (2 * s + 1) + 2 * l + 2 = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧
            c + (2 * s + 1) - 4 * l + 2 * (h - 1) = 0 then 1 else 0) := by
  rw [← sum_range_ite_eq _ _ fun l l' h h' => by omega,
    ← sum_range_ite_eq _ _ fun l l' h h' => by omega,
    finrank_HHH_rouquierEH_replicate_odd, finrank_HHH_rouquierEH_replicate_odd,
    add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [ite_nonneg_even_eq_add, show c - 2 + (2 * s + 1) - 4 * l = c + (2 * s + 1) - 4 * l - 2 by
      ring]

/-- The reduced homology of the torus knot `T(2, 2 s + 1)`: `a ^ (2 s)` times the sum of the
`q ^ (4 l - 2 s) t ^ (2 l)` for `l ≤ s`, and `a ^ (2 s + 2)` times the sum of the
`q ^ (4 l - 2 s + 2) t ^ (2 l + 3)` for `l < s`. -/
theorem finrank_reducedPiece_replicate_odd [CharZero k] (s : ℕ) (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 2 (List.replicate (2 * s + 1) (0, true)) 0 a q t) =
      if (a = 2 * s ∧ ∃ l ≤ s, q = 4 * l - 2 * s ∧ t = 2 * l) ∨
        (a = 2 * s + 2 ∧ ∃ l < s, q = 4 * l - 2 * s + 2 ∧ t = 2 * l + 3) then 1 else 0 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk (List.replicate (2 * s + 1) ((0 : Fin (2 - 1)), true))))) = 2 * s + 1 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp [List.countP_replicate]
  have hσ := sameCycle_toPerm_replicate_odd s
  have hdiff := finrank_HHH_rouquierEH_replicate_odd_sub_two k s
  have hfin : ∀ c h b : ℤ, Module.Finite k
      (HHH (rouquierEH k 2 (List.replicate (2 * s + 1) (0, true))) c h b) := fun c h b => by
    obtain ⟨e⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k 2
      (List.replicate (2 * s + 1) (0, true)) c h b
    have := TwoStrand.finite_HHH_rouquierHM_replicate k (2 * s + 1)
    exact Module.Finite.equiv e.symm
  generalize List.replicate (2 * s + 1) ((0 : Fin (2 - 1)), true) = w at he hσ hdiff hfin ⊢
  by_cases ha : ∃ j : ℤ, 2 * j + 2 * s = a
  swap
  · rw [reducedPiece_eq_bot_of_parity 0 he (fun j h => ha ⟨j, by push_cast at h; omega⟩),
      finrank_bot, if_neg]
    exact fun h => h.elim (fun h => ha ⟨0, by omega⟩) fun h => ha ⟨1, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece 0 he (a' := q - 2 * j - 1) (j := j) (b := j + (2 * s + 1) - t)
    (by push_cast; omega) (by push_cast; omega) (by omega)]
  by_cases hj : j < 0 ∨ (2 : ℤ) ≤ j
  · rw [basepointPiece_erase_eq_bot 0 _ _ _ hj, finrank_bot, if_neg]
    omega
  obtain ⟨tr⟩ := nonempty_diagonalTranslation_rouquierEH k 2 w
  have h0 : ∀ c b : ℤ,
      Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0 c 0 b) +
        Module.finrank k (HHH (rouquierEH k 2 w) (c - 2) 0 b) =
      Module.finrank k (HHH (rouquierEH k 2 w) c 0 b) := fun c b => by
    have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ c 0 b
    rwa [basepointPiece_erase_eq_bot (0 : Fin 2) _ (0 - 1) _ (Or.inl (by omega)), finrank_bot,
      add_zero] at h
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · have h := h0 (q - 2 * 0 - 1) (0 + (2 * s + 1) - t)
    rw [hdiff (q - 2 * 0 - 1), add_comm] at h
    rw [Nat.add_left_cancel h, add_eq_left.mpr (if_neg fun ⟨l, _, _, h, _⟩ => by omega)]
    refine if_congr ⟨fun ⟨l, hl, h1, _, h2⟩ => Or.inl ⟨by omega, l, by omega, by omega, by omega⟩,
      fun h => ?_⟩ rfl rfl
    obtain ⟨-, l, hl, h1, h2⟩ | ⟨h, -⟩ := h
    · exact ⟨l, by omega, by omega, Or.inl rfl, by omega⟩
    · omega
  · have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ (q - 2 * 1 - 1) 1 (1 + (2 * s + 1) - t)
    have h' := h0 (q - 2 * 1 - 1 + 2) (1 + (2 * s + 1) - t)
    rw [sub_self, hdiff (q - 2 * 1 - 1), add_comm] at h
    have h2 := Nat.add_left_cancel h
    rw [hdiff (q - 2 * 1 - 1 + 2), add_comm] at h'
    rw [Nat.add_left_cancel h', add_eq_left.mpr (if_neg fun ⟨l, _, _, h, _⟩ => by omega),
      add_comm] at h2
    refine (Nat.add_left_cancel (h2.trans (congrArg (· + _) (if_congr ⟨fun ⟨l, hl, h1, _, h2⟩ =>
      ⟨l, hl, h1, Or.inl rfl, by omega⟩, fun ⟨l, hl, h1, _, h2⟩ => ⟨l, hl, h1, Or.inr rfl, by
        omega⟩⟩ rfl rfl)))).trans (if_congr ⟨fun ⟨l, hl, h1, _, h2⟩ =>
      Or.inr ⟨by omega, l, hl, by omega, by omega⟩, fun h => ?_⟩ rfl rfl)
    obtain ⟨h, -⟩ | ⟨-, l, hl, h1, h2⟩ := h
    · omega
    · exact ⟨l, hl, by omega, Or.inl (sub_self 1), by omega⟩

end FurtherNotions
