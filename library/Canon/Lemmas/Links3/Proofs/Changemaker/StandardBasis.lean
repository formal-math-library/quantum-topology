import Canon.Lemmas.Greene.ChangemakerBasis
import Canon.Published3.Changemaker.StandardBasis

/-!
# Changemakers and their standard bases

The proofs define a changemaker by the inequalities between its entries. Such vectors are the
official changemakers, and they have the official standard basis.

## Main results

* `Published3.Links.StandardBasis.isChangemaker_iff`: the changemakers.
* `Published3.Links.StandardBasis.isTightAt_iff`: the tight indices.
* `Published3.Links.StandardBasis.maxSet_eq`: the sets of smaller coins.
* `Published3.Links.StandardBasis.standardVector_eq`: the vectors of the standard basis.
* `Published3.Links.StandardBasis.coe_standardBasis`: the standard basis.
-/

namespace Published3.Links.StandardBasis

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Changemakers.** A vector satisfies the inequalities if and only if it is a changemaker. -/
theorem isChangemaker_iff : Greene.IsChangemaker σ ↔ IsChangemaker σ := by
  constructor
  · intro h
    exact ⟨h.zero_eq, h.monotone,
      (Greene.isChangemaker_iff_exists_subset_sum_eq h.zero_eq h.monotone).1 h⟩
  · intro h
    exact (Greene.isChangemaker_iff_exists_subset_sum_eq h.zero_eq h.monotone).2 h.exists_sum_eq

/-- **Tight indices** are the same. -/
theorem isTightAt_iff {j : Fin (n + 1)} : Greene.IsTightAt σ j ↔ Changemaker.IsTight σ j :=
  Iff.rfl

variable (σ) in
/-- **The smaller coins** that make up a coin are the same. -/
theorem maxSet_eq (j : Fin (n + 1)) : Greene.maxSet σ j = Changemaker.changeSet σ j := by
  rw [Greene.maxSet, Changemaker.changeSet, Finset.max_eq_sup_withBot, Finset.sup_image,
    Finset.apply_sup_eq_sup_comp (WithBot.unbotD ⊥) _ rfl]
  · rfl
  · rintro (_ | x) (_ | y)
    exacts [(max_self _).symm, (bot_sup_eq _).symm, (sup_bot_eq _).symm, rfl]

/-- **The vectors of the standard basis** are the same. At the index `0`, which does not belong to
the standard basis, the two definitions can differ. -/
theorem standardVector_eq {j : Fin (n + 1)} (hj : j ≠ 0) :
    Greene.standardVector σ j = Changemaker.standardVector σ j := by
  funext i
  by_cases h : Changemaker.IsTight σ j
  · rw [Greene.standardVector_of_isTightAt h, Changemaker.standardVector, if_pos h]
    rcases eq_or_ne i j with rfl | hij
    · simp [hj]
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [hij]
      · simp [hij, hi, Finset.sum_pi_single, Fin.pos_iff_ne_zero]
  · rw [Greene.standardVector_of_not_isTightAt h, Changemaker.standardVector, if_neg h, maxSet_eq]
    rcases eq_or_ne i j with rfl | hij
    · have : i ∉ Changemaker.changeSet σ i := fun hi =>
        lt_irrefl i (Greene.lt_of_mem_maxSet (maxSet_eq σ i ▸ hi))
      simp [this, Finset.sum_pi_single]
    · simp [hij, Finset.sum_pi_single]

/-- **The standard basis** is the same. -/
theorem coe_standardBasis (h : Greene.IsChangemaker σ) (j : Fin n) :
    (h.standardBasis j : Fin (n + 1) → ℤ) = Changemaker.standardBasis σ j := by
  rw [h.standardBasis_apply]
  exact standardVector_eq (Fin.succ_ne_zero j)

end Published3.Links.StandardBasis
