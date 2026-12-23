import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SideLinks

/-!
# Three neighbouring points

The symmetric points as seen from one of them, with a small pair beside it.

## Main results

* `SymplecticKhovanov.fibre_seenFrom`: the fibre does not depend on the point.
* `SymplecticKhovanov.prod_X_sub_C_triplePoints`: the polynomial with the roots `triplePoints k η`.
-/

open Function SeidelSmith Polynomial

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {k : Fin (2 * n)}

theorem seenFrom_self : seenFrom k k = 0 := by simp [seenFrom]

theorem injective_seenFrom : Injective (seenFrom k) := fun i j h =>
  (FurtherTheory.SymplecticKhovanov.strictMono_symmetricPoints n).injective
    (by simpa [seenFrom] using h)

theorem fibre_seenFrom (hn : 1 ≤ n) :
    fibre n (seenFrom k) = fibre n fun l => (symmetricPoints n l : ℂ) := by
  refine Eq.trans ?_ (fibre_sub_const hn _ (symmetricPoints n k : ℂ))
  congr 1
  funext l
  exact Complex.ofReal_sub _ _

theorem prod_X_sub_C_triplePoints (k : Fin (2 * n)) (η : ℝ) :
    ∏ l, (X - C (triplePoints k η l : ℂ)) =
      X * (X ^ 2 - C ((η : ℂ) ^ 2)) * ∏ l ∈ Finset.univ.erase k, (X - C (seenFrom k l)) := by
  rw [prod_eq_mul_prod_erase k]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun l hl => ?_)
  · simp [triplePoints]
    ring
  · have h1 : l.val ≠ k := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hl)
    refine congrArg (fun x : ℝ => X - C (x : ℂ)) ?_
    rcases lt_or_gt_of_ne h1 with h | h
    · simp only [if_pos (Fin.lt_def.2 h), triplePoints, dif_pos h]
    · simp only [if_neg (Fin.lt_def.not.2 h.not_gt), triplePoints]
      split_ifs <;> first | (exfalso; omega) | rfl

end SymplecticKhovanov
