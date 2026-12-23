import Canon.Bridge.Proofs.Lescop.ClosureValue
import Canon.Lemmas.Links3.Burau.ClosedBraid

/-!
# The Conway potential function of a closed braid

The proofs take the Conway potential function of a closed braid as a function of the logarithms of
the variables, and multiply it by `t - t⁻¹` for the variable `t` of the last strand.

## Main results

* `Published3.Links.ClosedBraidPotential.potentialNumerator_eq`
-/

namespace Published3.Links.ClosedBraidPotential

open Complex

variable {n : ℕ}

/-- **The potential function of a closed braid.**  Let the logarithms `u` of the variables be
constant on the components of the closed braid of the word `w`, and let `t = exp u`.  The numerator
of the proofs is the official potential function times `t n - (t n)⁻¹`, unless this vanishes. -/
theorem potentialNumerator_eq (w : List (Fin (n + 1 - 1) × Bool)) (u : Fin (n + 1) → ℂ)
    (hu : ∀ p, u (Braid.strandPerm w p) = u p)
    (hn : exp (u (Fin.last n)) ≠ (exp (u (Fin.last n)))⁻¹) :
    Canon.BraidWord.potentialNumerator w u =
      closedBraidPotential (fun p => Units.mk0 (exp (u p)) (exp_ne_zero _)) w *
        (exp (u (Fin.last n)) - (exp (u (Fin.last n)))⁻¹) := by
  set t : Fin (n + 1) → ℂˣ := fun p => Units.mk0 (exp (u p)) (exp_ne_zero _) with ht
  have h : Lescop.coloursAfter w t = t := by
    funext p
    rw [Lescop.coloursAfter_eq]
    refine congrArg (fun z => Units.mk0 (exp z) (exp_ne_zero z)) ?_
    simpa using (hu ((Braid.strandPerm w)⁻¹ p)).symm
  rw [ClosedBraid.closedBraidPotential_eq h, ← Lescop.topSum_last_eq_potentialNumerator w u hu,
    Units.val_inv_eq_inv_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.2 hn)).symm

end Published3.Links.ClosedBraidPotential
