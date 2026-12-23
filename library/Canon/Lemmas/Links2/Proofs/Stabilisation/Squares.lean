import Canon.Published2.Stabilisation
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.SquareSaddle

/-!
# Functions of the plane with signed squares of further coordinates

The proofs add multiples of squares of `p` coordinates to a function of the last two.  This is the
stabilisation of the function; the coordinates are rescaled if the coefficients are not signs.

## Main results

* `Published2.Links.Stabilisation.squaresHeight_eq`: coefficients `1` and `-1`.
* `Published2.Links.Stabilisation.squaresHeight_eq_rescaled`: all coefficients.
-/

open Published2.Stabilisation TangleGeneral.Values

namespace Published2.Links.Stabilisation

variable {p : ℕ}

/-- **A function of the plane with signed squares of further coordinates is its stabilisation** by
the same signs. -/
theorem squaresHeight_eq (σ : Fin p → ℤˣ) (g : (Fin 2 → ℝ) → ℝ) (x : Fin (p + 2) → ℝ) :
    squaresHeight (fun a => ((σ a : ℤ) : ℝ)) g x =
      stabilise σ g (fun r => x (Fin.natAdd p r), fun a => x (Fin.castAdd 2 a)) :=
  rfl

/-- For arbitrary coefficients it is the stabilisation by their signs, in rescaled coordinates. -/
theorem squaresHeight_eq_rescaled (ε : Fin p → ℝ) (g : (Fin 2 → ℝ) → ℝ) (x : Fin (p + 2) → ℝ) :
    squaresHeight ε g x = stabilise (fun a => if ε a < 0 then -1 else 1) g
      (fun r => x (Fin.natAdd p r), fun a => √|ε a| * x (Fin.castAdd 2 a)) := by
  refine congrArg (g _ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← mul_assoc]
  rcases lt_or_ge (ε a) 0 with h | h
  · simp [h, abs_of_neg h]
  · simp [h.not_gt, abs_of_nonneg h]

end Published2.Links.Stabilisation
