import Canon.Other.Proofs.Lemmas.Knot.Tie.Conformal
import Canon.Published3.Geometry.SpecialConformal

/-!
# Special conformal transformations along the first axis

`Canon.Tie.specialConformal u` is the special conformal transformation of space whose parameter is
the vector `-u e₀` of the first axis, and `Canon.Tie.conformalDen u` is its denominator.

## Main results

* `conformalDen_eq`, `specialConformal_eq`: the two notions agree at these parameters.
-/

namespace Published3.Links.SpecialConformal

/-- The denominator of the special conformal transformation with parameter `-u e₀`. -/
theorem conformalDen_eq (u : ℝ) :
    Canon.Tie.conformalDen u = specialConformalDenominator (Canon.Tie.axis (-u)) := by
  funext x
  simp [Canon.Tie.conformalDen, specialConformalDenominator, Canon.Tie.axis,
    EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The special conformal transformation with parameter `-u e₀`. -/
theorem specialConformal_eq (u : ℝ) :
    Canon.Tie.specialConformal u = specialConformal (Canon.Tie.axis (-u)) := by
  funext x
  rw [Canon.Tie.specialConformal, specialConformal, conformalDen_eq]
  congr 1
  ext i
  fin_cases i <;> simp [Canon.Tie.axis]
  ring

end Published3.Links.SpecialConformal
