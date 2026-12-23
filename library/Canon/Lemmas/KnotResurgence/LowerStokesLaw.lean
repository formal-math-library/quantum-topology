/-
Stokes constants of transseries with one common power of the variable, in both half-planes.
-/
import Canon.KnotResurgence.WeightedJump
import Canon.Lemmas.KnotResurgence.SingularPoints
import Canon.Lemmas.KnotResurgence.WeightedStokesLaw

/-!
# Stokes constants with a common power of `τ` in the lower half-plane

* `Resurgence.ExponentialFamily.isStokesData_iff_isLowerWeightedStokesData`: with one common power
  the constants of the transseries on the rays of the two half-planes are the Stokes constants of
  the family, those of Garoufalidis, Gu and Mariño.
-/

open Complex Filter Set

open scoped Real Topology

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- **With one common power `Resurgence.ExponentialFamily.IsLowerWeightedStokesData` is the law of
Garoufalidis, Gu and Mariño** on the rays of arguments in `[π, 2π)`: the Stokes constants of the
family are the arrays that are constants of the transseries `τ^c Φ_σ` on the rays of the upper
half-plane and constants of the transseries `τ^c' Φ_σ` on those of the lower one, `c = c' = 0`
included. -/
theorem isStokesData_iff_isLowerWeightedStokesData (c c' : ℂ) (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔ StatementNotions.IsUpperWeightedStokesData F (fun _ => c) S ∧
      F.IsLowerWeightedStokesData (fun _ => c') S := by
  refine (StatementNotions.isStokesData_iff_isUpperWeightedStokesData F c S).trans
    (and_congr_right fun h => .trans ?_ ((and_iff_right h.1).trans (and_iff_right h.2.1)).symm)
  refine forall₂_congr fun θ _ => exists_congr fun r => and_congr_right fun _ =>
    forall₂_congr fun t _ => exists₂_congr fun u l => and_congr_right fun _ =>
      forall_congr' fun σ => ?_
  have hne : cexp (F.action σ / (2 * π * I * (t * Circle.exp θ))) *
      cexp (c' * (Real.log t + θ * I)) ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  rw [← hasSum_mul_left_iff hne, mul_sub]
  refine iff_of_eq (congrArg (HasSum · _) (funext fun p => ?_))
  have h := F.exp_mul_exp_neg_singularPoint_div σ p.1.1 p.1.2 (t * Circle.exp θ)
  rw [neg_mul_eq_neg_mul, neg_mul_eq_neg_mul] at h
  linear_combination S σ p.1.1 p.1.2 * cexp (c' * (Real.log t + θ * I)) * l p.1.1 * h

end Resurgence.ExponentialFamily
