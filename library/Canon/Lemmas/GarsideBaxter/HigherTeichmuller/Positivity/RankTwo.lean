/-
Hyperbolic structures are positive in rank two.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese

/-!
# Rank two

In rank two the principal homomorphism is the identity, so a homomorphism to `PSL₂(ℝ)` is positive
relative to itself.

## Main statements

* `GarsideBaxter.HigherTeichmuller.fuchsianLift_two`
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_self`
-/

open FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ]

/-- In rank two the principal homomorphism is the identity. -/
theorem fuchsianLift_two (ρ : Γ →* RealPGL 2) : fuchsianLift 2 ρ = ρ := by
  refine MonoidHom.ext fun γ => ?_
  change principalPGL 2 (ρ γ) = ρ γ
  induction ρ γ using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    refine congrArg Matrix.ProjGenLinGroup.mk (Units.ext (Matrix.ext fun i j => ?_))
    change MvPolynomial.coeff _ (linearSubst _ (MvPolynomial.monomial _ 1)) = _
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, map_one, one_mul, map_mul, map_pow, map_pow]
    fin_cases i <;> fin_cases j <;>
      simp [linearSubst, formExponent, Fin.sum_univ_two, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]

/-- A homomorphism to `PSL₂(ℝ)` is positive relative to itself. -/
theorem isPositiveRep_self (ρ₀ : Γ →* PSL(2, ℝ)) : IsPositiveRep ρ₀ (pslToPGL.comp ρ₀) :=
  fuchsianLift_two (pslToPGL.comp ρ₀) ▸ isPositiveRep_fuchsianLift 2 ρ₀

end GarsideBaxter.HigherTeichmuller
