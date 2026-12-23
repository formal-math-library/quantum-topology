/-
The specialisation of symmetric functions to power series that gives the coloured unknot.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Canon.SymmetricFunction.Macdonald

/-!
# The specialisation at `(1 - A) / (1 - Q)`

The ring homomorphism `SkeinStructure.PlaneCurve.unknotEval` sends the complete symmetric functions
with integer coefficients to power series in `Q` over `ℤ[A]`.  Mapped to any algebra over a field,
its values are those of `SymmetricFunction.principalSpecialization t a`, where `t` and `a` are the
images of `Q` and `A`.  In the field of fractions of the power series this determines it.

## Main statements

* `Published2.Links.SymmetricFunction.map_unknotEval`: the values in an algebra over a field.
* `Published2.Links.SymmetricFunction.algebraMap_unknotEval`: the values in the field of fractions.
-/

noncomputable section

namespace Published2.Links.SymmetricFunction

open SkeinStructure.PlaneCurve _root_.SymmetricFunction

/-- In every algebra over a field that receives the power series in `Q` over `ℤ[A]`, the variable
`Q` going to a scalar `t`, the specialisation at `(1 - A) / (1 - Q)` is the principal specialisation
at `t` with the image of `A` in place of the power of `t`. -/
theorem map_unknotEval {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (ψ : PowerSeries (Polynomial ℤ) →+* R) {t : K} (ht : ψ PowerSeries.X = algebraMap K R t)
    (P : MvPolynomial ℕ ℤ) :
    ψ (unknotEval P) = principalSpecialization t (ψ (PowerSeries.C Polynomial.X))
      (P.map (Int.castRingHom K)) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  suffices h : ψ.comp unknotEval =
      (principalSpecialization t (ψ (PowerSeries.C Polynomial.X))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom K)) from congrArg (fun g => g P) h
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun m => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, unknotEval,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_prod]
  refine Eq.trans ?_ (MvPolynomial.aeval_X _ _).symm
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd : ψ (1 - PowerSeries.X ^ (i + 1)) = algebraMap K R (1 - t ^ (i + 1)) := by
    simp only [map_sub, map_one, map_pow, ht]
  have hu : algebraMap K R (1 - t ^ (i + 1)) *
      ψ (PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1) = 1 := by
    rw [← hd, ← ψ.map_mul, PowerSeries.mul_invOfUnit _ _ (by simp), ψ.map_one]
  have ht0 : 1 - t ^ (i + 1) ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at hu
    exact zero_ne_one hu
  have hi : ψ (PowerSeries.invOfUnit (1 - PowerSeries.X ^ (i + 1)) 1) =
      algebraMap K R (1 - t ^ (i + 1))⁻¹ := by
    refine left_inv_eq_right_inv ((mul_comm _ _).trans hu) ?_
    rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
  rw [ψ.map_mul, hi]
  simp only [map_sub, map_one, map_pow, map_mul, ht]

/-- In the field of fractions of the power series in `Q` over `ℤ[A]`, the specialisation at
`(1 - A) / (1 - Q)` is the principal specialisation at `Q` with `A` in place of the power of `Q`. -/
theorem algebraMap_unknotEval (P : MvPolynomial ℕ ℤ) :
    algebraMap _ (FractionRing (PowerSeries (Polynomial ℤ))) (unknotEval P) =
      principalSpecialization (K := FractionRing (PowerSeries (Polynomial ℤ)))
        (algebraMap (PowerSeries (Polynomial ℤ)) _ PowerSeries.X)
        (algebraMap (PowerSeries (Polynomial ℤ)) _ (PowerSeries.C Polynomial.X))
        (P.map (Int.castRingHom _)) :=
  map_unknotEval (algebraMap _ _) rfl P

end Published2.Links.SymmetricFunction
