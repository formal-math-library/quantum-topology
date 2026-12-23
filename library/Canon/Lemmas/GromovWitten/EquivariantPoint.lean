/-
The equivariant cohomology of a point and the field of the equivariant parameters.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Polynomial

/-!
# The equivariant cohomology of a point

* `GromovWitten.exists_cohomologyRing_algHom_equivariantField`: the field of the equivariant
  parameters is the field of fractions of the equivariant cohomology of a point.
-/

open AlgebraicTopology ComplementaryLemmas.ProjectiveSpace

namespace GromovWitten

/-- **The field of the equivariant parameters is the field of fractions of the equivariant
cohomology of a point** for the torus of rank two, whose classifying space is the square of infinite
complex projective space.  The parameters are the Euler classes of the two tautological lines. -/
theorem exists_cohomologyRing_algHom_equivariantField :
    ∃ f : (DirectSum ℕ fun n => singularCohomologyB ℚ (Point × Point) ℚ n) →ₐ[ℚ] EquivariantField,
      Function.Injective f ∧ (∀ z, ∃ a b, f b ≠ 0 ∧ z = f a / f b) ∧
      f (DirectSum.of _ 2 (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst (x ℚ))) =
        equivariantParameter 0 ∧
      f (DirectSum.of _ 2 (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd (x ℚ))) =
        equivariantParameter 1 := by
  let e := AlgEquiv.ofBijective _ (bijective_evenEval_square ℚ)
  have he (i : Fin 2) := congrArg (algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField)
    ((e.symm_apply_eq (y := MvPolynomial.X i)).2
      (evenEval_X ℚ _ (even_pair even_two even_two) i).symm)
  have hi := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EquivariantField
  refine ⟨(IsScalarTower.toAlgHom ℚ _ EquivariantField).comp e.symm.toAlgHom,
    hi.comp e.symm.injective, fun z => ?_, he 0, he 1⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) z
  exact ⟨e a, e b, fun h => nonZeroDivisors.ne_zero hb (hi (by simpa using h)), by simp⟩

end GromovWitten
