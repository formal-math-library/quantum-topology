import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.Specialise
import Canon.Published3.Algebra.PointSpecialization

/-!
# Specializations of real points

The proofs call a real point a specialization of another one when it satisfies all its polynomial
relations with rational coefficients. This is the official notion over the field of rational
numbers.

## Main result

* `Published3.Links.PointSpecialization.specialises_iff_isSpecialization`
-/

namespace Published3.Links.PointSpecialization

/-- **Specializations.** A real point specialises another one exactly when it is a specialization of
it over the rational numbers. -/
theorem specialises_iff_isSpecialization {ι : Type*} {z w : ι → ℝ} :
    LowDimensionalTopology.Specialises z w ↔ IsSpecialization ℚ z w :=
  Iff.rfl

end Published3.Links.PointSpecialization
