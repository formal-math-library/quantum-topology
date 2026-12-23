import Canon.Lemmas.Knot.StandardCap.Conformal
import Canon.Published3.Geometry.SpecialConformal

/-!
# Special conformal transformations of three-space

Some proofs move knots by the maps `Knot.StandardCap.conf s` of `ℝ³`. These are the official special
conformal transformations whose parameter is `s e₀`, a multiple of the first basis vector.
-/

namespace Published3.Links

/-- The denominators of the two formulas agree. -/
theorem confDenom_eq_specialConformalDenominator (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Knot.StandardCap.confDenom s v =
      specialConformalDenominator (EuclideanSpace.single (0 : Fin 3) s) v := by
  simp [Knot.StandardCap.confDenom, specialConformalDenominator, EuclideanSpace.inner_single_left,
    mul_assoc]

/-- **Special conformal transformations.** For every real number `s`, the map
`Knot.StandardCap.conf s` is the official special conformal transformation of `ℝ³` with parameter
`s e₀`. -/
theorem conf_eq_specialConformal (s : ℝ) :
    Knot.StandardCap.conf s = specialConformal (EuclideanSpace.single (0 : Fin 3) s) := by
  funext v
  rw [Knot.StandardCap.conf, specialConformal, confDenom_eq_specialConformalDenominator]
  congr 2
  ext i
  simp [mul_comm]

end Published3.Links
