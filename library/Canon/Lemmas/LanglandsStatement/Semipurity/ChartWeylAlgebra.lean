import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.FrameWeylAlgebra

/-!
# Differential operators on a chart isomorphic to affine space

On an affine open with coordinates the Weyl algebra maps to the differential operators by the
coordinates and their derivatives, bijectively when the coordinates identify the functions with
polynomials.

## Main results

* `Semipurity.chartWeylHom`, `Semipurity.chartWeylHom_bijective`: the case of a chart.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry MvPolynomial Monodromic

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The derivations of the frame of a chart are dual to the coordinates. -/
theorem differentialFrameOn_der_coord (i j : Fin n) :
    (differentialFrameOn X hU c).der i (c.coord j) = if i = j then 1 else 0 := by
  refine (c.deriv_coord i j).trans ?_
  rcases eq_or_ne i j with rfl | h
  · rw [if_pos rfl]
  · rw [if_neg h]

/-- The Weyl algebra to the differential operators on a chart, by its coordinates. -/
def chartWeylHom : WeylAlgebra k (Fin n) →ₐ[k] differentialOperatorsOn X U :=
  (differentialFrameOn X hU c).weylHom c.coord (differentialFrameOn_der_coord X hU c)

/-- On a chart isomorphic to affine space the differential operators are the Weyl algebra. -/
theorem chartWeylHom_bijective
    (hpoly : Function.Bijective (aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U))) :
    Function.Bijective (chartWeylHom X hU c) :=
  (differentialFrameOn X hU c).weylHom_bijective
    (fun a => (coe_differentialFrameOn_coeff X hU c _).trans (functionOperators_algebraMap a))
    c.coord _ hpoly

/-- The image of a coordinate. -/
theorem chartWeylHom_X (i : Fin n) :
    chartWeylHom X hU c (WeylAlgebra.X i) = mulOn X U (c.coord i) :=
  ((differentialFrameOn X hU c).weylHom_X c.coord _ i).trans
    (coe_differentialFrameOn_coeff X hU c _)

/-- The image of a derivation. -/
theorem chartWeylHom_D (i : Fin n) :
    chartWeylHom X hU c (WeylAlgebra.D i) = (differentialFrameOn X hU c).op i :=
  (differentialFrameOn X hU c).weylHom_D c.coord _ i

end Semipurity
