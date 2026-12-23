/-
The vector of a horoball in Minkowski space and its Hermitian matrix.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Published3.Hyperbolic.LightCone

/-!
# The vector of a horoball

The systems of sites are sets of Hermitian `2 × 2` matrices, and the convex hull construction takes
place in Minkowski space of dimension four. The vector of a horoball is twice the matrix of the
horoball, and minus its Minkowski product with a point of the hyperboloid is the value of the matrix
at the point. So the horosphere is given by the same equation in both models.

* `Published3.Links.HoroballVector.hermitian_horoballVector`: the vector and the matrix.
* `Published3.Links.HoroballVector.minkowskiForm_horoballVector`: the values at a point.
-/

noncomputable section

open Complex ComplexConjugate Hyperbolic.SiteCells Hyperboloid Published3.HyperboloidModel
open scoped MatrixGroups

namespace Published3.Links.HoroballVector

/-- The entries of the matrix of a horoball. -/
theorem horoballVector_eq (g : SL(2, ℂ)) :
    Hyperbolic.SiteCells.horoballVector g =
      (normSq (g 0 0), normSq (g 1 0), g 0 0 * conj (g 1 0)) := by
  rw [← ofMatrix_toMatrix (Hyperbolic.SiteCells.horoballVector g),
    Hyperbolic.SiteCells.horoballVector, toMatrix_congruence]
  change ((_ : ℂ).re, (_ : ℂ).re, (_ : ℂ)) = _
  simp [toMatrix, Matrix.mul_apply, normSq_apply]

/-- **The vector of a horoball.**  The Hermitian matrix of the vector of a horoball in Minkowski
space is twice the matrix of the horoball. -/
theorem hermitian_horoballVector (g : SL(2, ℂ)) :
    (hermitian (HyperboloidModel.horoballVector g) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℝ) • toMatrix (Hyperbolic.SiteCells.horoballVector g) := by
  rw [horoballVector_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitian, HyperboloidModel.horoballVector, toMatrix] <;> ring

/-- **The horosphere.**  The Minkowski product of the vector of a horoball with a point of the
hyperboloid is minus the value of the matrix of the horoball at the point. -/
theorem minkowskiForm_horoballVector (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    minkowskiForm (HyperboloidModel.horoballVector g) (ofHalfSpace p) =
      -polar (Hyperbolic.SiteCells.horoballVector g) (ofPoint p) := by
  have := p.t_pos
  rw [horoballVector_eq, minkowskiForm_four, polar_apply]
  simp [HyperboloidModel.horoballVector, ofHalfSpace, ofPoint]
  field_simp
  ring

end Published3.Links.HoroballVector

end
