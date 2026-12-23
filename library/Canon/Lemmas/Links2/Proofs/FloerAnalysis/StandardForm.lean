/-
The standard form that tames the complex structure and the official symplectic form.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard symplectic form of `ℂ^d`

## Main result

* `Published2.Links.FloerAnalysis.standardForm_eq_symplecticForm`: the form
  `FloerAnalysis.Orientation.standardForm d` is the official symplectic form of the Hermitian space
  `ℂ^d`.
-/

namespace Published2.Links.FloerAnalysis

/-- The standard form `FloerAnalysis.Orientation.standardForm d`, the sum over the coordinates of
the real inner products of `i v` and `w`, is the official symplectic form
`EmbeddedKahler.symplecticForm` of the Hermitian vector space `ℂ^d`, for every `d` and all
vectors. -/
theorem standardForm_eq_symplecticForm (d : ℕ) (v w : EuclideanSpace ℂ (Fin d)) :
    _root_.FloerAnalysis.Orientation.standardForm d v.ofLp w.ofLp =
      EmbeddedKahler.symplecticForm v w := by
  rw [EmbeddedKahler.symplecticForm, PiLp.inner_apply, Complex.im_sum]
  simp only [_root_.FloerAnalysis.Orientation.standardForm, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change inner ℝ (Complex.I * v k) (w k) = _
  simp [Complex.inner]
  ring

end Published2.Links.FloerAnalysis
