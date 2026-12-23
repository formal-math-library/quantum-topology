import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# The coordinates of the hyperboloid on the upper half-space

The proofs on the convexity of hyperbolic balls write the vector of a point of the upper half-space
on the hyperboloid as three functions: the real coordinates `coordA` and `coordB` and the complex
coordinate `coordU`.  These are the coordinates of the official isometry
`Published3.HyperboloidModel.ofHalfSpace`.

## Main results

* `Published3.Links.ofHalfSpace_apply_zero`: the first coordinate is `coordA`.
* `Published3.Links.ofHalfSpace_apply_three`: the last coordinate is `coordB`.
* `Published3.Links.coordU_eq`: the two coordinates in the middle are those of `coordU`.
-/

open Hyperbolic.UpperHalfSpace

namespace Published3.Links

variable (p : Hyperbolic.UpperHalfSpace)

/-- The first coordinate, the time. -/
theorem ofHalfSpace_apply_zero : (HyperboloidModel.ofHalfSpace p).1 0 = coordA p := by
  simp [HyperboloidModel.ofHalfSpace, coordA]

/-- The last coordinate. -/
theorem ofHalfSpace_apply_three : (HyperboloidModel.ofHalfSpace p).1 3 = coordB p := by
  simp [HyperboloidModel.ofHalfSpace, coordB]

/-- The coordinates in the middle are the real part and the imaginary part of the complex
coordinate. -/
theorem coordU_eq :
    coordU p = ⟨(HyperboloidModel.ofHalfSpace p).1 1, (HyperboloidModel.ofHalfSpace p).1 2⟩ := by
  apply Complex.ext
  · exact (Complex.smul_re _ _).trans (inv_mul_eq_div _ _)
  · exact (Complex.smul_im _ _).trans (inv_mul_eq_div _ _)

end Published3.Links
