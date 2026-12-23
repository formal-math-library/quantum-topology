/-
The Hermitian matrices of the points of hyperbolic 3-space, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Published2.HermitianModel

/-!
# The Hermitian matrices of points

The proofs attach to the point `(z, t)` of their upper half-space a Hermitian matrix, and the
official Hermitian model of hyperbolic 3-space does so for the official upper half-space. Under the
identity of the coordinates these matrices are the same, at every point.
-/

noncomputable section

namespace Published2.Links.HermitianModel

open Hyperbolic.UpperHalfSpace (toOther)

/-- **The two Hermitian matrices of a point agree**: the matrix `Canon.UpperHalfSpace3.toHermitian`
of the proofs is the official `Published2.HermitianModel.toHermitian` of the point with the same
coordinates, at every point of the upper half-space. -/
theorem toHermitian_toOther (p : Hyperbolic.UpperHalfSpace) :
    (toOther p).toHermitian = Published2.HermitianModel.toHermitian p := by
  simp [Canon.UpperHalfSpace3.toHermitian, Published2.HermitianModel.toHermitian, Complex.mul_conj]

end Published2.Links.HermitianModel

end
