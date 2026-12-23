import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HermitianMean
import Canon.Published2.HermitianModel

/-!
# The point of a positive definite Hermitian matrix

The proofs attach a point of their upper half-space to every complex matrix of size two, with a
default value for the matrices that are not positive definite
(`Canon.UpperHalfSpace3.ofHermitian`). The official Hermitian model of hyperbolic 3-space attaches a
point to the positive definite Hermitian matrices (`Published2.HermitianModel.ofHermitian`). On
these matrices the two points have the same coordinates.
-/

noncomputable section

namespace Published2.Links.HermitianPoint

open scoped ComplexOrder
open Hyperbolic.UpperHalfSpace (toOther)

/-- **The two points of a positive definite Hermitian matrix agree**: they are the same under the
identity of the coordinates of the two upper half-spaces. -/
theorem toOther_ofHermitian (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.PosDef) :
    toOther (Published2.HermitianModel.ofHermitian H hH) = Canon.UpperHalfSpace3.ofHermitian H := by
  obtain ⟨h1, -, -, hd, -⟩ := Canon.UpperHalfSpace3.re_pos_of_posDef hH
  rw [Canon.UpperHalfSpace3.ofHermitian, dif_pos (div_pos (Real.sqrt_pos.2 hd) h1)]
  rfl

end Published2.Links.HermitianPoint
