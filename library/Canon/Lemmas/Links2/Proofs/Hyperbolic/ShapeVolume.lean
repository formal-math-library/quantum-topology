/-
The signed volume of an ideal tetrahedron of given shape and the official Bloch–Wigner function.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume

/-!
# The signed volume of a shape

The proofs attach to a complex number `z` the signed hyperbolic volume of the ideal tetrahedron with
the vertices `∞, 0, 1, z`.  It is the official Bloch–Wigner dilogarithm of `z`.
-/

namespace Published2.Links.BlochWigner

/-- **Signed volumes of ideal tetrahedra**: the volume that the proofs attach to a shape `z` is the
official Bloch–Wigner dilogarithm at `z`, for every complex number `z`. -/
theorem shapeVolume_eq (z : ℂ) :
    Canon.IdealTetrahedron.shapeVolume z = Published2.IdealTetrahedron.blochWigner z := by
  rw [← blochWigner_eq]
  rcases eq_or_ne z.im 0 with h | h
  · rw [Canon.IdealTetrahedron.shapeVolume_eq_zero h, Canon.IdealTetrahedron.blochWigner_eq_zero h]
  · exact Canon.IdealTetrahedron.shapeVolume_eq_blochWigner (fun e => h (by rw [e]; rfl))
      fun e => h (by rw [e]; rfl)

end Published2.Links.BlochWigner
