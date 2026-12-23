/-
A truncated tetrahedron is determined by its dihedral angles.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Transfer

/-!
# Uniqueness of the truncated tetrahedron with given dihedral angles

The bijection of hyperbolic space that matches two truncated tetrahedra with the same angles is an
isometry.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.isIsometric_of_angles_eq`.
-/

namespace UpperHalfSpace.TruncatedTetrahedron

/-- **A truncated tetrahedron is determined up to isometry by its dihedral angles.** -/
theorem isIsometric_of_angles_eq {T T' : TruncatedTetrahedron} (h : T.angles = T'.angles) :
    T.IsIsometric T' := by
  refine ⟨transferEquiv h, fun p q => ?_, ?_⟩
  · rw [toMinkowski_transferEquiv h, toMinkowski_transferEquiv h, transfer_pairing h]
  · ext q
    rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, ← mem_toSet_transferEquiv h,
      Equiv.apply_symm_apply]

end UpperHalfSpace.TruncatedTetrahedron
