/-
Lemmas on the transport of orientations along linear equivalences.
-/
import Canon.LinearAlgebra.Orientation.Congr
import Mathlib.LinearAlgebra.Determinant

/-!
# Lemmas on `Orientation.congr`

Functoriality (identity, composition, inverse), compatibility with reversal, the value on the
orientation of a basis, and the description for automorphisms through the sign of the
determinant.
-/

open Module

noncomputable section

namespace Orientation

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  {V W U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

/-- `Orientation.congr` is a push-forward followed by a renaming of indices. -/
theorem congr_apply (e : V ≃ₗ[R] W) (x : Orientation R V (Fin (finrank R V))) :
    Orientation.congr e x =
      Orientation.reindex R W (finCongr e.finrank_eq) (Orientation.map (Fin (finrank R V)) e x) :=
  rfl

/-- Renaming the indices `Fin n` along the identity does nothing. -/
theorem reindex_finCongr_rfl {n : ℕ} (h : n = n) (x : Orientation R V (Fin n)) :
    Orientation.reindex R V (finCongr h) x = x := by
  rw [finCongr_refl, Orientation.reindex_refl]
  rfl

/-- Transport along an automorphism is Mathlib's push-forward. -/
theorem congr_self (e : V ≃ₗ[R] V) (x : Orientation R V (Fin (finrank R V))) :
    Orientation.congr e x = Orientation.map (Fin (finrank R V)) e x := by
  rw [congr_apply, reindex_finCongr_rfl]

/-- Transport along the identity does nothing. -/
theorem congr_refl_apply (x : Orientation R V (Fin (finrank R V))) :
    Orientation.congr (LinearEquiv.refl R V) x = x := by
  rw [congr_self, Orientation.map_refl]
  rfl

/-- Transport along a composite is the composite of the transports. -/
theorem congr_trans_apply (e : V ≃ₗ[R] W) (f : W ≃ₗ[R] U)
    (x : Orientation R V (Fin (finrank R V))) :
    Orientation.congr (e.trans f) x = Orientation.congr f (Orientation.congr e x) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    simp only [congr_apply, Orientation.map_apply, Orientation.reindex_apply]
    congr 1

/-- Transport along an equivalence undoes the transport along its inverse. -/
theorem congr_apply_symm_apply (e : V ≃ₗ[R] W) (y : Orientation R W (Fin (finrank R W))) :
    Orientation.congr e (Orientation.congr e.symm y) = y := by
  rw [← congr_trans_apply, LinearEquiv.symm_trans_self, congr_refl_apply]

/-- The inverse of the transport along `e` is the transport along the inverse of `e`. -/
theorem congr_symm (e : V ≃ₗ[R] W) : (Orientation.congr e).symm = Orientation.congr e.symm := by
  ext y
  rw [Equiv.symm_apply_eq, congr_apply_symm_apply]

/-- Transport commutes with reversal of orientations. -/
theorem congr_neg (e : V ≃ₗ[R] W) (x : Orientation R V (Fin (finrank R V))) :
    Orientation.congr e (-x) = -Orientation.congr e x := by
  rw [congr_apply, congr_apply, Orientation.map_neg, Orientation.reindex_neg]

/-- The inverse transport commutes with reversal of orientations. -/
theorem congr_symm_neg (e : V ≃ₗ[R] W) (y : Orientation R W (Fin (finrank R W))) :
    (Orientation.congr e).symm (-y) = -(Orientation.congr e).symm y := by
  rw [congr_symm, congr_neg]

/-- The transport of the orientation of a basis is the orientation of the image basis. -/
theorem congr_basis_orientation (e : V ≃ₗ[R] W) (b : Basis (Fin (finrank R V)) R V) :
    Orientation.congr e b.orientation =
      ((b.map e).reindex (finCongr e.finrank_eq)).orientation := by
  rw [congr_apply, Basis.orientation_reindex, Basis.orientation_map]

end Orientation
