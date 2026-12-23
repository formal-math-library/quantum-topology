/-
The isometry that matches two truncated tetrahedra with the same dihedral angles.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals

/-!
# Matching two truncated tetrahedra with the same angles

Two truncated tetrahedra with the same angles have unit normals with the same pairings, so the
linear map matching the two dual bases preserves the pairing.  It sends one axis to the other, so
it preserves the future sheet and induces a bijection of hyperbolic space that keeps the pairings
of points and carries one tetrahedron onto the other.

## Main definitions

* `UpperHalfSpace.TruncatedTetrahedron.transfer`: the linear map.
* `UpperHalfSpace.TruncatedTetrahedron.transferEquiv`: the bijection of hyperbolic space.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.transfer_pairing`
* `UpperHalfSpace.TruncatedTetrahedron.toMinkowski_transferEquiv`
* `UpperHalfSpace.TruncatedTetrahedron.mem_toSet_transferEquiv`
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

variable (T T' : TruncatedTetrahedron)

/-- The linear map from the dual basis of `T` to that of `T'`. -/
def transfer (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ s, minkowskiPairing y (T.unitNormal s) • T'.dualVertex s

/-- The transfer carries the pairings with the unit normals over. -/
theorem transfer_unitNormal (y : Fin 4 → ℝ) (i : Fin 4) :
    minkowskiPairing (T.transfer T' y) (T'.unitNormal i) =
      minkowskiPairing y (T.unitNormal i) := by
  simp [transfer, minkowskiPairing_sum_left, minkowskiPairing_smul_left,
    minkowskiPairing_dualVertex_unitNormal]

/-- Transferring back gives the vector. -/
theorem transfer_transfer (y : Fin 4 → ℝ) : T'.transfer T (T.transfer T' y) = y := by
  conv_rhs => rw [← T.sum_pairing_smul_dualVertex y]
  simp only [transfer]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← transfer, transfer_unitNormal]

variable {T T'} (h : T.angles = T'.angles)
include h

/-- The two tetrahedra have scaled vertices with equal pairings. -/
theorem minkowskiPairing_dualVertex_congr (t s : Fin 4) :
    minkowskiPairing (T.dualVertex t) (T.dualVertex s) =
      minkowskiPairing (T'.dualVertex t) (T'.dualVertex s) := by
  rw [minkowskiPairing_dualVertex, minkowskiPairing_dualVertex, h]

/-- The transfer carries the pairings with the scaled vertices over. -/
theorem transfer_dualVertex (y : Fin 4 → ℝ) (s : Fin 4) :
    minkowskiPairing (T.transfer T' y) (T'.dualVertex s) =
      minkowskiPairing y (T.dualVertex s) := by
  rw [T.minkowskiPairing_eq_sum y]
  simp only [transfer, minkowskiPairing_sum_left, minkowskiPairing_smul_left,
    minkowskiPairing_dualVertex_congr h]

/-- The transfer preserves the pairing. -/
theorem transfer_pairing (y z : Fin 4 → ℝ) :
    minkowskiPairing (T.transfer T' y) (T.transfer T' z) = minkowskiPairing y z := by
  rw [T.minkowskiPairing_eq_sum y z]
  simp only [transfer, minkowskiPairing_sum_left, minkowskiPairing_smul_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← transfer, minkowskiPairing_comm (T'.dualVertex s), transfer_dualVertex h,
    minkowskiPairing_comm z]

/-- The transfer carries one axis to the other. -/
theorem axis_transfer (y : Fin 4 → ℝ) :
    minkowskiPairing T'.axis (T.transfer T' y) = minkowskiPairing T.axis y := by
  simp only [axis, minkowskiPairing_sum_left, minkowskiPairing_smul_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [minkowskiPairing_comm (T'.dualVertex t) (T.transfer T' y), transfer_dualVertex h,
    minkowskiPairing_comm y, minkowskiPairing_dualVertex_congr h]

/-- The transfer preserves the future sheet. -/
theorem transfer_toMinkowski (p : UpperHalfSpace) :
    minkowskiPairing (T.transfer T' (toMinkowski p)) (T.transfer T' (toMinkowski p)) = 1 ∧
      0 < T.transfer T' (toMinkowski p) 0 := by
  have h1 : minkowskiPairing (T.transfer T' (toMinkowski p))
      (T.transfer T' (toMinkowski p)) = 1 := by
    rw [transfer_pairing h, toMinkowski_self]
  refine ⟨h1, (minkowskiPairing_pos_iff T'.axis_self_pos (h1.symm ▸ one_pos) T'.axis_zero_pos).1 ?_⟩
  rw [axis_transfer h]
  exact (minkowskiPairing_pos_iff T.axis_self_pos
    ((toMinkowski_self p).symm ▸ one_pos) T.axis_zero_pos).2
    (toMinkowski_zero_pos p)

/-- The isometry of hyperbolic space matching two tetrahedra with the same angles. -/
def transferEquiv : UpperHalfSpace ≃ UpperHalfSpace where
  toFun p := (exists_toMinkowski_eq (transfer_toMinkowski h p).1
    (transfer_toMinkowski h p).2).choose
  invFun p := (exists_toMinkowski_eq (transfer_toMinkowski h.symm p).1
    (transfer_toMinkowski h.symm p).2).choose
  left_inv p := toMinkowski_injective (by
    rw [Exists.choose_spec (p := fun q => toMinkowski q = _),
      Exists.choose_spec (p := fun q => toMinkowski q = _), transfer_transfer])
  right_inv p := toMinkowski_injective (by
    rw [Exists.choose_spec (p := fun q => toMinkowski q = _),
      Exists.choose_spec (p := fun q => toMinkowski q = _), transfer_transfer])

/-- The bijection of the half-space is induced by the transfer. -/
theorem toMinkowski_transferEquiv (p : UpperHalfSpace) :
    toMinkowski (transferEquiv h p) = T.transfer T' (toMinkowski p) :=
  (exists_toMinkowski_eq (transfer_toMinkowski h p).1 (transfer_toMinkowski h p).2).choose_spec

/-- The bijection carries one tetrahedron onto the other. -/
theorem mem_toSet_transferEquiv (p : UpperHalfSpace) :
    transferEquiv h p ∈ T'.toSet ↔ p ∈ T.toSet := by
  simp only [toSet_eq, Set.mem_ofPred_eq, toMinkowski_transferEquiv h, transfer_unitNormal,
    transfer_dualVertex h]

end UpperHalfSpace.TruncatedTetrahedron
