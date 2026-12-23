/-
Invariant vector fields of the coordinate tangent vectors of the Heisenberg group.
-/
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Lemmas.GroupScheme.HeisenbergTangent

/-!
# Invariant vector fields on the Heisenberg group

The Heisenberg group has the coordinates `x, y, z` with `Δ z = z ⊗ 1 + 1 ⊗ z + x ⊗ y`, that is
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`.  Its coordinate tangent vectors at
the unit are `∂_x, ∂_y, ∂_z`.  The right-invariant fields are `∂_x + y ∂_z`, `∂_y`, `∂_z` and the
left-invariant fields are `∂_x`, `∂_y + x ∂_z`, `∂_z`: the two fields of `∂_x`, and those of
`∂_y`, differ on `z`.

* `HeisenbergGroup.rightInvariantField_tangent_X`, `leftInvariantField_tangent_X`: the values of
  the six fields on the three coordinates.
* `HeisenbergGroup.coordForm R j`: the linear form on the Lie algebra that evaluates a tangent
  vector on the `j`-th coordinate.
-/

universe u

open HopfAlgebra

namespace HeisenbergGroup

variable (R : Type u) [CommRing R]

/-- The right-invariant field of the `i`-th coordinate tangent vector, on the coordinates:
`∂_x ↦ (1, 0, y)`, `∂_y ↦ (0, 1, 0)`, `∂_z ↦ (0, 0, 1)`. -/
theorem rightInvariantField_tangent_X (i j : Fin 3) :
    rightInvariantField (grp R) (tangent R i) (X R j) =
      ((if i = j then 1 else 0) + if i = 0 ∧ j = 2 then X R 1 else 0 :
        CoordRing R) := by
  show rightField (derivAt R i) (X R j) = _
  fin_cases j
  · exact (rightField_derivAt_X_zero R i).trans (by simp)
  · exact (rightField_derivAt_X_one R i).trans (by simp)
  · exact (rightField_derivAt_X_two R i).trans (by simp)

/-- The left-invariant field of the `i`-th coordinate tangent vector, on the coordinates:
`∂_x ↦ (1, 0, 0)`, `∂_y ↦ (0, 1, x)`, `∂_z ↦ (0, 0, 1)`. -/
theorem leftInvariantField_tangent_X (i j : Fin 3) :
    leftInvariantField (grp R) (tangent R i) (X R j) =
      ((if i = j then 1 else 0) + if i = 1 ∧ j = 2 then X R 0 else 0 :
        CoordRing R) := by
  show leftField (derivAt R i) (X R j) = _
  fin_cases j
  · exact (leftField_derivAt_X_zero R i).trans (by simp)
  · exact (leftField_derivAt_X_one R i).trans (by simp)
  · exact (leftField_derivAt_X_two R i).trans (by simp)

/-- The linear form on the Lie algebra of the Heisenberg group that evaluates a tangent vector on
the `j`-th coordinate function. -/
noncomputable def coordForm (j : Fin 3) : Module.Dual R (TangentLieAlgebra R (grp R)) :=
  LinearMap.applyₗ (X R j) ∘ₗ TangentLieAlgebra.toDual R (grp R)

/-- The coordinate forms are dual to the coordinate tangent vectors. -/
theorem coordForm_tangent (i j : Fin 3) :
    coordForm R j (tangent R i) = if i = j then 1 else 0 :=
  derivAt_X R i j

end HeisenbergGroup
