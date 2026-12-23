/-
The Lie algebra of the rotations of space with its maximal torus.
-/
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The Lie algebra of the rotations of space

The vectors of space with the cross product are the Lie algebra of the group of rotations. The
vectors on the vertical axis are the Lie algebra of a maximal torus, the rotations about this axis.

## Main definitions

* `Published2.RootPlane.Rotations`: the Lie algebra.
* `Published2.RootPlane.axis`: the vertical axis, the Lie algebra of a maximal torus.
* `Published2.RootPlane.axisSpace`, `Published2.RootPlane.plane`: the axis and the horizontal plane
  as subspaces on which the axis acts.
-/

open Matrix

namespace Published2.RootPlane

/-- The vectors of space, as the Lie algebra of the group of rotations. -/
def Rotations : Type := Fin 3 → ℝ

/-- The bracket is the cross product. -/
instance : LieRing Rotations := Cross.lieRing

/-- Vectors of space can be multiplied by numbers. -/
instance : Module ℝ Rotations := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

/-- The cross product is linear in the second vector. -/
instance : LieAlgebra ℝ Rotations where
  lie_smul t x y := (crossProduct (R := ℝ) x).map_smul t y

/-- The bracket is the cross product. -/
theorem lie_eq (x y : Rotations) : (⁅x, y⁆ : Rotations) =
    ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] :=
  cross_apply (R := ℝ) x y

/-- The vectors on the vertical axis: the rotations about this axis, a maximal torus. -/
def axis : LieSubalgebra ℝ Rotations where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨(congrArg₂ (· + ·) hx.1 hy.1).trans (add_zero 0),
    (congrArg₂ (· + ·) hx.2 hy.2).trans (add_zero 0)⟩
  smul_mem' c x hx := ⟨(congrArg (c * ·) hx.1).trans (mul_zero c),
    (congrArg (c * ·) hx.2).trans (mul_zero c)⟩
  lie_mem' {x y} hx hy := by
    rw [lie_eq]
    exact ⟨by simp [hx.2, hy.2], by simp [hx.1, hy.1]⟩

/-- The axis, as a subspace on which the axis acts. -/
def axisSpace : LieSubmodule ℝ axis Rotations where
  toSubmodule := axis.toSubmodule
  lie_mem {x _} hy := axis.lie_mem x.2 hy

/-- The horizontal plane, as a subspace on which the axis acts. -/
def plane : LieSubmodule ℝ axis Rotations where
  carrier := {x | x 2 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
  smul_mem' c x hx := (congrArg (c * ·) hx).trans (mul_zero c)
  lie_mem {x y} hy := by
    change ⁅(x : Rotations), y⁆ 2 = 0
    rw [lie_eq]
    simp [x.2.1, x.2.2]

/-- The unit vector on the axis. -/
def axisVector : axis := ⟨![0, 0, 1], rfl, rfl⟩

/-- The unit vector on the axis turns horizontal vectors by a right angle. -/
theorem lie_axisVector (y : Rotations) :
    (⁅axisVector, y⁆ : Rotations) = ![-y 1, y 0, 0] := by
  change (⁅(axisVector : Rotations), y⁆ : Rotations) = _
  rw [lie_eq]
  simp [axisVector]
  rfl

end Published2.RootPlane
