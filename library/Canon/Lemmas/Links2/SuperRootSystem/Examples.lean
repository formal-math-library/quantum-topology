/-
Roots of osp(2|2) and G(3) in coordinates.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Roots of `osp(2|2)` and `G(3)` in coordinates

For use in examples.

## Main definitions

* `Published2.SuperRootSystem.planeForm`, `Published2.SuperRootSystem.planeRoots`: the form and the
  roots of `osp(2|2)`.
* `Published2.SuperRootSystem.spaceForm`, `Published2.SuperRootSystem.spaceRoots`: the form and the
  roots of `G(3)`.
* `Published2.SuperRootSystem.spaceVector`: three short roots of `G₂` with sum zero.
-/

namespace Published2.SuperRootSystem

/-- The form on the vectors `x ε + y δ`, with `(ε, ε) = 1` and `(δ, δ) = -1`. -/
def planeForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' !![1, 0; 0, -1]

/-- The roots of `osp(2|2)`: the even ones `±2δ` and the odd ones `±ε ± δ`. -/
def planeRoots (i : ZMod 2) : Set (Fin 2 → ℚ) :=
  if i = 0 then {![0, 2], ![0, -2]} else {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}

theorem planeForm_apply (x y : Fin 2 → ℚ) : planeForm x y = x 0 * y 0 - x 1 * y 1 := by
  simp [planeForm, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

/-- The form on the vectors `x ε_1 + y ε_2 + z δ` for `G(3)`. -/
def spaceForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' !![-2, 1, 0; 1, -2, 0; 0, 0, 2]

/-- The vectors `ε_1`, `ε_2` and `ε_3 = -ε_1 - ε_2`. -/
def spaceVector : Fin 3 → Fin 3 → ℚ :=
  ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 0]]

/-- The roots of `G(3)` in the coordinates of `ε_1`, `ε_2`, `δ`. -/
def spaceRoots (i : ZMod 2) : Set (Fin 3 → ℚ) :=
  if i = 0 then
    {![1, -1, 0], ![2, 1, 0], ![-1, 1, 0], ![1, 2, 0], ![-2, -1, 0], ![-1, -2, 0], ![1, 0, 0],
      ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![-1, -1, 0], ![1, 1, 0], ![0, 0, 2], ![0, 0, -2]}
  else
    {![0, 0, 1], ![0, 0, -1], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1], ![0, 1, 1],
      ![0, 1, -1], ![0, -1, 1], ![0, -1, -1], ![-1, -1, 1], ![-1, -1, -1], ![1, 1, 1], ![1, 1, -1]}

theorem spaceForm_apply (x y : Fin 3 → ℚ) :
    spaceForm x y = -2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 - 2 * x 1 * y 1 + 2 * x 2 * y 2 := by
  simp [spaceForm, Matrix.toBilin'_apply, Fin.sum_univ_three]
  ring

end Published2.SuperRootSystem
