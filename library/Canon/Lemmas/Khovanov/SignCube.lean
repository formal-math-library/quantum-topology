/-
The sign cube at an object of a preadditive category.
-/
import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.CubeSign

/-!
# The sign cube at an object

On a linearly ordered index set, the cube with one object `X` at every vertex and the identity of
`X`, multiplied by the sign `KhovanovB.cubeSign L a`, on the edge from `L` to `La` is a skew
cube.  For the unit object of a monoidal category it plays the part of the cube of orientation
lines: tensoring a commutative cube with it multiplies the structure maps by the signs.
-/

namespace KhovanovB

universe u v w

open CategoryTheory

variable {B : Type v} [Category.{w} B] [Preadditive B]

/-- The sign cube at an object `X` on a linearly ordered index set: `X` at every vertex, and on
the edge from `L` to `La` the identity of `X` multiplied by the sign `cubeSign L a`, which is
`-1` to the number of elements of `L` below `a`. -/
def SkewCube.sign (I : Type u) [LinearOrder I] (X : B) : SkewCube I B where
  obj _ := X
  map L a _ := cubeSign L a • 𝟙 X
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    simp only [eqToHom_refl, Category.comp_id, Preadditive.comp_zsmul, smul_smul]
    rw [← add_smul, mul_comm, mul_comm (cubeSign (insert b L) a),
      cubeSign_mul_insert L hne ha hb, neg_add_cancel, zero_smul]

end KhovanovB
