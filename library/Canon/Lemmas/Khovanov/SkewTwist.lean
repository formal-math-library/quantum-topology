/-
The sign twist between commutative and skew-commutative cubes.
-/
import Canon.Khovanov.CommutativeCube
import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.CubeSign

/-!
# The sign twist of a cube

On a linearly ordered index set, multiplying the structure maps of a cube over a preadditive
category by the signs `KhovanovB.cubeSign` turns commuting squares into anticommuting ones and
back: commutative cubes and skew-commutative cubes correspond bijectively.

## Main definitions

* `KhovanovB.CommutativeCube.toSkew`, `KhovanovB.SkewCube.toCommutative`: the sign twists.
* `KhovanovB.CommutativeCube.equivSkew`: the bijection between commutative and skew cubes.
-/

namespace KhovanovB

universe u v w

open CategoryTheory

variable {I : Type u} [LinearOrder I]

variable {B : Type v} [Category.{w} B] [Preadditive B]

/-- The skew cube of a commutative cube over a preadditive category, on a linearly ordered index
set: the same objects, and the structure map at `(L, a)` multiplied by the sign `cubeSign L a`. -/
def CommutativeCube.toSkew (V : CommutativeCube I B) : SkewCube I B where
  obj := V.obj
  map L a ha := cubeSign L a • V.map L a ha
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    have h1 : (cubeSign L a • V.map L a ha) ≫ (cubeSign (insert a L) b • V.map (insert a L) b hab) =
        (cubeSign L a * cubeSign (insert a L) b) • (V.map L a ha ≫ V.map (insert a L) b hab) := by
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    have h2 : (cubeSign L b • V.map L b hb) ≫ (cubeSign (insert b L) a • V.map (insert b L) a hba) ≫
        eqToHom (congrArg V.obj (Finset.insert_comm a b L)) =
        (cubeSign L b * cubeSign (insert b L) a) • (V.map L b hb ≫ V.map (insert b L) a hba ≫
          eqToHom (congrArg V.obj (Finset.insert_comm a b L))) := by
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    rw [h1, h2, ← V.comm L a b ha hb hab hba, ← add_smul, cubeSign_mul_insert L hne ha hb,
      neg_add_cancel, zero_smul]

/-- The commutative cube of a skew cube over a preadditive category, on a linearly ordered index
set: the same objects, and the structure map at `(L, a)` multiplied by the sign `cubeSign L a`. -/
def SkewCube.toCommutative (W : SkewCube I B) : CommutativeCube I B where
  obj := W.obj
  map L a ha := cubeSign L a • W.map L a ha
  comm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    have h := eq_neg_of_add_eq_zero_left (W.anticomm L a b ha hb hab hba)
    have h1 : (cubeSign L a • W.map L a ha) ≫ (cubeSign (insert a L) b • W.map (insert a L) b hab) =
        (cubeSign L a * cubeSign (insert a L) b) • (W.map L a ha ≫ W.map (insert a L) b hab) := by
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    have h2 : (cubeSign L b • W.map L b hb) ≫ (cubeSign (insert b L) a • W.map (insert b L) a hba) ≫
        eqToHom (congrArg W.obj (Finset.insert_comm a b L)) =
        (cubeSign L b * cubeSign (insert b L) a) • (W.map L b hb ≫ W.map (insert b L) a hba ≫
          eqToHom (congrArg W.obj (Finset.insert_comm a b L))) := by
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    rw [h1, h2, h, cubeSign_mul_insert L hne ha hb, neg_smul, smul_neg, neg_neg]

/-- The commutative cube of the skew cube of a commutative cube `V` is `V` again. -/
theorem CommutativeCube.toCommutative_toSkew (V : CommutativeCube I B) :
    V.toSkew.toCommutative = V := by
  obtain ⟨obj, map, comm⟩ := V
  have h : ∀ L a ha, cubeSign L a • cubeSign L a • map L a ha = map L a ha := fun L a ha => by
    rw [smul_smul, cubeSign_mul_self, one_smul]
  simp only [toSkew, SkewCube.toCommutative]
  congr 1
  funext L a ha
  exact h L a ha

/-- The skew cube of the commutative cube of a skew cube `W` is `W` again. -/
theorem SkewCube.toSkew_toCommutative (W : SkewCube I B) : W.toCommutative.toSkew = W := by
  obtain ⟨obj, map, anticomm⟩ := W
  have h : ∀ L a ha, cubeSign L a • cubeSign L a • map L a ha = map L a ha := fun L a ha => by
    rw [smul_smul, cubeSign_mul_self, one_smul]
  simp only [toCommutative, CommutativeCube.toSkew]
  congr 1
  funext L a ha
  exact h L a ha

/-- Over a preadditive category and a linearly ordered index set, commutative cubes and
skew-commutative cubes correspond bijectively, by multiplying the structure maps by the signs
`cubeSign`. -/
def CommutativeCube.equivSkew : CommutativeCube I B ≃ SkewCube I B where
  toFun := CommutativeCube.toSkew
  invFun := SkewCube.toCommutative
  left_inv := CommutativeCube.toCommutative_toSkew
  right_inv := SkewCube.toSkew_toCommutative

end KhovanovB
