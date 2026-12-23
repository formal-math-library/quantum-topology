import Canon.Lemmas.Links3.Proofs.Category.FrobeniusSchurExponent
import Canon.Published3.TensorCat.Rotation

/-!
# Rotation of morphisms from the unit

The rotation with which the proofs on Frobenius–Schur indicators carry the first tensor factor of a
morphism `𝟙 ⟶ V ⊗ W` to the last place is the official one, for every pivotal category.

## Main results

* `Published3.Links.Rotation.rotateHom_eq_rotateHom`
* `Published3.Links.Rotation.rotateHomLinear_eq_rotateHomLinear`
* `Published3.Links.Rotation.fsEndo_comp_eq_tensorPowerRotation`
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.Rotation

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **Rotations agree.** The two rotations of a morphism `𝟙 ⟶ V ⊗ W` are equal. -/
theorem rotateHom_eq_rotateHom {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateHom f = Published3.rotateHom f :=
  FSExponent.rotateHom_eq f

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The two rotations of the morphisms `𝟙 ⟶ V ⊗ W` are equal as linear maps. -/
theorem rotateHomLinear_eq_rotateHomLinear (V W : C) :
    letI := PivotalCategoryB.toOther C
    Canon.rotateHomLinear k V W = Published3.rotateHomLinear k V W :=
  LinearMap.ext FSExponent.rotateHom_eq

/-- **Rotations of tensor powers agree.** Both tensor powers of `V` are bracketed to the right and
end in the unit object. Along the identity of each factor the two operators that move the first
factor to the last place are equal. -/
theorem fsEndo_comp_eq_tensorPowerRotation (V : C) (n : ℕ) (f : 𝟙_ C ⟶ Canon.tensorPow V n) :
    letI := PivotalCategoryB.toOther C
    Canon.fsEndo k V n f ≫ (FSExponent.tensorPowIso V n).hom =
      tensorPowerRotation k V n (f ≫ (FSExponent.tensorPowIso V n).hom) :=
  FSExponent.fsEndo_comp k V n f

end Published3.Links.Rotation
