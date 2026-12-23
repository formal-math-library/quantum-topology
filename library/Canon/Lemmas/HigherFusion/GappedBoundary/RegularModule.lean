import Canon.Lemmas.TensorCat.Dual.Evaluation

/-!
# A finite tensor category as a module over itself

A finite tensor category `C` acts on itself from either side, and with vector spaces acting on
the other side it is a 1-morphism between `C` and the unit `Vect` of the 3-category of finite
tensor categories.

* `HigherFusion.regularFromVect C`: the regular right module, a 1-morphism from `Vect` to `C`.
* `HigherFusion.regularToVect C`: the regular left module, a 1-morphism from `C` to `Vect`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The regular right module of a finite tensor category `C`, with vector spaces acting on the
left: the category `C` as a 1-morphism from `Vect` to `C`. -/
noncomputable def regularFromVect : FinBimodCat k (FinTensorCat.vect k) C :=
  letI : MonoidalLeftAction (FGModuleCat.{w} k) C.carrier :=
    vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring C.vectTensoringUnit
      C.vectTensoringUnit_naturality
  { carrier := C.carrier
    leftAction := vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
      C.vectTensoringUnit C.vectTensoringUnit_naturality
    rightAction := (inferInstance : MonoidalRightAction C.carrier C.carrier)
    bimodule := vectBimoduleCategoryLeft
      (isRightExactBilinear_vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality)
      (fun a => C.tensor_bilinear.2 a)
    isFiniteAbelian := C.isFiniteAbelian
    leftAction_bilinear :=
      isRightExactBilinear_vectLeftActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality
    rightAction_bilinear := ⟨C.tensor_bilinear.2, C.tensor_bilinear.1⟩ }

/-- The regular left module of a finite tensor category `C`, with vector spaces acting on the
right: the category `C` as a 1-morphism from `C` to `Vect`. -/
noncomputable def regularToVect : FinBimodCat k C (FinTensorCat.vect k) :=
  letI : MonoidalRightAction (FGModuleCat.{w} k) C.carrier :=
    vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring C.vectTensoringUnit
      C.vectTensoringUnit_naturality
  { carrier := C.carrier
    leftAction := (inferInstance : MonoidalLeftAction C.carrier C.carrier)
    rightAction := vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
      C.vectTensoringUnit C.vectTensoringUnit_naturality
    bimodule := vectBimoduleCategoryRight
      (fun a => C.tensor_bilinear.1 a)
      (isRightExactBilinear_vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality)
    isFiniteAbelian := C.isFiniteAbelian
    leftAction_bilinear := C.tensor_bilinear
    rightAction_bilinear :=
      isRightExactBilinear_vectRightActionOfTensoring C.isRightExactBilinear_vectTensoring
        C.vectTensoringUnit C.vectTensoringUnit_naturality }

/-- The regular modules are semisimple when the tensor category is. -/
theorem isSemisimple_regular [h : IsSemisimple C.carrier] :
    IsSemisimple (regularFromVect C).carrier ∧ IsSemisimple (regularToVect C).carrier :=
  ⟨h, h⟩

end HigherFusion
