/-
Duals of objects of symmetric monoidal bicategories with an adjointable coevaluation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Duals with an adjointable coevaluation

* `HandleCalculus.DualIf C A`: the object `A` of `C` has a dual with one invertible snake whose
  coevaluation satisfies one triangle identity with a 1-cell back into the unit.

This is the part of full dualizability that the semisimplicity of the algebras of a restriction
of a once-extended theory needs.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w v u

namespace HandleCalculus

/-- The object `A` has an object `A'`, a coevaluation with a 1-cell `R` back and two 2-cells that
satisfy one triangle identity, and an evaluation that makes one snake isomorphic to the identity.
-/
def DualIf (C : SymMonBicat.{w, v, u}) (A : C.carrier) : Prop :=
  ∃ (A' : C.carrier) (coev : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj A A')
    (ev : C.monoidal.tensorObj A' A ⟶ C.monoidal.tensorUnit.unit)
    (R : C.monoidal.tensorObj A A' ⟶ C.monoidal.tensorUnit.unit)
    (η : 𝟙 C.monoidal.tensorUnit.unit ⟶ coev ≫ R) (ε : R ≫ coev ⟶ 𝟙 _),
    leftZigzag η ε = (λ_ coev).hom ≫ (ρ_ coev).inv ∧
      Nonempty (C.monoidal.tensorHom coev (𝟙 A) ≫ C.monoidal.assocApp A A' A ≫
        C.monoidal.tensorHom (𝟙 A) ev ≫ C.monoidal.tensorUnit.rApp A ≅
          C.monoidal.tensorUnit.lApp A)

end HandleCalculus
