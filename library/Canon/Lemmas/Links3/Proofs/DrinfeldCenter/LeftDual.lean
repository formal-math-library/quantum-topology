import Canon.Other.Proofs.Category.Center.Rigid
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# Left duals in the Drinfeld centre

`Canon.DrinfeldCenter C` and `TensorCat.DrinfeldCenter C` are both Mathlib's `Center C`, with the
same tensor product.  Both make the centre of a rigid category rigid, but find the half-braiding of
a left dual in different ways.  It is the same half-braiding, because only one makes the
coevaluation of `C` a morphism of the centre.

## Main results

* `leftDualObj_eq`: the two left duals of an object of the centre are equal.
* `leftDualCoev_eq`, `leftDualEv_eq`: so are the two coevaluations and the two evaluations.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing

namespace Published3.Links.CenterLeftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism `e : B ⊗ U ≅ U ⊗ B` for which the coevaluation of a pairing of `B` with `A`
commutes with `U` has as its inverse the morphism `m : A ⊗ U ⟶ U ⊗ A` bent to the left. -/
theorem inv_eq_rotateLeft {A B U : C} [ExactPairing B A] {m : A ⊗ U ⟶ U ⊗ A} {e : B ⊗ U ≅ U ⊗ B}
    (h : η_ B A ▷ U ≫ (α_ B A U).hom ≫ B ◁ m ≫ (α_ B U A).inv ≫ e.hom ▷ A ≫ (α_ U B A).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ B A) : e.inv = rotateLeft A B m := by
  refine eq_rotateLeft A B _ _ ?_
  rw [← cancel_mono (e.hom ▷ A), ← cancel_mono (α_ U B A).hom]
  simp [h, ← comp_whiskerRight]

/-- Two half-braidings with the same isomorphisms are equal. -/
theorem halfBraiding_ext {B : C} {b b' : HalfBraiding B} (h : ∀ U, (b.β U).inv = (b'.β U).inv) :
    b = b' := by
  cases b
  cases b'
  congr 1
  exact funext fun U => Iso.symm_bijective.injective (Iso.ext (h U))

variable [RigidCategory C]

/-- The left dual `Canon.DrinfeldCenter.leftDualObj X` of an object `X` of the Drinfeld centre is
the left dual `ᘁX` for the rigid structure `TensorCat.DrinfeldCenter.instRigidCategory`: it has the
same underlying object and the same half-braiding. -/
theorem leftDualObj_eq (X : TensorCat.DrinfeldCenter C) :
    (Canon.DrinfeldCenter.leftDualObj (C := C) X : TensorCat.DrinfeldCenter C) = (ᘁX) := by
  refine congrArg (Sigma.mk (ᘁ(Sigma.fst X : C) : C)) (halfBraiding_ext fun U => ?_)
  refine (inv_eq_rotateLeft ((Canon.DrinfeldCenter.leftDualCoev (C := C) X).comm U)).trans ?_
  exact (rotateLeft_eq _ _ _)

/-- The coevaluation `Canon.DrinfeldCenter.leftDualCoev X` of the left dual of an object `X` of the
Drinfeld centre is the coevaluation of the pairing of `ᘁX` with `X`, once the two left duals are
identified. -/
theorem leftDualCoev_eq (X : TensorCat.DrinfeldCenter C) :
    (Canon.DrinfeldCenter.leftDualCoev (C := C) X : 𝟙_ (TensorCat.DrinfeldCenter C) ⟶
        (Canon.DrinfeldCenter.leftDualObj (C := C) X : TensorCat.DrinfeldCenter C) ⊗ X) ≫
      eqToHom (congrArg (· ⊗ X) (leftDualObj_eq X)) = η_ (ᘁX) X := by
  refine TensorCat.DrinfeldCenter.hom_ext
    (((TensorCat.DrinfeldCenter.forget C).map_comp _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (eqToHom_map (TensorCat.DrinfeldCenter.forget C) _)).trans
    (Category.comp_id _)

/-- The evaluation `Canon.DrinfeldCenter.leftDualEv X` of the left dual of an object `X` of the
Drinfeld centre is the evaluation of the pairing of `ᘁX` with `X`, once the two left duals are
identified. -/
theorem leftDualEv_eq (X : TensorCat.DrinfeldCenter C) :
    eqToHom (congrArg (X ⊗ ·) (leftDualObj_eq X)) ≫ ε_ (ᘁX) X =
      (Canon.DrinfeldCenter.leftDualEv (C := C) X :
        X ⊗ (Canon.DrinfeldCenter.leftDualObj (C := C) X : TensorCat.DrinfeldCenter C) ⟶
          𝟙_ (TensorCat.DrinfeldCenter C)) := by
  refine TensorCat.DrinfeldCenter.hom_ext
    (((TensorCat.DrinfeldCenter.forget C).map_comp _ _).trans ?_)
  exact (congrArg (· ≫ _) (eqToHom_map (TensorCat.DrinfeldCenter.forget C) _)).trans
    (Category.id_comp _)

end Published3.Links.CenterLeftDual
