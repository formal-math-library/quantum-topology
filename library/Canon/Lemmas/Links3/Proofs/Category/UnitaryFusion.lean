import Canon.Other.Proofs.Category.Unitary
import Canon.TensorCat.Unitary

/-!
# Unitary fusion categories

Some proofs use the unitary structures `Canon.MonoidalUnitaryStructure` on a `ℂ`-linear monoidal
category. On a fusion category over `ℂ`, those that are positive as in a C*-category are the daggers
for which it is a unitary fusion category in the official sense, `TensorCat.IsUnitaryFusion`.
-/

universe v u

open CategoryTheory

namespace Published3.Links.UnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The dagger of a unitary structure. -/
@[implicit_reducible]
def daggerCategory (U : Canon.MonoidalUnitaryStructure C) : TensorCat.DaggerCategory C where
  dagger := { toFun := U.dagger, map_add' := U.dagger_add, map_smul' := U.dagger_smul }
  dagger_comp := U.dagger_comp
  dagger_dagger := U.dagger_dagger

variable [TensorCat.IsFusion ℂ C]

variable (C) in
/-- **Unitary structures.** On a fusion category over `ℂ`, a unitary structure in the sense of the
proofs for which every `f† ∘ f` is also `g† ∘ g` for an endomorphism `g` is the same as a dagger
that makes the category a unitary fusion category in the official sense. The condition on `f† ∘ f`
is part of the official sense, but not of `Canon.MonoidalUnitaryStructure`. -/
def equiv : {U : Canon.MonoidalUnitaryStructure C //
      ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g} ≃
    {_D : TensorCat.DaggerCategory C // TensorCat.IsUnitaryFusion C} where
  toFun U :=
    letI := daggerCategory U.1
    ⟨this,
      { eq_zero_of_dagger_comp_self := U.1.eq_zero_of_dagger_comp_self
        exists_comp_dagger_eq := fun f => U.2 _ _ f
        dagger_tensorHom := U.1.dagger_tensorHom
        dagger_associator := U.1.dagger_associator
        dagger_leftUnitor := U.1.dagger_leftUnitor
        dagger_rightUnitor := U.1.dagger_rightUnitor }⟩
  invFun D :=
    ⟨{ dagger := D.1.dagger
       dagger_comp := D.1.dagger_comp
       dagger_dagger := D.1.dagger_dagger
       dagger_add := map_add D.1.dagger
       dagger_smul := map_smulₛₗ D.1.dagger
       eq_zero_of_dagger_comp_self := D.2.eq_zero_of_dagger_comp_self
       dagger_tensorHom := D.2.dagger_tensorHom
       dagger_associator := D.2.dagger_associator
       dagger_leftUnitor := D.2.dagger_leftUnitor
       dagger_rightUnitor := D.2.dagger_rightUnitor },
      fun _ _ f => D.2.exists_comp_dagger_eq f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding structures have the same adjoints. -/
theorem dagger_equiv (U : Canon.MonoidalUnitaryStructure C)
    (hU : ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ U.dagger f = g ≫ U.dagger g)
    {X Y : C} (f : X ⟶ Y) :
    (equiv C ⟨U, hU⟩).1.dagger f = U.dagger f :=
  rfl

end Published3.Links.UnitaryFusion
