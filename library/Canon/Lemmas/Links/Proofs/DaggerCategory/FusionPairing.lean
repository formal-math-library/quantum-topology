import Canon.Lemmas.SharedLemmasB.ConjugateLinearDaggers
import Canon.Lemmas.TensorCat.CStar.Dimension
import Canon.Published.DaggerCategory.AdjointDuality

/-!
# The adjoint of a duality in a unitary fusion category

`Published.DaggerCategory.adjointDuality` is the adjoint of a duality in any dagger monoidal
category, and `TensorCat.daggerExactPairing` is the adjoint of a duality in a unitary fusion
category. A unitary fusion category is a dagger monoidal category, and there the two are equal.

## Main results

* `Published.Links.FusionPairing.isDaggerMonoidal`: a unitary fusion category is a dagger monoidal
  category.
* `Published.Links.FusionPairing.adjointDuality_eq`: the two adjoints of a duality are equal.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.FusionPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [D : TensorCat.DaggerCategory C] [IsUnitaryFusion C]

variable (C) in
/-- A unitary fusion category, with the dagger of its underlying category, is a dagger monoidal
category. -/
theorem isDaggerMonoidal :
    letI := (SharedLemmasB.daggerEquiv C D).1
    IsDaggerMonoidal C :=
  letI := (SharedLemmasB.daggerEquiv C D).1
  have key : ∀ {X Y : C} (e : X ≅ Y), D.dagger e.hom = e.inv → IsUnitary e.hom := fun e h =>
    ⟨(congrArg (e.hom ≫ ·) h).trans e.hom_inv_id, (congrArg (· ≫ e.hom) h).trans e.inv_hom_id⟩
  { dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
    isUnitary_associator := fun X Y Z => key _ (IsUnitaryFusion.dagger_associator X Y Z)
    isUnitary_leftUnitor := fun X => key _ (IsUnitaryFusion.dagger_leftUnitor X)
    isUnitary_rightUnitor := fun X => key _ (IsUnitaryFusion.dagger_rightUnitor X) }

/-- **The adjoint of a duality.** In a unitary fusion category the duality
`TensorCat.daggerExactPairing X Y` of `Y` with `X` is the adjoint
`Published.DaggerCategory.adjointDuality` of the given duality `p` of `X` with `Y`. -/
theorem adjointDuality_eq {X Y : C} [p : ExactPairing X Y] :
    letI := (SharedLemmasB.daggerEquiv C D).1
    haveI := isDaggerMonoidal C
    DaggerCategory.adjointDuality p = daggerExactPairing X Y :=
  rfl

end Published.Links.FusionPairing
