import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary

/-!
# The rotations of space on framed field theories

Officially a topological group with a continuous homomorphism to the orthogonal group acts on the
space of framed field theories by changing the framings
(`HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom`). In the proofs the group of rotations of
space acts on a model of the framed field theories of dimension three, the transformations out of
the bordisms with a frame as field (`FusionFieldTheory.Extension.fieldTheoryModObj`). The comparison
of the model with the official space of field theories, a weak equivalence, is equivariant for the
inclusion of the rotations in the orthogonal group.

## Main statements

* `Published2.Links.HigherBordism.exists_modHom_fromFieldModel`: the two actions correspond.
-/

open CategoryTheory HigherCat HigherBord PBordFrGamma

namespace Published2.Links.HigherBordism

/-- **The actions of the rotations of space correspond**: for a symmetric monoidal complete target
the comparison of the two spaces of framed field theories is a weak equivalence that carries the
action of the proofs to the official one. -/
theorem exists_modHom_fromFieldModel {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ f : ({ X := FusionFieldTheory.Extension.fieldTheories C
             mod := FusionFieldTheory.Extension.fieldTheoryModObj C } : Mod _ _) ⟶
        { X := (symmMonoidalFun (PBordFrGamma 3 3) C).core
          mod := symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3) },
      f.hom = FusionFieldTheory.TwoDim.fromFieldModel C ∧ IsWeakEquivalence f.hom :=
  let _ := FusionFieldTheory.Extension.fieldTheoryModObj C
  let _ := symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
  have h := FusionFieldTheory.TwoDim.isModHom_fromFieldModel_compHom C
    (Matrix.rotationGroup.inclusion 3)
  ⟨{ hom := FusionFieldTheory.TwoDim.fromFieldModel C, isModHom := h }, rfl,
    FusionFieldTheory.TwoDim.isWeakEquivalence_fromFieldModel C hC⟩

end Published2.Links.HigherBordism
