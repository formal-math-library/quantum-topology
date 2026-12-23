import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.TC.Vect

/-!
# Graded vector spaces as a graded extension

The rational vector spaces graded by a finite group `G` are an extension by `G` of those graded by
the trivial group.

## Main definitions

* `Published2.GradedExtension.gradedVect G`: this extension.
-/

noncomputable section

namespace Published2.GradedExtension

open CategoryTheory TensorCat groupCohomology

variable (G : Type) [Group G] [Finite G]

/-- The homomorphism from the trivial group. -/
private abbrev inclHom :
    VecG.CocycleHom (1 : mulCocycles₃ PUnit.{1} ℚˣ) (1 : mulCocycles₃ G ℚˣ) :=
  ⟨1, fun _ _ _ => rfl⟩

/-- The inclusion of the vector spaces of degree one. -/
private def degreeOne : (FinTensorCat.vecG ℚ (1 : mulCocycles₃ PUnit.{1} ℚˣ)).carrier ⥤
    (FinTensorCat.vecG ℚ (1 : mulCocycles₃ G ℚˣ)).carrier :=
  VecG.pushforward (inclHom G)

/-- The rational vector spaces graded by a finite group `G`, as an extension by `G` of those graded
by the trivial group. -/
def gradedVect : TensorCat.GradedExtension
    (FinTensorCat.vecG ℚ (1 : mulCocycles₃ PUnit.{1} ℚˣ)) G :=
  let degrees : Grading G (FinTensorCat.vecG ℚ (1 : mulCocycles₃ G ℚˣ)).carrier :=
    VecG.gradingOfHom (MonoidHom.id G)
  have mem : ∀ X, degrees.component 1 ((degreeOne G).obj X) := fun _ _ => rfl
  letI : (degreeOne G).Monoidal := inferInstanceAs (VecG.pushforward (inclHom G)).Monoidal
  haveI : (degreeOne G).Additive := inferInstanceAs (VecG.pushforward (inclHom G)).Additive
  haveI : (degreeOne G).Linear ℚ := inferInstanceAs ((VecG.pushforward (inclHom G)).Linear ℚ)
  haveI : (degreeOne G).Faithful := inferInstanceAs (VecG.pushforward (inclHom G)).Faithful
  haveI : (degreeOne G).Full := VecG.pushforward_full (inclHom G) fun _ _ _ => rfl
  letI := SubcategoryLift.monoidal (degrees.component 1) (degreeOne G) mem
  haveI := SubcategoryLift.additive (degrees.component 1) (degreeOne G) mem
  haveI := SubcategoryLift.linear (k := ℚ) (degrees.component 1) (degreeOne G) mem
  haveI : ((degrees.component 1).lift (degreeOne G) mem).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := (VecG.essImage_pushforward_iff (inclHom G) Y.obj).2
      fun i => ⟨1, (Y.property i).symm⟩
    exact ⟨X, ⟨(degrees.component 1).isoMk e⟩⟩⟩
  haveI : ((degrees.component 1).lift (degreeOne G) mem).IsEquivalence := { }
  { total := FinTensorCat.vecG ℚ (1 : mulCocycles₃ G ℚˣ)
    isFusion := VecG.isFusion
    grading := degrees
    isFaithful := (VecG.gradingOfHom_isFaithful_iff _).2 fun a => ⟨a, rfl⟩
    ι := (degrees.component 1).lift (degreeOne G) mem
    ι_isTensorFunctor := IsTensorFunctor.of_isEquivalence _
    ι_isEquivalence := inferInstance }

end Published2.GradedExtension
