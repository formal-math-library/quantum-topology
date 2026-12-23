import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.FurtherTheorems.PerfectStacks.EvaluationEdges

/-!
# Restriction of scalars is right adjoint to base change

Base change of modules along a map of simplicial algebras is the functor associated to the map in
the family of modules.  Its right adjoint restricts scalars.

## Main results

* `FurtherTheorems.PerfectStacks.exists_adjunction_fibreEdge`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization DerivedGeometry DerivedGeometry.FurtherTheory
  DerivedGeometry.SimplicialModuleTuple CobordismGeneral.Localisation

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- Functors associated to a map of algebras compute the transport of tuples. -/
theorem areNaturallyEquivalent_fibreUnit_comp (φ : A ⟶ B)
    {F : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) (fibreVertex B)}
    (hF : IsAssociatedFunctor (simplicialModuleFamilyProj k) (fibreEdge φ) F) :
    AreNaturallyEquivalent (fibreUnit A ≫ F) (nerveMap (pushFunctor φ) ≫ fibreUnit B) :=
  IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp.{u, u + 1}
    (a := 𝟭 ((base k).Fiber (singleBase A))) (b := pushFunctor φ) (η := pushUnit φ)
    (l := fibreUnit A) (l' := fibreUnit B)
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1 (nerveBase k)
    (unit_comp_proj.trans (nerveMap_base_comp k).symm) (fun θ hθ => isCoCartesianEdge_unit_app θ hθ)
    (fun X => isStronglyCocartesian_pushLift φ X) rfl (Subcomplex.lift_ι _ _)
    (Subcomplex.lift_ι _ _) hF

/-- **Base change has restriction of scalars as right adjoint.** -/
theorem exists_adjunction_fibreEdge (φ : A ⟶ B) :
    ∃ (F : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
        fibre (simplicialModuleFamilyProj k) (fibreVertex B))
      (R : (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) ⟶
        fibre (simplicialModuleFamilyProj k) (fibreVertex A)),
      IsAssociatedFunctor (simplicialModuleFamilyProj k) (fibreEdge φ) F ∧
        AreNaturallyEquivalent (fibreUnit B ≫ R) (nerveMap (restrictTuple φ) ≫ fibreUnit A) ∧
          Nonempty ((hoFunctor.map F).toFunctor ⊣ (hoFunctor.map R).toFunctor) := by
  have hA := quasicategory_fibreVertex A
  have hB := quasicategory_fibreVertex B
  let i : nerveQCat ((base k).Fiber (singleBase A)) ⟶ (⟨_, hA⟩ : SSet.QCat.{u + 1}) :=
    ObjectProperty.homMk (fibreUnit A)
  let j : nerveQCat ((base k).Fiber (singleBase B)) ⟶ (⟨_, hB⟩ : SSet.QCat.{u + 1}) :=
    ObjectProperty.homMk (fibreUnit B)
  obtain ⟨L, R, hL, hR, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ (i := i) (j := j)
    (isLocalizationAt_tuplesUnit A) (isLocalizationAt_tuplesUnit B)
  obtain ⟨F, hF⟩ := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.exists_isAssociatedFunctor
    (fibreEdge φ)
  have hLF : AreNaturallyEquivalent L.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp (isLocalizationAt_tuplesUnit A) hB
      (natEquiv_of_areNaturallyEquivalent
        (hL.trans (areNaturallyEquivalent_fibreUnit_comp φ hF).symm)))
  obtain ⟨e⟩ := hLF.nonempty_iso_hoFunctor
  exact ⟨F, R.hom, hF, hR, ⟨adj.homotopyCategoryAdjunction.ofNatIsoLeft e⟩⟩

end FurtherTheorems.PerfectStacks

end
