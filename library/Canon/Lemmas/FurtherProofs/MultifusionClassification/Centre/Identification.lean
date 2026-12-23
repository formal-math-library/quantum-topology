import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Copy
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Square
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction

/-!
# Identifications of multifusion 2-categories

Every multifusion 2-category is identified with its own centre.  A functor `π` with which a
multifusion 2-category is identified is faithful and dominant, so its map of spectra is surjective
on components and injective on fundamental groups.

## Main results

* `exists_identification`: every multifusion 2-category has an identification with a faithful
  dominant functor of symmetric multifusion categories.
* `restrict_of_identification`: the map of spectra of an identified functor.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

section

attribute [local instance] uliftCategory uliftPreadditive uliftLinear uliftMonoidal uliftSymmetric
  liftMonoidal liftBraided

variable {k : Type w} [Field k] (C : LinearGrayCat.{w, u} k (Fin 1))

/-- **Every multifusion 2-category is identified with a faithful and dominant functor of symmetric
multifusion categories.** -/
theorem exists_identification [IsAlgClosed k] [CharZero k] (hC : C.IsMultifusion) :
    ∃ (E : Type (u + 1)) (_ : Category.{u} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : SymmetricCategory E) (F : Type (u + 1))
      (_ : Category.{u} F) (_ : Preadditive F) (_ : Linear k F) (_ : MonoidalCategory F)
      (_ : SymmetricCategory F) (π : E ⥤ F) (_ : π.Braided) (_ : π.Additive)
      (_ : π.Linear k) (J : C.CentralFunctor E),
      IsMultifusion k E ∧ IsMultifusion k F ∧ π.Faithful ∧ IsDominant π ∧
        Nonempty (Identification.{w, u} (k := k) π ⟨C, J⟩) := by
  obtain ⟨h, hf, hd⟩ := exists_faithful_isDominant_lift_eval C hC
  have := isMultifusion_centralEnd hC
  have := isMultifusion_mugerCenter hC
  exact ⟨ULift.{u + 1} C.CentralEnd, _, _, _, _, _,
    ULift.{u + 1} (mugerCenter (C.EndUnit 0)).FullSubcategory, _, _, _, _, _, centreFunctor h,
    inferInstance, inferInstance, inferInstance, centralCopy,
    isMultifusion_copy k, isMultifusion_copy k, inferInstance, isDominant_centreFunctor h hd,
    ⟨{ isMultifusion := hC
       isEquivalence_lift := inferInstance
       centre := centreInclusion C
       centre_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
       essImage_centre := essImage_centreInclusion C
       square := centreSquare h
       square_isMonoidal := isMonoidal_centreSquare h }⟩⟩

end

/-- **The map of spectra of an identified functor is surjective on components and injective on
fundamental groups.** -/
theorem restrict_of_identification {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u₁}
    [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E]
    [IsMultifusion k E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
    [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
    [π.Additive] [π.Linear k] {C : CentralCat.{w, u} k (Fin 1) E} (X : Identification π C) :
    (SuperFiberFunctor.restrict (k := k) π).EssSurj ∧
      (SuperFiberFunctor.restrict (k := k) π).Faithful :=
  have := X.isEquivalence_lift
  have := X.centre_linear.2.2.1
  have := X.centre_linear.2.2.2
  have := faithful_of_square C.central X.square
  have h := isDominant_of_square C.central X.square X.isMultifusion X.essImage_centre
  ⟨essSurj_restrict k π two_ne_zero h, faithful_restrict k π h⟩

end FurtherProofs.MultifusionClassification
