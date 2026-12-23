import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DerivedFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.StatementNotions.WebsterWilliamson.Adic.Hypercohomology

/-!
# Derived direct images of `ℓ`-adic systems under smooth maps

The derived direct image of a complex of `ℓ`-adic systems under a smooth map of quotient stacks is
that of the complex of Weil systems, and that of the complex of sheaves on the charts. It has the
same hypercohomology as the complex.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_derivedDirectImage_iso`: the comparison with Weil systems.
* `FurtherNotions.WebsterWilliamson.nonempty_derivedDirectImage_obj_iso`: the comparison with sheaves on
  the charts.
* `FurtherNotions.WebsterWilliamson.nonempty_derivedSections_iso`: the hypercohomology.
-/

open CategoryTheory DerivedCategory Functor WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {φ : Map S T} (hφ : φ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The derived direct image of `ℓ`-adic systems is that of Weil systems. -/
theorem nonempty_derivedDirectImage_iso :
    Nonempty ((adicInverseImage F hφ E).rightAdjoint.rightDerivedFunctorPlus ⋙
        (adicι T F E).mapDerivedPlus ≅ (adicι S F E).mapDerivedPlus ⋙
          (Weil.inverseImage F hφ (IntegerRing E)).rightAdjoint.rightDerivedFunctorPlus) := by
  let adj := Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ (IntegerRing E))
  have := adj.rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso_of_isAcyclicClass (adicDirectImageIso F hφ E)
    (isAcyclicClass_extAcyclic (epi_map_of_adjunction adj fun V ↦
      (exists_epi_mono_smul_id eq_zero_of_smul_eq_zero V).imp fun _ ↦ .imp fun _ ↦
        .imp_right (mono_smul_id_obj _))) fun J _ ↦ extAcyclic_adicι J

variable {F E} in
/-- Let a complex of sheaves on the charts and a complex of `ℓ`-adic systems give the same complex
of Weil systems. Then so do their derived direct images. -/
theorem nonempty_derivedDirectImage_obj_iso {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    {L : Plus (Adic.ModuleSystem S F E)}
    (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L) :
    Nonempty ((toSystem T F _).mapDerivedPlus.obj
      ((QuotientStack.inverseImage hφ _).rightAdjoint.rightDerivedFunctorPlus.obj K) ≅
        (adicι T F E).mapDerivedPlus.obj
          ((adicInverseImage F hφ E).rightAdjoint.rightDerivedFunctorPlus.obj L)) := by
  obtain ⟨a⟩ := nonempty_derivedDirectSystem_iso F hφ (IntegerRing E)
  obtain ⟨b⟩ := nonempty_derivedDirectImage_iso F hφ E
  exact ⟨a.app K ≪≫ (Weil.inverseImage F hφ _).rightAdjoint.rightDerivedFunctorPlus.mapIso e ≪≫
    b.symm.app L⟩

/-- The hypercohomology of the derived direct image is the hypercohomology. -/
theorem nonempty_derivedSections_iso (j : ℤ) :
    Nonempty ((adicInverseImage F hφ E).rightAdjoint.rightDerivedFunctorPlus ⋙
      Adic.derivedPushforward T F E j ≅ Adic.derivedPushforward S F E j) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  let adj := Adjunction.ofIsLeftAdjoint (adicInverseImage F hφ E)
  have := preservesFiniteLimits_pushforward_systems T F (IntegerRing E)
  let e : (adicInverseImage F hφ E).rightAdjoint ⋙ adicι T F E ⋙ Weil.pushforward T F _ ≅
      adicι S F E ⋙ Weil.pushforward S F _ :=
    isoWhiskerRight (adicDirectImageIso F hφ E) (Weil.pushforward T F _) ≪≫
      isoWhiskerLeft (adicι S F E) (asIso (directSectionsHom F hφ _))
  have := isIso_rightDerivedPlusCompHom e (isAcyclicClass_injective _) fun X _ ↦
    adj.map_injective X ‹_›
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (asIso (rightDerivedPlusCompHom e)).symm _⟩

end FurtherNotions.WebsterWilliamson
