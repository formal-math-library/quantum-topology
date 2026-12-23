import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.OpenBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport

/-!
# Direct images and sections with support

The derived direct image under a smooth map of quotient stacks commutes with the derived sections
with support in closed substacks.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) (R : Type) [CommRing R] (U : OpenPart T)

/-- The derived sections with support in the complement of an open substack commute with the derived
direct image under a smooth map. -/
theorem nonempty_derivedChartImage_closedPart_iso :
    Nonempty ((QuotientStack.inverseImage (F := F) hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙
      Charts.closedPart F R U true ≅ Charts.closedPart F R (openPreimage φ U) true ⋙
        (QuotientStack.inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus) := by
  let adj := Adjunction.ofIsLeftAdjoint (QuotientStack.inverseImage (F := F) hφ R)
  let adjT := Charts.restrictionAdjunction F R U
  let adjS := Charts.restrictionAdjunction F R (openPreimage φ U)
  let adjS' := Charts.extensionByZeroAdjunction F R (openPreimage φ U)
  have := adj.rightAdjoint_preservesLimits
  have h (S : QuotientStack k) (U : OpenPart S) :
      PreservesFiniteLimits (Charts.restriction F R U) :=
    have := (Charts.extensionByZeroAdjunction F R U).rightAdjoint_preservesLimits
    inferInstance
  have h' (S : QuotientStack k) (U : OpenPart S) :
      PreservesFiniteColimits (Charts.restriction F R U) :=
    have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  obtain ⟨e⟩ := nonempty_kernel_unit_comp_iso adjS adjT
    (QuotientStack.inverseImage (F := F) hφ R).rightAdjoint
    (fun K hK ↦ isZero_restriction_chartImage hK) fun Y hY M f ↦ by
      refine (adj.homEquiv _ _).symm.injective ((adjS.homEquiv _ _).symm.injective
        (IsZero.eq_of_src ((isZero_restriction_iff_subsingleton _).2 fun p hp ↦ ?_) _ _))
      exact (isZero_restriction_iff_subsingleton Y).1 hY _ hp
  obtain ⟨_, _⟩ := exact_cokernel_counit adjS' adjS
  have := preservesFiniteLimits_kernel_unit adjT
  have h₁ := isIso_rightDerivedPlusCompHom e (isAcyclicClass_injective _) fun X _ ↦
    (closedAdjunction adjS' adjS).map_injective X ‹_›
  have h₂ := isIso_rightDerivedPlusCompHom
    (Iso.refl ((QuotientStack.inverseImage (F := F) hφ R).rightAdjoint ⋙ kernel adjT.unit))
    (isAcyclicClass_injective _) fun X _ ↦ adj.map_injective X ‹_›
  exact ⟨(@asIso _ _ _ _ _ h₂).symm ≪≫ @asIso _ _ _ _ _ h₁⟩

end FurtherNotions.WebsterWilliamson
