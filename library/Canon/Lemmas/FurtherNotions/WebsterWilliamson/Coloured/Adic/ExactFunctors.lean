import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport

/-!
# Exact functors between categories of sheaves on quotient stacks

An exact functor that is a left and a right adjoint commutes with the derived restrictions to closed
substacks, with the derived sections with support there, and with derived direct images. The
extensions of scalars and the twists by units are examples.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_directImage_mapDerivedPlus_iso`: direct images.
* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_mapDerivedPlus_iso`: closed substacks.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O]
  {G : WeilSheaf S F A ⥤ WeilSheaf S F O} {G' : WeilSheaf S F O ⥤ WeilSheaf S F A} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Exact functors commute with derived direct images, if their left adjoints commute with inverse
images. -/
theorem nonempty_directImage_mapDerivedPlus_iso {φ : QuotientStack.Map S T} (hφ : φ.IsSmooth)
    {H : WeilSheaf T F A ⥤ WeilSheaf T F O} {H' : WeilSheaf T F O ⥤ WeilSheaf T F A} [H.Additive]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] [PreservesFiniteLimits G']
    (adj : G' ⊣ G) (adj' : H' ⊣ H)
    (e : H' ⋙ QuotientStack.inverseImage hφ A ≅ QuotientStack.inverseImage hφ O ⋙ G') :
    Nonempty ((QuotientStack.inverseImage (F := F) hφ A).rightAdjoint.rightDerivedFunctorPlus ⋙
      H.mapDerivedPlus ≅ G.mapDerivedPlus ⋙
        (QuotientStack.inverseImage hφ O).rightAdjoint.rightDerivedFunctorPlus) := by
  let a (R : Type) [CommRing R] :=
    Adjunction.ofIsLeftAdjoint (QuotientStack.inverseImage (F := F) hφ R)
  have := (a O).rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso
    (((adj'.comp (a A)).ofNatIsoLeft e).rightAdjointUniq ((a O).comp adj))
    fun X _ ↦ adj.map_injective X ‹_›

/-- An exact functor with adjoints commutes with the restrictions to a closed substack and with the
sections with support there, if it respects the sheaves that vanish on the complement. -/
theorem nonempty_closedPart_mapDerivedPlus_iso [G'.Additive] [PreservesFiniteLimits G']
    (adj : G ⊣ G') (adj' : G' ⊣ G) {U : OpenPart S}
    (h : ∀ K, IsZero ((restriction F A U).obj K) → IsZero ((restriction F O U).obj (G.obj K)))
    (h' : ∀ K, IsZero ((restriction F O U).obj K) → IsZero ((restriction F A U).obj (G'.obj K)))
    (b : Bool) : Nonempty (closedPart F A U b ⋙ G.mapDerivedPlus ≅
      G.mapDerivedPlus ⋙ closedPart F O U b) := by
  let a (R : Type) [CommRing R] := Charts.restrictionAdjunction F R U
  let a' (R : Type) [CommRing R] := Charts.extensionByZeroAdjunction F R U
  have (R : Type) [CommRing R] : PreservesFiniteLimits (restriction F R U) :=
    have := (a' R).rightAdjoint_preservesLimits
    inferInstance
  have (R : Type) [CommRing R] : PreservesFiniteColimits (restriction F R U) :=
    have := (a R).leftAdjoint_preservesColimits
    inferInstance
  have hG (X : WeilSheaf S F A) [Injective X] : Injective (G.obj X) := adj'.map_injective X ‹_›
  cases b
  · obtain ⟨e⟩ := nonempty_kernel_unit_comp_iso (a O) (a A) G' h' fun Y hY M f ↦
      (adj.homEquiv _ _).symm.injective (((a O).homEquiv _ _).symm.injective
        (IsZero.eq_of_src (h _ hY) _ _))
    obtain ⟨_, _⟩ := exact_cokernel_counit (a' O) (a O)
    exact nonempty_rightDerived_mapDerivedPlus_iso ((((closedAdjunction (a' A) (a A)).comp
      adj).ofNatIsoRight e.symm).leftAdjointUniq (adj.comp (closedAdjunction (a' O) (a O)))) hG
  · obtain ⟨e⟩ := nonempty_kernel_unit_comp_iso (a A) (a O) G h fun Y hY M f ↦
      (adj'.homEquiv _ _).symm.injective (((a A).homEquiv _ _).symm.injective
        (IsZero.eq_of_src (h' _ hY) _ _))
    have := preservesFiniteLimits_kernel_unit (a O)
    exact nonempty_rightDerived_mapDerivedPlus_iso e hG

end FurtherNotions.WebsterWilliamson
