import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Smooth direct images and open substacks

The direct image under a smooth map of quotient stacks commutes with the restriction to open
substacks, and so does the derived direct image. This holds for sheaves on the charts, for Weil
systems and for `ℓ`-adic systems.

The proof uses the left adjoints. The inverse image of an extension by zero is an extension by zero,
since the direct image of a sheaf that vanishes on the preimage of an open substack vanishes on the
substack.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_derivedChartImage_restriction_iso`: sheaves on the charts.
* `FurtherNotions.WebsterWilliamson.nonempty_derivedDirectImage_restriction_iso`: `ℓ`-adic systems.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Adjunctions

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A'] [Abelian B'] {f : A ⥤ A'} {g : B ⥤ B'} {j : A ⥤ B} {j' : A' ⥤ B'} {jL : B ⥤ A}
  {jL' : B' ⥤ A'} {fR : A' ⥤ A} {gR : B' ⥤ B} (adj : f ⊣ fR) (adj₂ : g ⊣ gR) (adjL : jL ⊣ j)
  (adjL' : jL' ⊣ j') [j'.Additive] [jL'.Additive] [PreservesFiniteColimits j']
  [∀ X, Mono (adjL'.counit.app X)] (h : ∀ Y, IsZero (j'.obj Y) → IsZero (j.obj (fR.obj Y)))

include adj adjL h in
/-- The inverse image of an extension by zero is an extension by zero, if the direct image keeps the
objects that vanish on the open part. -/
theorem isIso_counit_inverseImage (L : B) : IsIso (adjL'.counit.app (f.obj (jL.obj L))) := by
  let p := (cokernel.π adjL'.counit).app (f.obj (jL.obj L))
  have h₀ : p = 0 := ((adjL.comp adj).homEquiv L _).injective
    ((h _ (kernel_cokernel_counit adjL' _)).eq_of_tgt _ _)
  have : Epi p := epi_of_isColimit_cofork (isColimitCokernelApp adjL'.counit _)
  have : Epi (adjL'.counit.app (f.obj (jL.obj L))) :=
    Preadditive.epi_of_isZero_cokernel' _ (isColimitCokernelApp adjL'.counit _)
      (IsZero.of_epi_eq_zero p h₀)
  exact isIso_of_mono_of_epi _

/-- The direct image commutes with the restriction to an open part, if the inverse image does so and
the direct image keeps the objects that vanish on the open part. -/
def restrictedDirectImageIso [IsIso adjL.unit] (e : j ⋙ g ≅ f ⋙ j') : fR ⋙ j ≅ j' ⋙ gR :=
  have (L : B) : IsIso ((whiskerLeft (jL ⋙ f) adjL'.counit).app L) :=
    isIso_counit_inverseImage adj adjL adjL' h L
  have := NatIso.isIso_of_isIso_app (whiskerLeft (jL ⋙ f) adjL'.counit)
  (conjugateIsoEquiv (adjL.comp adj) (adj₂.comp adjL'))
    (isoWhiskerRight (asIso adjL.unit) (g ⋙ jL') ≪≫
      isoWhiskerLeft jL (isoWhiskerRight e jL') ≪≫ asIso (whiskerLeft (jL ⋙ f) adjL'.counit))

end Adjunctions

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {φ : Map S T} {hφ : φ.IsSmooth} {U : OpenPart T}

section Weil

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The direct image of a sheaf that vanishes on the preimage of an open part vanishes there. -/
theorem isZero_restriction_chartImage {M : Charts.WeilSheaf S F R}
    (hM : IsZero ((Charts.restriction F R (openPreimage φ U)).obj M)) : IsZero
      ((Charts.restriction F R U).obj ((QuotientStack.inverseImage hφ R).rightAdjoint.obj M)) := by
  have (q : (Chart T F)ᵒᵖ) : HasLimitsOfShape
      (StructuredArrow q (QuotientStack.chartMap (F := F) hφ).op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  let adj : QuotientStack.inverseImage hφ R ⊣ _ := (QuotientStack.chartMap (F := F)
    hφ).sheafAdjunctionCocontinuous (ModuleCat.{0} R) (etaleTopology S F) (etaleTopology T F)
  refine .of_iso ?_ ((Charts.restriction F R U).mapIso
    (((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq adj).app M))
  refine (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
  refine (Functor.isZero _ fun q ↦ (IsZero.iff_id_eq_zero _).2 ?_).eq_of_src _ _
  refine (isPointwiseRightKanExtensionRanCounit (QuotientStack.chartMap hφ).op M.obj
    (.op q.unop.obj)).hom_ext fun g ↦ ?_
  exact (isZero_sections hM (Charts.openSubstack_of_hom F U g.hom.unop
    q.unop.property)).eq_of_tgt _ _

variable (F R U) in
/-- A sheaf on the charts vanishes on an open part if and only if its projective system does. -/
theorem isZero_restriction_toSystem_obj_iff {M : Charts.WeilSheaf T F R} :
    IsZero ((Weil.restriction F U R).obj ((toSystem T F R).obj M)) ↔
      IsZero ((Charts.restriction F R U).obj M) :=
  let G := openSheaves F R U ⋙ toSystem (Weil.openSubstack U) F R
  ((Functor.associator _ _ _ ≪≫ _root_.WebsterWilliamson.restrictionIso F R U).app M
    ).isZero_iff.symm.trans ⟨.of_full_of_faithful_of_isZero G _, G.map_isZero⟩

/-- The direct image of a system that vanishes on the preimage of an open part vanishes there. -/
theorem isZero_restriction_systemImage {V : WeilSystem S F R}
    (hV : IsZero ((Weil.restriction F (openPreimage φ U) R).obj V)) :
    IsZero ((Weil.restriction F U R).obj ((Weil.inverseImage F hφ R).rightAdjoint.obj V)) := by
  let e := (toSystem S F R).objObjPreimageIso V
  refine .of_iso ((isZero_restriction_toSystem_obj_iff F U R).2
    (isZero_restriction_chartImage (hφ := hφ) ((isZero_restriction_toSystem_obj_iff F _ R).1
      (hV.of_iso ((Weil.restriction F _ R).mapIso e))))) ((Weil.restriction F U R).mapIso ?_)
  exact ((Weil.inverseImage F hφ R).rightAdjoint.mapIso e).symm ≪≫
    ((directSystemIso F hφ R).app _).symm

variable (F hφ U R)

/-- The direct image of Weil systems commutes with the restriction to open substacks. -/
def directImageRestrictionIso :
    (Weil.inverseImage F hφ R).rightAdjoint ⋙ Weil.restriction F U R ≅
      Weil.restriction F (openPreimage φ U) R ⋙
        (Weil.inverseImage F (hφ.openMap U) R).rightAdjoint :=
  have := ((Adjunction.Triple.mk (.ofIsRightAdjoint (Weil.restriction F U R))
    (.ofIsLeftAdjoint _)).isIso_unit_iff_isIso_counit).2 inferInstance
  restrictedDirectImageIso (.ofIsLeftAdjoint _) (.ofIsLeftAdjoint _) (.ofIsRightAdjoint _)
    (.ofIsRightAdjoint _) (fun _ ↦ isZero_restriction_systemImage)
      (systemRestrictionIso hφ F R U)

/-- The direct image of sheaves on the charts commutes with the restriction to open substacks. -/
def chartImageRestrictionIso :
    (QuotientStack.inverseImage (F := F) hφ R).rightAdjoint ⋙ openRestriction F R U ≅
      openRestriction F R (openPreimage φ U) ⋙
        (QuotientStack.inverseImage (hφ.openMap U) R).rightAdjoint :=
  ((FullyFaithful.ofFullyFaithful (toSystem (Weil.openSubstack U) F R)).whiskeringRight
    _).preimageIso (isoWhiskerLeft (QuotientStack.inverseImage (F := F) hφ R).rightAdjoint
        (_root_.WebsterWilliamson.restrictionIso F R U) ≪≫
      isoWhiskerRight (directSystemIso F hφ R) (Weil.restriction F U R) ≪≫
      isoWhiskerLeft (toSystem S F R) (directImageRestrictionIso F hφ U R) ≪≫
      isoWhiskerRight (_root_.WebsterWilliamson.restrictionIso F R (openPreimage φ U)).symm
        (Weil.inverseImage F (hφ.openMap U) R).rightAdjoint ≪≫
      isoWhiskerLeft (openRestriction F R (openPreimage φ U))
        (directSystemIso F (hφ.openMap U) R).symm)

/-- The derived direct image of sheaves on the charts commutes with the restriction to open
substacks. -/
theorem nonempty_derivedChartImage_restriction_iso :
    Nonempty ((QuotientStack.inverseImage (F := F) hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙
      (openRestriction F R U).mapDerivedPlus ≅
        (openRestriction F R (openPreimage φ U)).mapDerivedPlus ⋙ (QuotientStack.inverseImage
          (hφ.openMap U) R).rightAdjoint.rightDerivedFunctorPlus) := by
  let V := openPreimage φ U
  have := preservesFiniteLimits_extension (Charts.extensionByZeroAdjunction F R V)
    (Charts.restrictionAdjunction F R V)
  have := (Adjunction.ofIsLeftAdjoint (QuotientStack.inverseImage (F := F)
    (hφ.openMap U) R)).rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso (chartImageRestrictionIso F hφ U R) fun X _ ↦
    ((openSheaves F R V).asEquivalence.map_injective_iff _).2
      (Injective.injective_of_adjoint (Charts.extensionByZeroAdjunction F R V) X)

end Weil

variable (F hφ U) [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The direct image of `ℓ`-adic systems commutes with the restriction to open substacks. -/
def adicDirectImageRestrictionIso :
    (adicInverseImage F hφ E).rightAdjoint ⋙ Adic.restriction F E U ≅
      Adic.restriction F E (openPreimage φ U) ⋙
        (adicInverseImage F (hφ.openMap U) E).rightAdjoint :=
  have := ((Adjunction.Triple.mk (.ofIsRightAdjoint (Adic.restriction F E U))
    (.ofIsLeftAdjoint _)).isIso_unit_iff_isIso_counit).2 inferInstance
  restrictedDirectImageIso (.ofIsLeftAdjoint _) (.ofIsLeftAdjoint _) (.ofIsRightAdjoint _)
    (.ofIsRightAdjoint _) (fun _ hV ↦ .of_full_of_faithful_of_isZero (Adic.IsModule ℓ).ι _
      ((isZero_restriction_systemImage ((Adic.IsModule ℓ).ι.map_isZero hV)).of_iso
        ((Weil.restriction F U _).mapIso ((adicDirectImageIso F hφ E).app _))))
      (adicRestrictionIso hφ F E U)

/-- The derived direct image of `ℓ`-adic systems commutes with the restriction to open
substacks. -/
theorem nonempty_derivedDirectImage_restriction_iso :
    Nonempty ((adicInverseImage F hφ E).rightAdjoint.rightDerivedFunctorPlus ⋙
      (Adic.restriction F E U).mapDerivedPlus ≅
        (Adic.restriction F E (openPreimage φ U)).mapDerivedPlus ⋙
          (adicInverseImage F (hφ.openMap U) E).rightAdjoint.rightDerivedFunctorPlus) := by
  have := (Adjunction.ofIsLeftAdjoint
    (adicInverseImage F (hφ.openMap U) E)).rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso (adicDirectImageRestrictionIso F hφ U E)
    fun X _ ↦ Injective.injective_of_adjoint (.ofIsRightAdjoint (Adic.restriction F E _)) X

end FurtherNotions.WebsterWilliamson
