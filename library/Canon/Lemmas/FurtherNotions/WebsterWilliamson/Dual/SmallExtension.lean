import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Extension by zero from a small site over an object

Let `i` be a flat functor from a site `E` to the objects over an object `X` of a site. The
restriction of sheaves of modules to `E` has an exact left adjoint, the extension by zero. An
example is the small étale site of a scheme, as a part of the lisse-étale site.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extendSheaf R i J K`: the extension by zero.
* `FurtherNotions.WebsterWilliamson.extendSheafAdjunction`: it is left adjoint to the restriction.
-/

open CategoryTheory Limits Functor Opposite

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] [HasFiniteLimits H] (L : C ⥤ D)
  [∀ X, HasColimitsOfShape (CostructuredArrow L X) H]
  [∀ X, HasExactColimitsOfShape (CostructuredArrow L X) H]

/-- Left Kan extensions preserve monomorphisms, if the colimits in the values are exact. -/
instance : (L.lan : (C ⥤ H) ⥤ (D ⥤ H)).PreservesMonomorphisms where
  preserves {F G} φ hφ := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun X ↦ ?_
    let hX (K : C ⥤ H) := L.isPointwiseLeftKanExtensionLeftKanExtensionUnit K X
    let e (K : C ⥤ H) : (L.leftKanExtension K).obj X ≅ colimit (CostructuredArrow.proj L X ⋙ K) :=
      (hX K).coconePointUniqueUpToIso (colimit.isColimit _)
    have he (K : C ⥤ H) (Y : CostructuredArrow L X) : (L.leftKanExtensionUnit K).app Y.left ≫
        (L.leftKanExtension K).map Y.hom ≫ (e K).hom =
          colimit.ι (CostructuredArrow.proj L X ⋙ K) Y :=
      (Category.assoc _ _ _).symm.trans
        ((hX K).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) Y)
    let ψ : CostructuredArrow.proj L X ⋙ F ⟶ CostructuredArrow.proj L X ⋙ G :=
      Functor.whiskerLeft _ φ
    have hψ : Mono ψ := @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun Y ↦
      (NatTrans.mono_iff_mono_app φ).1 hφ Y.left
    let α : L.leftKanExtension F ⟶ L.leftKanExtension G := L.lan.map φ
    have hα (Y : C) : (L.leftKanExtensionUnit F).app Y ≫ α.app (L.obj Y) =
        φ.app Y ≫ (L.leftKanExtensionUnit G).app Y :=
      (congr_app (L.lanUnit.naturality φ) Y).symm
    have h : α.app X ≫ (e G).hom = (e F).hom ≫ colim.map ψ := by
      refine (hX F).hom_ext fun Y ↦ ?_
      change ((L.leftKanExtensionUnit F).app Y.left ≫ (L.leftKanExtension F).map Y.hom) ≫
        α.app X ≫ (e G).hom = ((L.leftKanExtensionUnit F).app Y.left ≫
          (L.leftKanExtension F).map Y.hom) ≫ (e F).hom ≫ colimMap ψ
      rw [Category.assoc, Category.assoc, α.naturality_assoc, reassoc_of% hα, he,
        reassoc_of% he]
      exact (ι_colimMap ψ Y).symm
    have hm : Mono ((e F).hom ≫ colim.map ψ) := inferInstance
    rw [← h] at hm
    exact mono_of_mono (α.app X) (e G).hom

end

variable {C E : Type 1} [Category.{0} C] [Category.{0} E] {X : C}

section

variable (X) (Y : Cᵒᵖ)

/-- The maps to `X`, as a category over `X`. -/
def pointsOver : Discrete (Y.unop ⟶ X) ⥤ CostructuredArrow (Over.forget X).op Y :=
  Discrete.functor fun f ↦ CostructuredArrow.mk (Y := op (Over.mk f)) (𝟙 _)

instance : (pointsOver X Y).Final := ⟨fun A ↦ by
  have h {f} (g : A ⟶ (pointsOver X Y).obj f) : g.left.unop.left = A.hom.unop := by
    rw [← CostructuredArrow.w g]
    exact (Category.id_comp _).symm
  have h' (T : StructuredArrow A (pointsOver X Y)) : T.right.as = A.hom.unop ≫ A.left.unop.hom :=
    (Over.w T.hom.left.unop).symm.trans (congrArg (· ≫ A.left.unop.hom) (h T.hom))
  have : Nonempty (StructuredArrow A (pointsOver X Y)) :=
    ⟨StructuredArrow.mk (Y := ⟨A.hom.unop ≫ A.left.unop.hom⟩)
      (CostructuredArrow.homMk (Over.homMk A.hom.unop : Over.mk _ ⟶ A.left.unop).op
        (Category.comp_id _))⟩
  exact zigzag_isConnected fun T T' ↦ .single (.inl ⟨StructuredArrow.homMk
    (Discrete.eqToHom ((h' T).trans (h' T').symm)) (CostructuredArrow.hom_ext _ _
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext ((h _).trans (h _).symm))))⟩)⟩

end

variable [EssentiallySmall.{0} C] [EssentiallySmall.{0} E] (R : Type) [CommRing R]

instance : EssentiallySmall.{0} (Over X) :=
  inferInstanceAs (EssentiallySmall.{0} (CostructuredArrow (𝟭 C) X))

instance (Y : Cᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (Over.forget X).op Y) (ModuleCat.{0} R) :=
  hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _

instance (Y : Cᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (Over.forget X).op Y) (ModuleCat.{0} R) :=
  hasExactColimitsOfShape_of_final _ (pointsOver X Y)

variable (i : E ⥤ Over X)

instance (Y : (Over X)ᵒᵖ) : HasColimitsOfShape (CostructuredArrow i.op Y) (ModuleCat.{0} R) :=
  hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _

instance [RepresentablyFlat i] (Y : (Over X)ᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow i.op Y) (ModuleCat.{0} R) :=
  have : IsFiltered (SmallModel.{0} (CostructuredArrow i.op Y)) :=
    .of_equivalence ((structuredArrowOpEquivalence i Y.unop).trans (equivSmallModel _))
  .of_domain_equivalence _ (equivSmallModel _).symm

variable (J : GrothendieckTopology C) (K : GrothendieckTopology E)

/-- Sheaves on a subsite over `X`, extended by zero. -/
def extendSheaf : Sheaf K (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  sheafToPresheaf K _ ⋙ (i.op.lan ⋙ (Over.forget X).op.lan) ⋙ presheafToSheaf J _

instance [RepresentablyFlat i] : (extendSheaf R i J K).PreservesMonomorphisms :=
  inferInstanceAs (sheafToPresheaf K _ ⋙ (i.op.lan ⋙ (Over.forget X).op.lan) ⋙
    presheafToSheaf J (ModuleCat.{0} R)).PreservesMonomorphisms

section

variable (e : E ⥤ C) [e.IsContinuous K J]

instance : (e.sheafPushforwardContinuous (ModuleCat.{0} R) K J).Additive where

instance : PreservesFiniteLimits (e.sheafPushforwardContinuous (ModuleCat.{0} R) K J) := by
  have : PreservesFiniteLimits (e.sheafPushforwardContinuous (ModuleCat.{0} R) K J ⋙
      sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj e.op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

instance [e.IsCocontinuous K J] :
    PreservesFiniteColimits (e.sheafPushforwardContinuous (ModuleCat.{0} R) K J) := by
  have (Y : Cᵒᵖ) : HasLimitsOfShape (StructuredArrow Y e.op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  have := (e.sheafAdjunctionCocontinuous (ModuleCat.{0} R) K J).leftAdjoint_preservesColimits
  infer_instance

end

variable [(i ⋙ Over.forget X).IsContinuous K J]

/-- The extension by zero is left adjoint to the restriction. -/
def extendSheafAdjunction : extendSheaf R i J K ⊣
    (i ⋙ Over.forget X).sheafPushforwardContinuous (ModuleCat.{0} R) K J :=
  (((i.op.lanAdjunction _).comp ((Over.forget X).op.lanAdjunction _)).comp
    (sheafificationAdjunction J (ModuleCat.{0} R))).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf K _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance : (extendSheaf R i J K).IsLeftAdjoint :=
  (extendSheafAdjunction R i J K).isLeftAdjoint

instance : (extendSheaf R i J K).Additive :=
  (extendSheafAdjunction R i J K).left_adjoint_additive

instance [RepresentablyFlat i] : PreservesFiniteLimits (extendSheaf R i J K) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun _ hS ↦
    have := hS.mono_f
    ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (extendSheaf R i J K)).1
      inferInstance _ hS).1, inferInstance⟩

end FurtherNotions.WebsterWilliamson
