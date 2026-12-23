import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExactAdjoint
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GeneratedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Mathlib.CategoryTheory.Sites.Over

/-!
# Restriction to a small site over an object

Let `i` be a functor from a small site to the objects over an object `X` of a site. The restriction
of a sheaf to `X` is the extension by zero of its restriction to the small site, if the values of
the sheaf over `X` come from those of the functor. So the maps to a complex from the restriction to
`X` of a complex of such sheaves are the maps on the small site.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.smallUnit R i J K`: the map from the restriction to the small site
  to that of the restriction to `X`, extended by zero.
* `FurtherNotions.WebsterWilliamson.bijective_smallUnit_comp_map`
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {X : C} {M L : Sheaf J (ModuleCat.{0} R)}

variable (M) in
/-- The section over an object over `X` of the restriction to `X`, extended by zero. -/
def restrictedSection {Y : C} (f : Y ⟶ X) : M.obj.obj (op Y) →ₗ[R]
    (((extendedRestriction J R).obj X).obj M).obj.obj (op Y) :=
  restrictedApp (restrictedMapsEquiv X M _ (𝟙 _)) f

theorem app_restrictedSection (ψ : ((extendedRestriction J R).obj X).obj M ⟶ L) {Y : C} (f : Y ⟶ X)
    (s : M.obj.obj (op Y)) : ψ.hom.app (op Y) (restrictedSection M f s) =
      restrictedApp (restrictedMapsEquiv X M L ψ) f s :=
  (congrArg (ψ.hom.app (op Y)) (restrictedApp_restrictedMapsEquiv (𝟙 _) f s)).trans
    (restrictedApp_restrictedMapsEquiv ψ f s).symm

theorem extendedRestriction_hom_ext {ψ ψ' : ((extendedRestriction J R).obj X).obj M ⟶ L}
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X) (s : M.obj.obj (op Y)), ψ.hom.app (op Y) (restrictedSection M f s) =
      ψ'.hom.app (op Y) (restrictedSection M f s)) : ψ = ψ' :=
  (restrictedMapsEquiv X M L).injective (NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ (app_restrictedSection ψ Y.unop.hom s).symm.trans
      ((h Y.unop.hom s).trans (app_restrictedSection ψ' Y.unop.hom s)))))

theorem extendedRestriction_map_restrictedSection (φ : M ⟶ L) {Y : C} (f : Y ⟶ X)
    (s : M.obj.obj (op Y)) : (((extendedRestriction J R).obj X).map φ).hom.app (op Y)
      (restrictedSection M f s) = restrictedSection L f (φ.hom.app (op Y) s) := by
  refine (app_restrictedSection _ f s).trans ?_
  have h := restrictedApp_extendedRestriction_map φ (𝟙 (((extendedRestriction J R).obj X).obj L)) f
    s
  rwa [Category.comp_id] at h

theorem extendedRestriction_map_app_restrictedSection {X' : C} (g : X ⟶ X') {Y : C} (f : Y ⟶ X)
    (s : M.obj.obj (op Y)) : (((extendedRestriction J R).map g).app M).hom.app (op Y)
      (restrictedSection M f s) = restrictedSection M (f ≫ g) s := by
  refine (app_restrictedSection _ f s).trans ?_
  have h := restrictedApp_extendedRestriction_map_app g
    (𝟙 (((extendedRestriction J R).obj X').obj M)) f s
  rwa [Category.comp_id] at h

end

variable {C E : Type 1} [Category.{0} C] [Category.{0} E] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} E] {X : C} (R : Type) [CommRing R] (i : E ⥤ Over X)
  (J : GrothendieckTopology C) (K : GrothendieckTopology E)
  [(i ⋙ Over.forget X).IsContinuous K J]

/-- The restriction of sheaves to a small site over an object. -/
abbrev smallRestriction : Sheaf J (ModuleCat.{0} R) ⥤ Sheaf K (ModuleCat.{0} R) :=
  (i ⋙ Over.forget X).sheafPushforwardContinuous (ModuleCat.{0} R) K J

/-- The map to the restriction to `X`, extended by zero, on the small site. -/
def smallUnit : smallRestriction R i J K ⟶
    (extendedRestriction J R).obj X ⋙ smallRestriction R i J K where
  app M := ObjectProperty.homMk (Functor.whiskerLeft i.op (restrictedMapsEquiv X M _ (𝟙 _)))
  naturality _ _ φ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦
      (extendedRestriction_map_restrictedSection φ (i.obj A.unop).hom s).symm)))

/-- The map from the extension by zero of the restriction to the small site to that of the
restriction to `X`. -/
def smallCounit :
    smallRestriction R i J K ⋙ extendSheaf R i J K ⟶ (extendedRestriction J R).obj X :=
  Functor.whiskerRight (smallUnit R i J K) _ ≫
    Functor.whiskerLeft ((extendedRestriction J R).obj X) (extendSheafAdjunction R i J K).counit

theorem unit_comp_smallCounit (M : Sheaf J (ModuleCat.{0} R)) :
    (extendSheafAdjunction R i J K).unit.app ((smallRestriction R i J K).obj M) ≫
      (smallRestriction R i J K).map ((smallCounit R i J K).app M) = (smallUnit R i J K).app M :=
  ((extendSheafAdjunction R i J K).homEquiv_unit (f := (smallCounit R i J K).app M)).symm.trans
    (((extendSheafAdjunction R i J K).homEquiv _ _).symm_apply_eq.1
      ((extendSheafAdjunction R i J K).homEquiv_counit (g := (smallUnit R i J K).app M))).symm

variable {R i J}

omit [EssentiallySmall.{0} E] in
theorem bijective_comp_smallRestriction_map [RepresentablyFlat i] {M : Sheaf J (ModuleCat.{0} R)}
    (hM : IsGeneratedBy (J.over X) i ((Over.forget X).op ⋙ M.obj)) (L : Sheaf J (ModuleCat.{0} R)) :
    Function.Bijective fun f : ((extendedRestriction J R).obj X).obj M ⟶ L ↦
      (smallUnit R i J K).app M ≫ (smallRestriction R i J K).map f := by
  have hL : Presieve.IsSheaf (J.over X) (((Over.forget X).op ⋙ L.obj) ⋙ forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _)
      ((Over.forget X).op_comp_isSheaf _ J L))
  have h₁ := (bijective_whiskerLeft hM hL).comp (restrictedMapsEquiv X M L).bijective
  refine (Function.Bijective.of_comp_iff' (f := fun g : (smallRestriction R i J K).obj M ⟶
    (smallRestriction R i J K).obj L ↦ g.hom) ⟨fun _ _ ↦ ObjectProperty.hom_ext _, fun g ↦
      ⟨ObjectProperty.homMk g, rfl⟩⟩ _).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f ↦ ?_)) h₁
  exact NatTrans.ext (funext fun A ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    (app_restrictedSection f (i.obj A.unop).hom s).symm))

theorem isIso_smallCounit [RepresentablyFlat i] {M : Sheaf J (ModuleCat.{0} R)}
    (hM : IsGeneratedBy (J.over X) i ((Over.forget X).op ⋙ M.obj)) :
    IsIso ((smallCounit R i J K).app M) := by
  refine (isIso_iff_coyoneda_map_bijective _).2 fun L ↦ ?_
  refine (Function.Bijective.of_comp_iff'
    ((extendSheafAdjunction R i J K).homEquiv _ L).bijective _).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f ↦ ?_))
    (bijective_comp_smallRestriction_map K hM L)
  refine .trans ?_ ((extendSheafAdjunction R i J K).homEquiv_naturality_right _ f).symm
  exact congrArg (· ≫ (smallRestriction R i J K).map f)
    ((unit_comp_smallCounit R i J K M).symm.trans
      ((extendSheafAdjunction R i J K).homEquiv_unit _ _ _).symm)

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf K (ModuleCat.{0} R))]
  [PreservesFiniteColimits (smallRestriction R i J K)]

theorem bijective_smallUnit_comp_map [RepresentablyFlat i] {M : Plus (Sheaf J (ModuleCat.{0} R))}
    (hM : ∀ n, IsGeneratedBy (J.over X) i
      ((Over.forget X).op ⋙ ((Plus.homologyFunctor _ n).obj M).obj))
    (L : Plus (Sheaf J (ModuleCat.{0} R))) : Function.Bijective
      fun f : ((extendedRestriction J R).obj X).mapDerivedPlus.obj M ⟶ L ↦
        (NatTrans.mapDerivedPlus (smallUnit R i J K)).app M ≫ (((extendedRestriction J R).obj
          X).mapDerivedPlusComp (smallRestriction R i J K)).hom.app M ≫
            (smallRestriction R i J K).mapDerivedPlus.map f :=
  bijective_comp_map (extendSheafAdjunction R i J K) _ _ _ _ (unit_comp_smallCounit R i J K)
    (fun n ↦ isIso_smallCounit K (hM n)) L

end FurtherNotions.WebsterWilliamson
