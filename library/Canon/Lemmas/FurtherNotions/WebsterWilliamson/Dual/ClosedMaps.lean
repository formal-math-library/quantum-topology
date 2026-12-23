import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedGeneration
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedSheaves
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothInverseImage

/-!
# Sheaves of maps and direct images from closed substacks

The sheaves `Ext^j(K, L)` of complexes on a closed substack commute with direct images, if the
cohomology sheaves of `K` are compatible with inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_sheafMaps_directImage_iso`
-/

open CategoryTheory Limits Opposite DerivedCategory StatementNotions.EtaleCohomology WebsterWilliamson
  QuotientStack QuotientStack.Chart Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Sites

variable {R : Type} [CommRing R] {A A' : Type*} [Category* A] [Category* A'] [Preadditive A]
  [Preadditive A'] [Linear R A] [Linear R A'] {V : A ⥤ A'} [V.Additive] [V.Linear R]
  [LocallySmall.{0} A] [LocallySmall.{0} A'] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  [EssentiallySmall.{0} C] [EssentiallySmall.{0} C'] {v : C' ⥤ C} {F : C ⥤ A ⥤ A}
  {F' : C' ⥤ A' ⥤ A'} (τ : ∀ W, V ⋙ F'.obj W ⟶ F.obj (v.obj W) ⋙ V)
  (hτ : ∀ ⦃W W' : C'⦄ (g : W ⟶ W') K,
    (F'.map g).app (V.obj K) ≫ (τ W').app K = (τ W).app K ≫ V.map ((F.map (v.map g)).app K))
  {K L : A} (h : ∀ W, Function.Bijective
    fun f : (F.obj (v.obj W)).obj K ⟶ L ↦ (τ W).app K ≫ V.map f)
  {J' : GrothendieckTopology C'} {J : GrothendieckTopology C}
  {T : Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J' (ModuleCat.{0} R)}

/-- The sheaves of the maps to an object, and to its value under a linear functor. -/
def mapsSheafIso (e : (presheafToSheaf J' _).obj (v.op ⋙ ((mapsPresheaf R F).obj L).obj (op K)) ≅
    T.obj ((presheafToSheaf J _).obj (((mapsPresheaf R F).obj L).obj (op K)))) :
    ((mapsSheaf J' R F').obj (V.obj L)).obj (op (V.obj K)) ≅
      T.obj (((mapsSheaf J R F).obj L).obj (op K)) :=
  (presheafToSheaf J' _).mapIso ((mapsPresheafIso τ ((Functor.const (Discrete Unit)).obj K) hτ
    fun _ ↦ h).app (op ⟨⟨⟩⟩)).symm ≪≫ e

end Sites

section Restriction

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {R : Type} [CommRing R] {v : D ⥤ C} {J' : GrothendieckTopology D}
  {J : GrothendieckTopology C} [v.IsContinuous J' J]
  [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))] [HasDerivedCategory (Sheaf J' (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  [LocallySmall.{0} (Plus (Sheaf J' (ModuleCat.{0} R)))]
  [PreservesFiniteColimits (sitePullback R v J' J)] {K L : Plus (Sheaf J (ModuleCat.{0} R))}

/-- Restriction along a continuous functor commutes with the sheaf of the maps between complexes, if
it keeps the maps from the restrictions of the first complex and commutes with sheafification. -/
theorem nonempty_sheafMaps_sitePullback_iso (h : ∀ W, Function.Bijective
      fun f : ((extendedRestriction J R).obj (v.obj W)).mapDerivedPlus.obj K ⟶ L ↦
        (exchangeMap (restrictedSquare R v J' J W)).app K ≫
          (sitePullback R v J' J).mapDerivedPlus.map f)
    (h' : ∀ P : Cᵒᵖ ⥤ ModuleCat.{0} R,
      (∀ X, IsZero (((extendedRestriction J R).obj X).mapDerivedPlus.obj K) →
        Subsingleton (P.obj (op X))) → Nonempty ((presheafToSheaf J' _).obj (v.op ⋙ P) ≅
          (sitePullback R v J' J).obj ((presheafToSheaf J _).obj P))) :
    Nonempty (((sheafMaps J' R).obj ((sitePullback R v J' J).mapDerivedPlus.obj L)).obj
        (op ((sitePullback R v J' J).mapDerivedPlus.obj K)) ≅
      (sitePullback R v J' J).obj (((sheafMaps J R).obj L).obj (op K))) := by
  obtain ⟨e⟩ := h' (((mapsPresheaf R (derivedFamily (extendedRestriction J R))).obj L).obj (op K))
    fun X hX ↦ @Equiv.subsingleton _ _ (mapsToEquiv R).symm.toEquiv ⟨hX.eq_of_src⟩
  have e₁ : sheafMaps J R = mapsSheaf J R (derivedFamily (extendedRestriction J R)) := rfl
  have e₂ : sheafMaps J' R = mapsSheaf J' R (derivedFamily (extendedRestriction J' R)) := rfl
  rw [e₁, e₂]
  exact ⟨mapsSheafIso (F := derivedFamily (extendedRestriction J R))
    (F' := derivedFamily (extendedRestriction J' R))
    (fun W ↦ exchangeMap (restrictedSquare R v J' J W))
    (fun _ _ g K ↦ exchangeMap_naturality _ _ _ _ (fun _ ↦ restrictedSquare_naturality g _) K) h e⟩

end Restriction

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A presheaf is generated over a chart by the étale schemes over it, if its values come from étale
charts. -/
theorem isGeneratedBy_smallCharts {P : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R}
    (h : ∀ ⦃q p : Chart S F⦄ (f : q ⟶ p), IsGeneratedAlong P f) (W : Chart S F) :
    IsGeneratedBy ((etaleTopology S F).over W) (smallCharts W) ((Over.forget W).op ⋙ P) :=
  isGeneratedBy_smallCharts_comp (𝟭 _)
    (fun _ r g hg ↦ ⟨r, g, Iso.refl r, hg, Category.id_comp g⟩) h W

/-- The restriction of a sheaf to an empty chart, extended by zero, is zero. -/
theorem isZero_extendedRestriction (r : Chart S F) [Subsingleton r.ring] (X : WeilSheaf S F R) :
    IsZero (((extendedRestriction (etaleTopology S F) R).obj r).obj X) := by
  refine (IsZero.iff_id_eq_zero _).2 ((restrictedMapsEquiv r X _).injective
    (NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))))
  have : Subsingleton ((Over.forget r).obj Z.unop).ring :=
    Z.unop.hom.algHom.toRingHom.codomain_trivial
  exact (subsingleton_section _).elim _ _

variable (E : Equations S)

/-- The closed parts of charts for equations. -/
def closedPartsClosedChart : ClosedParts (E.closedChart F) where
  functions q := Ideal.Quotient.mk (E.ideal q.point)
  surjective _ := Ideal.Quotient.mk_surjective
  map_functions _ _ := rfl
  ker_le f :=
    (Ideal.mk_ker.le.trans (E.map_ideal_point f).ge).trans (Ideal.map_mono Ideal.mk_ker.ge)
  level_obj _ := rfl

instance : PreservesFiniteColimits (sitePullback R (E.closedChart F) (etaleTopology S F)
    (etaleTopology E.closedStack F)) :=
  inferInstanceAs (PreservesFiniteColimits (E.directImage F R))

variable [HasDerivedCategory (WeilSheaf S F R)] [HasDerivedCategory (WeilSheaf E.closedStack F R)]

/-- **Sheaves of maps commute with direct images from closed substacks**, if the cohomology sheaves
of the first complex are compatible with inverse images. -/
theorem nonempty_sheafMaps_directImage_iso {K : Plus (WeilSheaf E.closedStack F R)}
    (hK : ∀ n l, IsCartesian _ F R (levelSheaf ((Plus.homologyFunctor _ n).obj K) l))
    (L : Plus (WeilSheaf E.closedStack F R)) :
    Nonempty (((sheafMaps (etaleTopology S F) R).obj ((E.directImage F R).mapDerivedPlus.obj L)).obj
        (op ((E.directImage F R).mapDerivedPlus.obj K)) ≅
      (E.directImage F R).obj (((sheafMaps (etaleTopology E.closedStack F) R).obj L).obj
        (op K))) := by
  refine nonempty_sheafMaps_sitePullback_iso (v := E.closedChart F) (fun W ↦ ?_) fun P hP ↦
    E.nonempty_presheafToSheaf_closedChart_iso P fun r _ ↦ hP r ((isZero_iff_homology _).2 fun n ↦
      (isZero_extendedRestriction r _).of_iso
        ((((extendedRestriction (etaleTopology E.closedStack F) R).obj r).mapDerivedPlusHomologyIso
          n).app K))
  have := (closedPartsClosedChart (F := F) E).representablyFlat W
  have h (n) ⦃q p : Chart E.closedStack F⦄ (f : q ⟶ p) := isGeneratedAlong_of_isCartesian (hK n) f
  have : HasDerivedCategory (Sheaf (smallTopology W) (ModuleCat.{0} R)) := .standard _
  exact bijective_restrictedSquare (smallTopology W) (smallCharts W)
    (fun n ↦ isGeneratedBy_closedChart (h n) W) (fun n ↦ isGeneratedBy_smallCharts
      (fun _ _ ↦ isGeneratedAlong_closedChart (h n) fun _ _ ↦ subsingleton_section _) W) L

end FurtherNotions.WebsterWilliamson
