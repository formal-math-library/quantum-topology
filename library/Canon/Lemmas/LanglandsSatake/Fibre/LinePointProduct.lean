/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.LineProjection
import Canon.Lemmas.LanglandsSatake.Fibre.SliceFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SliceProductFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SliceProductGysin

/-!
# Fibres of the families of products at slices

Products with the modules of a second variety `Y` that carry the cuts of a family turn its fibre
at a slice into that of the family of products. Over the product `Z` of `X` with a line the needed
bijection of classes holds, as `Z × Y` is again the product of `X × Y` with the line.

## Main definitions

* `LanglandsSatake.ProductFibre.ofCutSource`: the fibre of products from a cut of the source.
* `LanglandsSatake.sliceProductFibre`: the same at a slice, for products carrying the cuts.

## Main results

* `LanglandsSatake.bijective_comp_sliceProductFibre_cls`
* `LanglandsSatake.bijective_comp_mapExactFunctor_pointProduct`
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Exchange

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {P : C₁₀ ⥤ C₁} {P' : D₀ ⥤ D}
  {P₁ P₂ C : C₁ ⥤ C₁} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C₁} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π₁ : P₁ ⟶ C)
  {Q₁ Q₂ C' : D ⥤ D} [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁]
  [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂]
  [(P' ⋙ C').Additive] [(P' ⋙ C').Linear k] [PreservesFiniteLimits (P' ⋙ C')]
  [PreservesFiniteColimits (P' ⋙ C')]
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π₁' : Q₁ ⟶ C')
  (π : P ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj P')
  (lam : C ⋙ B ≅ B ⋙ (Functor.whiskeringRight C₂ D D).obj C')
  {O X' : C₁} {O₀ X₀' : C₁₀} (F : FactorFibre.{t, w} k O X' O₀ X₀') (eF : F.push ⟶ P ⋙ C)
  {N N' : C₂} (θ₁ : C.obj X' ⟶ F.push.obj X₀')
  (hF : F.cls = (cutClass hP π₁ X').comp (Ext.mk₀ θ₁) (add_zero 1))
  [EnoughInjectives D₀] [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  {N N' : C₂} (θ₁ : C.obj X' ⟶ F.push.obj X₀')
  (hF : F.cls = (cutClass hP π₁ X').comp (Ext.mk₀ θ₁) (add_zero 1))
  (hcut : ∀ K, ((cutClass hP π₁ K).mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app K).app N)) (add_zero 1) =
    cutClass hQ π₁' ((B.obj K).obj N))
  (u : O ⟶ P.obj O₀)
  (hγ₁ : F.γ.comp (Ext.mk₀ (eF.app O₀)) (add_zero 1) =
    (Ext.mk₀ u).comp (cutClass hP π₁ (P.obj O₀)) (zero_add 1))
  (hF₁ : ∀ m, Function.Bijective fun y : Ext.{w} ((B₀.obj O₀).obj N) ((B₀.obj X₀').obj N') m =>
    (Ext.mk₀ ((B.flip.obj N).map u ≫ (π.hom.app O₀).app N)).comp (y.mapExactFunctor P')
      (zero_add m))
  (hcut₁ : ∀ m, Function.Bijective fun x : Ext.{w} ((B.obj O).obj N)
    (P'.obj ((B₀.obj X₀').obj N')) m => x.comp (cutClass hQ π₁' _) rfl)

/-- **A fibre of the family of products** over one of the first object whose class is a cut of the
inverse image of the source. -/
def ProductFibre.ofCutSource : ProductFibre.{t, w} k B B₀ F N N' :=
  ProductFibre.ofExchange hP π₁ hQ π₁' π lam F eF θ₁ hF (hcut X') fun m =>
    bijective_gysinClass_exchange hP π₁ hQ π₁' π lam eF u F.γ hγ₁ (hcut _) (hF₁ m) (hcut₁ m)

omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] [∀ X, (B₀.obj X).Linear k]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)] in
/-- Following by its class is bijective where following by the cut of the product is. -/
theorem ProductFibre.bijective_comp_ofCutSource_cls [IsIso θ₁] [IsIso eF] (m : ℕ)
    (h : Function.Bijective fun x : Ext.{w} ((B.obj O).obj N) ((B.obj X').obj N') m =>
      x.comp (cutClass hQ π₁' _) rfl) :
    Function.Bijective fun x : Ext.{w} ((B.obj O).obj N) ((B.obj X').obj N') m =>
      x.comp ((ProductFibre.ofCutSource hP π₁ hQ π₁' π lam F eF θ₁ hF hcut u hγ₁ hF₁ hcut₁).cls N')
        rfl := by
  have : IsIso (cutComparison π lam (θ₁ ≫ eF.app X₀')) := by
    unfold cutComparison
    infer_instance
  exact bijective_comp_cutClass_iso hQ π₁'
    (asIso ((cutComparison π lam (θ₁ ≫ eF.app X₀')).app N')) h

end Exchange

section Point

open AlgebraicGeometry DerivedCategory DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

section Slices

variable {k : Type u} [Field k] [CharZero k] {Z₁ X₁ Y₁ W W₀ : Over (Spec (CommRingCat.of k))}
  [Smooth Z₁.hom] [Smooth X₁.hom] [Smooth Y₁.hom] [Smooth W.hom] [Smooth W₀.hom]
  {B : SheafOfModules.{u} (differentialOperatorSheaf Z₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W)}
  [∀ L, (B.obj L).Additive] [∀ L, (B.obj L).Linear k]
  [∀ L, PreservesFiniteLimits (B.obj L)] [∀ L, PreservesFiniteColimits (B.obj L)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, (B.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  {B₀ : SheafOfModules.{u} (differentialOperatorSheaf X₁) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W₀)}
  [∀ L, (B₀.obj L).Additive] [∀ L, (B₀.obj L).Linear k]
  [∀ L, PreservesFiniteLimits (B₀.obj L)] [∀ L, PreservesFiniteColimits (B₀.obj L)]
  [∀ N, (B₀.flip.obj N).Additive] [∀ N, (B₀.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B₀.flip.obj N)] [∀ N, PreservesFiniteColimits (B₀.flip.obj N)]
  {p : Z₁ ⟶ X₁} {g : W ⟶ W₀}
  (π : modulePullback p ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback g))
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  {s : Γ(Z₁.left, ⊤)} [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p s).Linear k]
  {s' : Γ(W.left, ⊤)} [(modulePullback g ⋙ cutTarget s').Additive]
  [(modulePullback g ⋙ cutTarget s').Linear k]
  [PreservesFiniteLimits (modulePullback g ⋙ cutTarget s')]
  [PreservesFiniteColimits (modulePullback g ⋙ cutTarget s')]
  (lam : cutTarget s ⋙ B ≅ B ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget s'))
  {K : SheafOfModules.{u} (differentialOperatorSheaf Z₁)}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
  (θ : (cutTarget s).obj K ≅ (sliceImage p s).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl))
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y₁)}
  (hlam : ∀ L, ((cut.{u} s L).mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app L).app N)) (add_zero 1) = cut s' ((B.obj L).obj N))
  (hp : ∀ m, Function.Bijective fun y : Ext.{u} ((B₀.obj (structureModule X₁)).obj N)
      ((B₀.obj M).obj N') m =>
    (Ext.mk₀ ((B.flip.obj N).map (transferPullbackEvalIso p).inv ≫
      (π.hom.app (structureModule X₁)).app N)).comp (y.mapExactFunctor (modulePullback g))
        (zero_add m))
  (hcut : ∀ m, Function.Bijective fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N)
    ((modulePullback g).obj ((B₀.obj M).obj N')) m => x.comp (cut s' _) rfl)

/-- **A fibre of the family of products at a slice**, the products carrying the cuts. -/
def sliceProductFibre :
    ProductFibre.{u, u} k B B₀ (sliceFactorFibre p s θ hγ) N N' :=
  ProductFibre.ofCutSource (shortExact_localisationSequence s) (cutProjection s)
    (shortExact_localisationSequence s') (cutProjection s') π lam (sliceFactorFibre p s θ hγ)
    (𝟙 (sliceImage p s)) θ.hom rfl hlam (transferPullbackEvalIso p).inv (Ext.comp_mk₀_id _)
    hp hcut

omit [Smooth Y₁.hom] [Smooth W₀.hom] [∀ L, (B.obj L).Linear k] [∀ N, (B.flip.obj N).Linear k]
  [∀ L, (B₀.obj L).Linear k] [∀ N, (B₀.flip.obj N).Additive] [∀ N, (B₀.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B₀.flip.obj N)] [∀ N, PreservesFiniteColimits (B₀.flip.obj N)] in
/-- Following by its class is bijective where following by the cut of the product is. -/
theorem bijective_comp_sliceProductFibre_cls (m : ℕ)
    (h : Function.Bijective fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N)
      ((B.obj K).obj N') m => x.comp (cut s' _) rfl) :
    Function.Bijective fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N)
      ((B.obj K).obj N') m =>
        x.comp ((sliceProductFibre π lam θ hγ hlam hp hcut).cls N') rfl :=
  have : @IsIso _ _ _ ((sliceFactorFibre p s θ hγ).push.obj M) θ.hom := θ.isIso_hom
  have : @IsIso _ _ (sliceFactorFibre p s θ hγ).push (modulePullback p ⋙ cutTarget s)
      (𝟙 (sliceImage p s)) := IsIso.id _
  ProductFibre.bijective_comp_ofCutSource_cls (shortExact_localisationSequence s)
    (cutProjection s) (shortExact_localisationSequence s') (cutProjection s') π lam
    (sliceFactorFibre p s θ hγ) (𝟙 (sliceImage p s)) θ.hom rfl hlam
    (transferPullbackEvalIso p).inv (Ext.comp_mk₀_id _) hp hcut m h

end Slices

/-- The classes along a map cartesian over the line, its spaces spelled as `V` and `V₀`. -/
private theorem bijective_comp_mapExactFunctor_line_of_eq {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k]
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {V V₀ : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth V₀.hom]
    {W W₀ : SmoothVariety k} (hW : W.obj = V) (hW₀ : W₀.obj = V₀) {g : W ⟶ W₀} {P : V ⟶ V₀}
    (hP : HEq g.hom P) {r : W ⟶ affineLineVariety}
    (Hr : IsPullback (toSchemeHom r) (toSchemeHom g) (toSchemeHom (toPoint affineLineVariety))
      (toSchemeHom (toPoint W₀)))
    [PreservesFiniteLimits (modulePullback P)] [PreservesFiniteColimits (modulePullback P)]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf V₀)} (hA : IsHolonomicDModule A)
    (hB : IsHolonomicDModule B) {O : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (a : O ⟶ (modulePullback P).obj A) [IsIso a] (m : ℕ) :
    Function.Bijective fun y : Ext.{u} A B m =>
      (Ext.mk₀ a).comp (y.mapExactFunctor (modulePullback P)) (zero_add m) := by
  subst hW hW₀
  cases hP
  exact bijective_comp_mapExactFunctor_of_isPullback_line Hr holonomicPreservation hA hB a m

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z X Y : SmoothVariety k}
  [Smooth (Z.obj ⨯ Y.obj).hom] [Smooth (X.obj ⨯ Y.obj).hom] {p : Z ⟶ X}
  {q : Z ⟶ affineLineVariety}
  (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
    (toSchemeHom (toPoint X)))

omit [Smooth (Z.obj ⨯ Y.obj).hom] [Smooth (X.obj ⨯ Y.obj).hom] in
include H in
/-- Inverse images along products with the line are bijective on classes of holonomic products. -/
theorem bijective_comp_mapExactFunctor_pointProduct
    [PreservesFiniteLimits (modulePullback (prod.map p.hom (𝟙 Y.obj)))]
    [PreservesFiniteColimits (modulePullback (prod.map p.hom (𝟙 Y.obj)))]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj))}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B)
    {O : SheafOfModules.{u} (differentialOperatorSheaf (Z.obj ⨯ Y.obj))}
    (a : O ⟶ (modulePullback (prod.map p.hom (𝟙 Y.obj))).obj A) [IsIso a] (m : ℕ) :
    Function.Bijective fun y : Ext.{u} A B m =>
      (Ext.mk₀ a).comp (y.mapExactFunctor (modulePullback (prod.map p.hom (𝟙 Y.obj))))
        (zero_add m) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have : Smooth (Z.obj ⨯ Y.obj).hom := (prodVariety Z Y).property.1
  have : Smooth (X.obj ⨯ Y.obj).hom := (prodVariety X Y).property.1
  exact bijective_comp_mapExactFunctor_line_of_eq (W := prodVariety Z Y) (W₀ := prodVariety X Y)
    (V := Z.obj ⨯ Y.obj) (V₀ := X.obj ⨯ Y.obj) (P := prod.map p.hom (𝟙 Y.obj)) rfl rfl
    (g := prodVarietyMap p Y) HEq.rfl (isPullback_lineProjection_prodVarietyMap H Y) hA hB a m

omit [IsAlgClosed k] [Smooth (Z.obj ⨯ Y.obj).hom] in
include H in
/-- The inverse image along the products with the line is exact. -/
theorem exact_modulePullback_pointProduct :
    PreservesFiniteLimits (modulePullback (prod.map p.hom (𝟙 Y.obj))) ∧
      PreservesFiniteColimits (modulePullback (prod.map p.hom (𝟙 Y.obj))) := by
  have : Smooth (prod.map p.hom (𝟙 Y.obj)).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_lineProjection_prodVarietyMap H Y)
      affineLineVariety.property.1
  exact ⟨preservesFiniteLimits_transferPullback _, preservesFiniteColimits_transferPullback _⟩

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
  [PreservesFiniteLimits (modulePullback (prod.map p.hom (𝟙 Y.obj)))]
  [PreservesFiniteColimits (modulePullback (prod.map p.hom (𝟙 Y.obj)))]
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (hN : IsHolonomicDModule N) (hN' : IsHolonomicDModule N')

include H hM hN hN' in
/-- Inverse image is bijective on the classes of the products of the sources and the modules. -/
theorem bijective_comp_mapExactFunctor_externalProduct (m : ℕ) :
    Function.Bijective fun y : Ext.{u}
        (((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj N)
        (((externalProduct X.obj Y.obj).obj M).obj N') m =>
      (Ext.mk₀ (((externalProduct Z.obj Y.obj).flip.obj N).map
          (transferPullbackEvalIso p.hom).inv ≫
        ((externalProductBaseExchange p.hom).hom.app (structureModule X.obj)).app N)).comp
          (y.mapExactFunctor (modulePullback (prod.map p.hom (𝟙 Y.obj)))) (zero_add m) :=
  bijective_comp_mapExactFunctor_pointProduct H
    (isHolonomicDModule_externalProduct (prodVariety X Y).property.1
      isHolonomicDModule_structureModule hN)
    (isHolonomicDModule_externalProduct (prodVariety X Y).property.1 hM hN') _ m

end Point

end LanglandsSatake

end
