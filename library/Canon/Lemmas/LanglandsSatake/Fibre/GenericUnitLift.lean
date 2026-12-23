/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.LineProjection
import Canon.Lemmas.LanglandsSatake.Fibre.SliceExchange

/-!
# Every unit of a moved source comes from the fibre

Let inverse image along the retraction of a family be bijective on maps of holonomic modules, as it
is for a projection from a product with the line. Then every isomorphism from the source of a fibre
to a moved source carries the class of the one to the moved class of the other, read through an
isomorphism of the sources on the fibre.

## Main results

* `LanglandsSatake.exists_iso_map_eq`: isomorphisms lift along a functor bijective on maps.
* `LanglandsSatake.bijective_map_modulePullback_of_isPullback_line`: the case of the line.
* `LanglandsSatake.exists_iso_slicePushExchange_of_iso`: the lift of a unit.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

/-- **Isomorphisms lift** along a functor bijective on the maps between two objects. -/
theorem exists_iso_map_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {M N : C}
    (hMN : Function.Surjective fun f : M ⟶ N => F.map f)
    (hNM : Function.Surjective fun f : N ⟶ M => F.map f)
    (hM : Function.Injective fun f : M ⟶ M => F.map f)
    (hN : Function.Injective fun f : N ⟶ N => F.map f) (w : F.obj M ⟶ F.obj N) [IsIso w] :
    ∃ v : M ⟶ N, IsIso v ∧ F.map v = w := by
  obtain ⟨v, hv⟩ := hMN w
  obtain ⟨v', hv'⟩ := hNM (inv w)
  dsimp only at hv hv'
  exact ⟨v, ⟨v', hM (by simp [hv, hv']), hN (by simp [hv, hv'])⟩, hv⟩

/-- The class of a fibre moves along any map of sources over one of the fibres. -/
theorem precomp_cutPullback {C C₀ D D₀ : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    [Category* C₀] [Category* D] [Abelian D] [HasExt.{w'} D] [Category* D₀] {P₁ P₂ T : C ⥤ C}
    {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C} {z : ∀ K, i.app K ≫ p.app K = 0}
    (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π₁ : P₁ ⟶ T)
    {Q₁ Q₂ T' : D ⥤ D} {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
    (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π₁' : Q₁ ⟶ T')
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {G₀ : C₀ ⥤ D₀} {P : C₀ ⥤ C} {P' : D₀ ⥤ D} (μ : P ⋙ G ≅ G₀ ⋙ P') (κ : T ⋙ G ⟶ G ⋙ T')
    {j : C₀ ⥤ C} (eF : j ⟶ P ⋙ T) {O : C} {O₀ : C₀} (e : O ⟶ P.obj O₀)
    (γ : Ext.{w} O (j.obj O₀) 1)
    (hγ : γ.comp (Ext.mk₀ (eF.app O₀)) (add_zero 1) =
      (Ext.mk₀ e).comp (cutClass hP π₁ (P.obj O₀)) (zero_add 1))
    (hκ : ((cutClass hP π₁ (P.obj O₀)).mapExactFunctor G).comp (Ext.mk₀ (κ.app (P.obj O₀)))
      (add_zero 1) = cutClass hQ π₁' (G.obj (P.obj O₀)))
    {O' : D} {O₀' : D₀} (a : O' ⟶ P'.obj O₀') (v : O₀' ⟶ G₀.obj O₀) (u : O' ⟶ G.obj O)
    (hu : u ≫ G.map e ≫ μ.hom.app O₀ = a ≫ P'.map v) :
    ((Ext.mk₀ a).comp (cutClass hQ π₁' (P'.obj O₀')) (zero_add 1)).comp
        (Ext.mk₀ ((P' ⋙ T').map v)) (add_zero 1) =
      (Ext.mk₀ u).comp ((γ.mapExactFunctor G).comp
        (Ext.mk₀ ((cutPullback G μ κ eF).app O₀)) (add_zero 1)) (zero_add 1) := by
  rw [mapExactFunctor_cutPullback hP π₁ hQ π₁' G μ κ eF e γ hγ hκ]
  refine (Ext.comp_assoc (Ext.mk₀ a) _ _ (zero_add 1) (add_zero 1) (by omega)).trans ?_
  refine (congrArg (fun q => (Ext.mk₀ a).comp q (zero_add 1))
    (cutClass_naturality hQ π₁' (P'.map v)).symm).trans ?_
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
  exact congrArg (fun f => (Ext.mk₀ f).comp (cutClass hQ π₁' (P'.obj (G₀.obj O₀))) (zero_add 1))
    hu.symm

section Push

variable {k : Type u} [Field k] [CharZero k] {X X' Z Z' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth X'.hom] [Smooth Z.hom] [Smooth Z'.hom]
  {p : Z ⟶ X} {p' : Z' ⟶ X'} {g : Z' ⟶ Z} {g₀ : X' ⟶ X} (h : g ≫ p = p' ≫ g₀)
  {s : Γ(Z.left, ⊤)} {s' : Γ(Z'.left, ⊤)} (hs : g.left.appTop s = s')
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z'))]
  [(modulePullback g).Additive] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]
  {j : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {j' : SheafOfModules.{u} (differentialOperatorSheaf X') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z')}
  (e : j ≅ sliceImage p s) (e' : j' ≅ sliceImage p' s')
  {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {O' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  (a₁ : O ⟶ (modulePullback p).obj O₀) [IsIso a₁]
  (γ : Ext.{w} O (j.obj O₀) 1)
  (hγ : γ.comp (Ext.mk₀ (e.hom.app O₀)) (add_zero 1) =
    (Ext.mk₀ a₁).comp (cut s ((modulePullback p).obj O₀)) (zero_add 1))
  (a₂ : O' ⟶ (modulePullback p').obj O₀') [IsIso a₂]
  (γ' : Ext.{w'} O' (j'.obj O₀') 1)
  (hγ' : γ'.comp (Ext.mk₀ (e'.hom.app O₀')) (add_zero 1) =
    (Ext.mk₀ a₂).comp (cut s' ((modulePullback p').obj O₀')) (zero_add 1))
  (hfull : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X'),
    IsHolonomicDModule M → IsHolonomicDModule N →
      Function.Bijective fun f : M ⟶ N => (modulePullback p').map f)
  (hO₀' : IsHolonomicDModule O₀') (hO₀ : IsHolonomicDModule ((modulePullback g₀).obj O₀))

include hγ hγ' hfull hO₀' hO₀ in
/-- **Every unit of the moved source comes from the fibre**: it carries the class of the slice to
the moved class through an isomorphism of the sources on the fibre. -/
theorem exists_iso_slicePushExchange_of_iso (u : O' ⟶ (modulePullback g).obj O) [IsIso u] :
    ∃ v : O₀' ⟶ (modulePullback g₀).obj O₀, IsIso v ∧
      γ'.comp (Ext.mk₀ (j'.map v)) (add_zero 1) =
        (Ext.mk₀ u).comp ((γ.mapExactFunctor (modulePullback g)).comp
          (Ext.mk₀ ((slicePushExchange h hs e e').hom.app O₀)) (add_zero 1)) (zero_add 1) := by
  subst hs
  obtain ⟨v, hv, hvw⟩ := exists_iso_map_eq (modulePullback p') (hfull _ _ hO₀' hO₀).2
    (hfull _ _ hO₀ hO₀').2 (hfull _ _ hO₀' hO₀').1 (hfull _ _ hO₀ hO₀).1
    (inv a₂ ≫ u ≫ (modulePullback g).map a₁ ≫ (retractionExchange h).hom.app O₀)
  have huv := precomp_cutPullback (shortExact_localisationSequence s) (cutProjection s)
    (shortExact_localisationSequence (g.left.appTop s)) (cutProjection (g.left.appTop s))
    (modulePullback g) (retractionExchange h) (cutTargetPullback g s) e.hom a₁ γ hγ
    (mapExactFunctor_cut g s _) a₂ v u (by rw [hvw, IsIso.hom_inv_id_assoc])
  refine ⟨v, hv, ?_⟩
  let τ := e'.inv.app ((modulePullback g₀).obj O₀)
  have happ : (slicePushExchange h rfl e e').hom.app O₀ =
      (cutPullback (modulePullback g) (retractionExchange h) (cutTargetPullback g s) e.hom).app O₀ ≫
        τ :=
    cutPullback_app_comp (modulePullback g) (retractionExchange h) (cutTargetPullback g s) e e' _
      (sliceImageExchange_hom_eq h) O₀
  have hnat : e'.hom.app O₀' ≫ (sliceImage p' (g.left.appTop s)).map v ≫ τ = j'.map v :=
    (congrArg (e'.hom.app O₀' ≫ ·) (e'.inv.naturality v)).trans
      (e'.hom_inv_id_app_assoc _ _)
  have h' := congrArg (fun x => Ext.comp x (Ext.mk₀ τ) (add_zero 1)) huv
  rw [happ, ← hnat]
  refine (comp_mk₀_comp_comp γ' _ _ τ).trans ?_
  rw [hγ']
  exact h'.trans (mk₀_comp_comp_comp u (γ.mapExactFunctor (modulePullback g)) _ τ).symm

end Push

section Line

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z X : SmoothVariety k} {p : Z ⟶ X}
  {q : Z ⟶ affineLineVariety}
  (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
    (toSchemeHom (toPoint X)))

include H in
/-- **Inverse image along a projection from a product with the line is bijective** on maps of
holonomic modules. -/
theorem bijective_map_modulePullback_of_isPullback_line
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) :
    Function.Bijective fun f : M ⟶ N => (modulePullback p.hom).map f := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have : Smooth p.hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth) H affineLineVariety.property.1
  have := preservesFiniteLimits_transferPullback p.hom
  have := preservesFiniteColimits_transferPullback p.hom
  have hb := bijective_comp_mapExactFunctor_of_isPullback_line H holonomicPreservation hM hN
    (𝟙 ((modulePullback p.hom).obj M)) 0
  refine (Function.Bijective.of_comp_iff' (Ext.homEquiv₀.{u}.symm.bijective) _).1 ?_
  refine (Function.Bijective.of_comp_iff _ Ext.homEquiv₀.{u}.bijective).1 ?_
  convert hb using 2 with y
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  simp only [Function.comp_apply, Ext.mk₀_id_comp]
  rw [Equiv.apply_symm_apply]
  exact (Ext.mapExactFunctor_mk₀ _ f).symm

end Line

end LanglandsSatake

end
