/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FactorUnit
import Canon.Lemmas.LanglandsSatake.Fibre.LinePointProduct
import Canon.Lemmas.LanglandsSatake.Fibre.PairFibreInstance

/-!
# The fibre of a family of pairs at a slice

Products with the modules of a second space that commute with inverse images and cuts turn the
fibre of a family at a slice, read at an isomorphic source, into a fibre of the family of pairs
whose classes of the source and of the module are cuts followed by isomorphisms.

## Main results

* `LanglandsSatake.exists_sliceProductFibre`: the fibre of the family of pairs and its classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedCategory
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian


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

variable {O₀ : SheafOfModules.{u} (differentialOperatorSheaf X₁)} (e : structureModule X₁ ≅ O₀)

omit [Smooth Y₁.hom] [Smooth W₀.hom] [∀ L, (B.obj L).Linear k] [∀ N, (B.flip.obj N).Linear k]
  [∀ L, (B₀.obj L).Linear k] [∀ N, (B₀.flip.obj N).Additive] [∀ N, (B₀.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B₀.flip.obj N)] [∀ N, PreservesFiniteColimits (B₀.flip.obj N)] in
set_option maxHeartbeats 800000 in
-- the slice image is compared with its composite by unfolding
include hlam hp hcut in
/-- **The fibre of the family of pairs at a slice**: its classes are cuts followed by
isomorphisms, and following by its class is injective when following by the cut is. -/
theorem exists_sliceProductFibre :
    ∃ P : ProductFibre.{u, u} k B B₀ ((sliceFactorFibre p s θ hγ).ofUnitIso e) N N',
      P.push = modulePullback g ⋙ cutTarget s' ∧
      (∀ m, (Function.Bijective fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N)
          ((B.obj K).obj N') m => x.comp (cut s' _) rfl) →
        Function.Bijective fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N)
          ((B.obj K).obj N') m => x.comp (P.cls N') (add_comm m 1)) ∧
      (∃ a : (B.obj (structureModule Z₁)).obj N ⟶ (modulePullback g).obj ((B₀.obj O₀).obj N),
        IsIso a ∧ HEq ((((sliceFactorFibre p s θ hγ).ofUnitIso e).γ.mapExactFunctor
            (B.flip.obj N)).comp (Ext.mk₀ ((P.exchange.app O₀).app N)) (add_zero 1))
          ((Ext.mk₀ a).comp (cut s' _) (zero_add 1))) ∧
      ∃ b : (cutTarget s').obj ((B.obj K).obj N') ⟶
          (modulePullback g ⋙ cutTarget s').obj ((B₀.obj M).obj N'),
        IsIso b ∧ HEq (P.cls N') ((cut s' ((B.obj K).obj N')).comp (Ext.mk₀ b) (add_zero 1)) := by
  have hb : IsIso ((cutComparison π lam θ.hom).app N') := by
    unfold cutComparison
    exact (((lam.app K).symm ≪≫ B.mapIso θ ≪≫ (cutExchange π lam).app M).app N').isIso_hom
  refine ⟨(sliceProductFibre π lam θ hγ hlam hp hcut).ofUnitIso e, rfl,
    fun m h => by
      have key : ∀ {q : ℕ} (hq : m + 1 = q), Function.Bijective
          fun x : Ext.{u} ((B.obj (structureModule Z₁)).obj N) ((B.obj K).obj N') m =>
            x.comp ((sliceProductFibre π lam θ hγ hlam hp hcut).cls N') hq := fun hq => by
        subst hq
        exact bijective_comp_sliceProductFibre_cls π lam θ hγ hlam hp hcut m h
      exact key (add_comm m 1),
    ⟨((B.flip.obj N).map (transferPullbackEvalIso p).inv ≫
      (π.hom.app (structureModule X₁)).app N) ≫ (modulePullback g).map ((B₀.map e.hom).app N),
      inferInstance, heq_of_eq ?_⟩,
    (cutComparison π lam θ.hom).app N', hb, HEq.rfl⟩
  refine (ProductFibre.ofUnitIso_class (sliceProductFibre π lam θ hγ hlam hp hcut) e).trans ?_
  refine eq_of_heq (comp_mk₀_map_of_eq
    (F := (sliceProductFibre π lam θ hγ hlam hp hcut).push) rfl _
    ((B.flip.obj N).map (transferPullbackEvalIso p).inv ≫
      (π.hom.app (structureModule X₁)).app N) (heq_of_eq ?_) _)
  exact mapExactFunctor_sliceClass_exchange π lam (γ := (sliceFactorFibre p s θ hγ).γ) rfl hlam

end LanglandsSatake

end
