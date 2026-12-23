/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Surjective
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.LanglandsSatake.Fibre.EvalComposition
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Inverse images along the translation and the functions

Inverse images along a commuting square are compared by the composition, and the evaluations of
the functions agree through this comparison; along an isomorphism the classes out of the functions
correspond. So a map of families over a translation moves classes out of the functions.

## Main results

* `LanglandsSatake.exists_pullbackSquare_unit`: the comparison of a square, with the units.
* `LanglandsSatake.bijective_comp_mapExactFunctor_iso`: classes along an isomorphism.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {V V' T T' : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth V'.hom] [Smooth T.hom] [Smooth T'.hom]

omit [Smooth V.hom] [Smooth V'.hom] [Smooth T.hom] in
/-- The inverse of the composition isomorphism is the comparison of inverse images. -/
theorem isPullbackComposition_compIso_inv {P Q R : Over (Spec (CommRingCat.of k))} [Smooth Q.hom]
    [Smooth R.hom] (f : P ⟶ Q) (g : Q ⟶ R)
    (M : SheafOfModules.{u} (differentialOperatorSheaf R)) :
    IsPullbackComposition (rfl : f ≫ g = f ≫ g) M ((transferPullbackCompIso f g).inv.app M) := by
  intro U W m hU hU'
  let μ := transferPullbackCompIso f g
  have key : (μ.hom.app M).val.app (op U) (transferUnitOn f _ hU'
      (transferUnitOn g M le_rfl m)) = transferUnitOn (f ≫ g) M hU m :=
    (transferPullbackCompIso_hom_sheafTmul f g ⟨_, hU'⟩ ⟨W, le_rfl⟩
      (pullbackOperator f U) (pullbackOperator g (g.left ⁻¹ᵁ W)) m).trans
        (congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val) ⟨W, hU⟩ z m)
          (composeOperators_pullbackOperator hU'))
  refine (congrArg ((μ.inv.app M).val.app (op U)) key.symm).trans ?_
  exact congrArg (fun a => a.val.app (op U) (transferUnitOn f _ hU'
    (transferUnitOn g M le_rfl m))) (μ.hom_inv_id_app M)

/-- Two factorisations of one map through isomorphisms. -/
private theorem inv_comp_eq_of_square {C : Type*} [Category C] {A A₁ A₂ B₁ B₂ K₁ K₂ : C}
    (a : A₁ ≅ A₂) (b : A₂ ≅ A) (a' : B₁ ≅ B₂) (b' : B₂ ≅ A) (μ₁ : A₁ ≅ K₁) (μ₂ : B₁ ≅ K₂)
    (κ : K₁ ⟶ K₂) {x : K₁ ⟶ A} {y : K₂ ⟶ A} (h₁ : μ₁.inv ≫ a.hom ≫ b.hom = x)
    (h₂ : μ₂.inv ≫ a'.hom ≫ b'.hom = y) (h₃ : κ ≫ y = x) :
    b.inv ≫ a.inv ≫ μ₁.hom ≫ κ ≫ μ₂.inv = b'.inv ≫ a'.inv := by
  rw [← cancel_mono (a'.hom ≫ b'.hom)]
  simp [Category.assoc, h₂, h₃, ← h₁]

/-- The comparison of a square of composites, evaluated at an object. -/
private theorem exists_comp_iso_unit {A B B' C : Type*} [Category A] [Category B] [Category B']
    [Category C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} {H H' : A ⥤ C}
    (μ : F ⋙ G ≅ H) (κ : H ≅ H') (μ' : F' ⋙ G' ≅ H') {M : A} {O₁ : B} {O₂ : B'} {O : C}
    (a : F.obj M ≅ O₁) (b : G.obj O₁ ≅ O) (a' : F'.obj M ≅ O₂) (b' : G'.obj O₂ ≅ O)
    {x : H.obj M ⟶ O} {y : H'.obj M ⟶ O} (h₁ : μ.inv.app M ≫ G.map a.hom ≫ b.hom = x)
    (h₂ : μ'.inv.app M ≫ G'.map a'.hom ≫ b'.hom = y) (h₃ : κ.hom.app M ≫ y = x) :
    ∃ c : F ⋙ G ≅ F' ⋙ G', b.inv ≫ G.map a.inv ≫ c.hom.app M = b'.inv ≫ G'.map a'.inv :=
  ⟨μ ≪≫ κ ≪≫ μ'.symm,
    inv_comp_eq_of_square (G.mapIso a) b (G'.mapIso a') b' (μ.app M) (μ'.app M) _ h₁ h₂ h₃⟩

variable (j : V ⟶ T) (τ : T ⟶ T') (τ' : V ⟶ V') (j' : V' ⟶ T')

omit [Smooth V.hom] in
/-- **The comparison of a square**, compatible with the evaluations of the functions. -/
theorem exists_pullbackSquare_unit (e : j ≫ τ = τ' ≫ j') :
    ∃ c : modulePullback τ ⋙ modulePullback j ≅ modulePullback j' ⋙ modulePullback τ',
      (transferPullbackEvalIso j).inv ≫ (modulePullback j).map (transferPullbackEvalIso τ).inv ≫
          c.hom.app (structureModule T') =
        (transferPullbackEvalIso τ').inv ≫
          (modulePullback τ').map (transferPullbackEvalIso j').inv := by
  have h₁ := comp_map_transferPullbackEvalIso rfl
    (isPullbackComposition_compIso_inv j τ (structureModule T'))
  have h₂ := comp_map_transferPullbackEvalIso rfl
    (isPullbackComposition_compIso_inv τ' j' (structureModule T'))
  have h₃ : ∀ {p q : V ⟶ T'} (e : p = q),
      (transferPullbackCongr e).hom.app (structureModule T') ≫ (transferPullbackEvalIso q).hom =
        (transferPullbackEvalIso p).hom := fun e => by subst e; exact Category.id_comp _
  exact exists_comp_iso_unit (transferPullbackCompIso j τ) (transferPullbackCongr e)
    (transferPullbackCompIso τ' j') (transferPullbackEvalIso τ) (transferPullbackEvalIso j)
    (transferPullbackEvalIso j') (transferPullbackEvalIso τ') h₁ h₂ (h₃ e)

omit [CharZero k] [Smooth T.hom] [Smooth T'.hom] in
/-- **Inverse image along an isomorphism is an equivalence.** -/
theorem isEquivalence_modulePullback_of_isIso [IsIso τ.left] :
    (modulePullback τ).IsEquivalence :=
  have := isIso_unit_restrictDModulesAdjunction τ (Scheme.Hom.opensRange_of_isIso _)
  have : (restrictDModules τ).IsEquivalence :=
    (restrictDModulesAdjunction τ).toEquivalence.isEquivalence_functor
  Functor.isEquivalence_of_iso (sheafTensorTransferIso τ).symm

variable [PreservesFiniteLimits (modulePullback τ)] [PreservesFiniteColimits (modulePullback τ)]

omit [Smooth V.hom] [Smooth V'.hom] in
/-- **Classes out of the functions along an isomorphism correspond.** -/
theorem bijective_comp_mapExactFunctor_iso [IsIso τ.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf T')) (n : ℕ) :
    Function.Bijective fun x : Ext (structureModule T') M n =>
      (Ext.mk₀ (transferPullbackEvalIso τ).inv).comp (x.mapExactFunctor (modulePullback τ))
        (zero_add n) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T')
  have := isEquivalence_modulePullback_of_isIso τ
  let e : Ext ((modulePullback τ).obj (structureModule T')) ((modulePullback τ).obj M) n ≃
      Ext (structureModule T) ((modulePullback τ).obj M) n :=
    { toFun := fun y => (Ext.mk₀ (transferPullbackEvalIso τ).inv).comp y (zero_add n)
      invFun := fun y => (Ext.mk₀ (transferPullbackEvalIso τ).hom).comp y (zero_add n)
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  exact e.bijective.comp
    (Functor.mapExt_bijective_of_preservesInjectiveObjects (modulePullback τ) _ M n)

end LanglandsSatake

end
