/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport

/-!
# Products of Gysin classes

For bifunctors on the family and on the fibre exchanged by maps natural in each variable, the
product of a Gysin class of `γ` and a family `y` is the Gysin class, along the family of the
product `γ ⊠ 1`, of the product on the fibre.  So the product family is onto as soon as `γ` is and
products of classes are, and Gysin classes of products are products.

## Main results

* `LanglandsSatake.gradedPost_productClasses_gradedComp`
* `LanglandsSatake.exists_gradedComp_external_eq`
* `LanglandsSatake.gradedPost_gysin_lift_productClasses`
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  (j : C₁₀ ⥤ C₁) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (j' : D₀ ⥤ D) [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {X : C₁} {O₀ M : C₁₀} {Y Y' : C₂} (γ : ∀ c, Ext.{w} X (j.obj O₀) c)
  (ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y) [IsIso (ν.app O₀)]
  (μ : B₀.obj M ⋙ j' ⟶ B.obj (j.obj M)) (hμ : μ.app Y = ν.app M)

include hμ in
/-- **The product of a Gysin class and a family is a Gysin class of a product.** -/
theorem gradedPost_productClasses_gradedComp (x : ∀ n, Ext.{w} O₀ M n)
    (y : ∀ n, Ext.{w} Y Y' n) :
    gradedPost (gradedComp (gradedPost (gradedMap (B.flip.obj Y) γ) (inv (ν.app O₀)))
        (gradedMap j' (productClasses k B₀ O₀ M Y Y' x y))) (μ.app Y') =
      productClasses k B X (j.obj M) Y Y' (gradedComp γ (gradedMap j x)) y := by
  have hy : gradedPost (gradedMap j' (gradedMap (B₀.obj M) y)) (μ.app Y') =
      gradedPre (μ.app Y) (gradedMap (B.obj (j.obj M)) y) := funext fun n => by
    have h := ExtExternal.mapExactFunctor_naturality
      (F := B₀.obj M ⋙ j') (G := B.obj (j.obj M)) μ (y n)
    have := comp_preservesFiniteLimits (B₀.obj M) j'
    have := comp_preservesFiniteColimits (B₀.obj M) j'
    rw [ExtAction.mapExactFunctor_comp_functor] at h
    exact h
  simp only [productClasses, LinearMap.mk₂_apply]
  rw [gradedMap_gradedComp j', ← gradedComp_gradedPost, ← gradedComp_gradedPost, hy,
    ← gradedPost_gradedComp, hμ,
    show gradedPost (gradedMap j' (gradedMap (B₀.flip.obj Y) x)) (ν.app M) =
      gradedPre (ν.app O₀) (gradedMap (B.flip.obj Y) (gradedMap j x)) from
        gradedMap_square (B₀.flip.obj Y) j' j (B.flip.obj Y) ν x,
    ← gradedComp_assoc, ← gradedPost_gradedComp, gradedPost_gradedPost, IsIso.inv_hom_id,
    gradedPost_id, ← gradedMap_gradedComp]

/-- **The family of a product is onto** when that of the first factor is and products of classes
are. -/
theorem exists_gradedComp_external_eq (μ₀ : B₀.obj O₀ ⋙ j' ⟶ B.obj (j.obj O₀))
    (hμ₀ : μ₀.app Y = ν.app O₀)
    (hγ : ∀ a : ∀ n, Ext.{w} X (j.obj O₀) n, ∃ x, gradedComp γ (gradedMap j x) = a)
    (hK : Function.Surjective (TensorProduct.lift (productClasses k B X (j.obj O₀) Y Y)))
    (z : ∀ n, Ext.{w} ((B.obj X).obj Y) (j'.obj ((B₀.obj O₀).obj Y)) n) :
    ∃ w, gradedComp (gradedPost (gradedMap (B.flip.obj Y) γ) (inv (ν.app O₀)))
      (gradedMap j' w) = z := by
  obtain ⟨τ, hτ⟩ := hK (gradedPost z (ν.app O₀))
  have hz : z = gradedPost (TensorProduct.lift (productClasses k B X (j.obj O₀) Y Y) τ)
      (inv (ν.app O₀)) := by
    rw [hτ, gradedPost_gradedPost, IsIso.hom_inv_id, gradedPost_id]
  rw [hz]
  clear hz hτ
  induction τ using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, funext fun n => by simp [gradedComp, gradedMap, gradedPost]⟩
  | tmul a b =>
    obtain ⟨x, rfl⟩ := hγ a
    refine ⟨productClasses k B₀ O₀ O₀ Y Y x b, ?_⟩
    rw [TensorProduct.lift.tmul,
      ← gradedPost_productClasses_gradedComp j j' B B₀ γ ν μ₀ hμ₀ x b, gradedPost_gradedPost]
    simp [hμ₀, gradedPost_id]
  | add τ τ' h h' =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨w', hw'⟩ := h'
    refine ⟨w + w', ?_⟩
    rw [gradedMap_add, gradedComp_add, hw, hw', map_add]
    exact funext fun n => (Ext.add_comp _ _ _ _).symm

variable {X' : C₁} (eX : X' ⟶ j.obj M) [IsIso eX]
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{w} O₀ M n) (g : HB →ₗ[k] ∀ n, Ext.{w} Y Y' n)
  (source : HA →ₗ[k] ∀ n, Ext.{w} X X' n)
  (hsource : ∀ a, source a = gradedPost (gradedComp γ (gradedMap j (f a))) (inv eX))

include hμ hsource in
/-- **Gysin classes of products are products.** -/
theorem gradedPost_gysin_lift_productClasses (τ : HA ⊗[k] HB) :
    gradedPost (gradedComp (gradedPost (gradedMap (B.flip.obj Y) γ) (inv (ν.app O₀)))
        (gradedMap j' (TensorProduct.lift ((productClasses k B₀ O₀ M Y Y').compl₂ g)
          (f.rTensor HB τ))))
      (μ.app Y' ≫ (B.map (inv eX)).app Y') =
      TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g) (source.rTensor HB τ) := by
  induction τ using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact funext fun n => by simp [gradedComp, gradedMap, gradedPost]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, LinearMap.compl₂_apply, hsource]
    rw [← gradedPost_gradedPost, gradedPost_productClasses_gradedComp j j' B B₀ γ ν μ hμ (f a)
      (g b)]
    simp only [productClasses, LinearMap.mk₂_apply]
    rw [gradedMap_gradedPost, gradedPost_gradedComp, ← gradedComp_gradedPost]
    refine congrArg (gradedComp _) (funext fun n => ?_)
    exact ExtExternal.mapExactFunctor_naturality (B.map (inv eX)) (g b n)
  | add τ τ' h h' =>
    simp only [map_add, gradedMap_add, gradedComp_add]
    rw [← h, ← h']
    exact funext fun n => Ext.add_comp _ _ _ _

end LanglandsSatake

end
