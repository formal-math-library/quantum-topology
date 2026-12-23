/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.EndoInverse
import Canon.Lemmas.LanglandsSatake.Fibre.SwapFamily
import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements

/-!
# The exchange from the two families

For a pair `A`, `B` the classes `W` of the family restrict to those of the central fibre `N` and,
off it, to classes of a module `X` on the product of the two windows, which `φ` identifies with
`F A ⊗ F B`; the comparison of `W` with `F A ⊗ F B` is this restriction followed by an endomorphism
`u` of `X`. If every map `X ⟶ S X'` to the module of the opposite pair is that of a map of the
families and one map exchanges the factors on classes, then some morphism `A ⊗ B ⟶ B ⊗ A`
exchanges them on cohomology, after the twists `θ` of the first factor.

## Main results

* `LanglandsSatake.exists_twisted_swap_of_families`
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.ReflectsIsomorphisms]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Linear k D']
  (H : D ⥤ ModuleCat.{w} k) (H' : D' ⥤ ModuleCat.{w} k) [H'.Additive] [H'.Linear k]
  (S : D' ⥤ D) (τ : S ⋙ H ⟶ H')

omit [Preadditive D] [Linear k D] in
/-- **The exchange from the two families.** -/
theorem exists_twisted_swap_of_families {A B N N' : C} {X : D} {X' : D'}
    [Module.Finite k (H'.obj X')] {W W' : Type*} [AddCommGroup W] [Module k W]
    (θA : F.obj A ≃ₗ[k] F.obj A) (θB : F.obj B ≃ₗ[k] F.obj B)
    (f : N ⟶ A ⊗ B) (f' : N' ⟶ B ⊗ A)
    (r : W ≃ₗ[k] F.obj N) (R : W ≃ₗ[k] (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (r' : W' → F.obj N') (R' : W' → (F.obj B : Type w) ⊗[k] (F.obj A : Type w))
    (hf : ∀ ξ, (F.map f).hom (r ξ) =
      (Functor.LaxMonoidal.μ F A B).hom (θA.toLinearMap.rTensor (F.obj B) (R ξ)))
    (hf' : ∀ ξ, (F.map f').hom (r' ξ) =
      (Functor.LaxMonoidal.μ F B A).hom (θB.toLinearMap.rTensor (F.obj A) (R' ξ)))
    (κ : W → H.obj X) (κ' : W' → H'.obj X')
    (φ : H.obj X → (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (φ' : H'.obj X' → (F.obj B : Type w) ⊗[k] (F.obj A : Type w))
    (u : X ⟶ X) (u' : X' ⟶ X') (hu' : Function.Bijective (H'.map u').hom)
    (hR : ∀ ξ, R ξ = φ ((H.map u).hom (κ ξ)))
    (hR' : ∀ ξ, R' ξ = φ' ((H'.map u').hom (κ' ξ)))
    (hexchange : ∀ w : X ⟶ S.obj X', ∃ (e : N ⟶ N') (g : W → W'), ∀ ξ,
      r' (g ξ) = (F.map e).hom (r ξ) ∧ κ' (g ξ) = (τ.app X').hom ((H.map w).hom (κ ξ)))
    (w₀ : X ⟶ S.obj X')
    (hw₀ : ∀ z, φ' ((τ.app X').hom ((H.map w₀).hom z)) = TensorProduct.comm k _ _ (φ z)) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A B (θA x) y) =
      tensorImage F B A (θB y) x := by
  obtain ⟨w, hw⟩ := exists_hom_undo H H' S τ u u' hu' w₀
  obtain ⟨e, g, heg⟩ := hexchange w
  let T : W ≃ₗ[k] (F.obj A : Type w) ⊗[k] (F.obj B : Type w) :=
    R ≪≫ₗ TensorProduct.congr θA (LinearEquiv.refl k _)
  have hT : ∀ ξ, (F.map f).hom (r ξ) = (Functor.LaxMonoidal.μ F A B).hom (T ξ) := hf
  have := isIso_of_family F f r T hT
  refine ⟨inv f ≫ e ≫ f', fun x y => ?_⟩
  set ξ := R.symm (x ⊗ₜ[k] y) with hξ
  have h1 : (F.map (inv f)).hom (tensorImage F A B (θA x) y) = r ξ := by
    have h := hf ξ
    rw [hξ, R.apply_symm_apply, LinearMap.rTensor_tmul] at h
    change (F.map (inv f)).hom ((Functor.LaxMonoidal.μ F A B).hom _) = _
    erw [← h]
    change (F.map f ≫ F.map (inv f)).hom _ = _
    rw [← F.map_comp, IsIso.hom_inv_id, F.map_id]
    rfl
  have h2 : R' (g ξ) = y ⊗ₜ[k] x := by
    rw [hR', (heg ξ).2]
    have hw' : (H'.map u').hom ((τ.app X').hom ((H.map w).hom (κ ξ))) =
        (τ.app X').hom ((H.map w₀).hom ((H.map u).hom (κ ξ))) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hw) (κ ξ)
    rw [hw', hw₀, ← hR, hξ, R.apply_symm_apply, TensorProduct.comm_tmul]
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, h1, ← (heg ξ).1, hf', h2,
    LinearMap.rTensor_tmul]
  rfl

end LanglandsSatake
