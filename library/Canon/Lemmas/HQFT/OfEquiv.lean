/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.StateSumTheory

/-!
# Homotopy quantum field theories on given spaces

## Main definitions

* `HQFT.ofEquiv`: a theory whose spaces are replaced by isomorphic ones.

## Main results

* `DefectTQFT.IsStateSumTheory.ofEquiv`: state sum theories stay state sum theories.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold TensorProduct

universe u w w' v v₁ u₁

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]
  (H : HQFT.{u} X x n K) {V : XManifold.{u} X x n → ModuleCat.{w} K} (e : ∀ M, H.space M ≃ₗ[K] V M)

/-- **The theory on other spaces.**  Linear isomorphisms from the spaces of a theory to given spaces
carry the theory to these spaces. -/
def ofEquiv : HQFT.{u} X x n K where
  space := V
  act f := (e _).symm ≪≫ₗ H.act f ≪≫ₗ e _
  τ W := (e _).toLinearMap ∘ₗ H.τ W ∘ₗ (e _).symm.toLinearMap
  projective M := have := H.projective M; .of_equiv (e M)
  finite M := have := H.finite M; .equiv (e M)
  act_comp f g h hh := LinearEquiv.ext fun y => by simp [H.act_comp f g h hh]
  act_isotopic f g h := by rw [H.act_isotopic f g h]
  tensorIso D := (e _).symm ≪≫ₗ H.tensorIso D ≪≫ₗ TensorProduct.congr (e _) (e _)
  tensorIso_natural D D' f g h hi hj := LinearMap.ext fun y => by
    have h' := LinearMap.congr_fun (H.tensorIso_natural D D' f g h hi hj) ((e _).symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, h']
    generalize H.tensorIso D _ = z
    induction z using TensorProduct.induction_on <;> simp_all
  tensorIso_swap D D' hi hj := LinearMap.ext fun y => by
    have h' := LinearMap.congr_fun (H.tensorIso_swap D D' hi hj) ((e _).symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, h']
    generalize H.tensorIso D _ = z
    induction z using TensorProduct.induction_on <;> simp_all
  tensorIso_assoc {M N P MN NP L} D₁ D₂ E₁ E₂ h₁ h₂ h₃ := LinearMap.ext fun y => by
    have h' := congrArg (TensorProduct.congr (e M) (TensorProduct.congr (e N) (e P)))
      (LinearMap.congr_fun (H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃) ((e L).symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    refine (Eq.trans ?_ h').trans ?_
    · generalize H.tensorIso D₂ _ = z
      induction z using TensorProduct.induction_on with
      | tmul a b =>
        simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        generalize H.tensorIso D₁ _ = z
        induction z using TensorProduct.induction_on <;> simp_all [TensorProduct.add_tmul]
      | _ => simp_all
    · generalize H.tensorIso E₂ _ = z
      induction z using TensorProduct.induction_on <;> simp_all
  unitIso M hM := (e M).symm ≪≫ₗ H.unitIso M hM
  tensorIso_unit_right D hN f hf := LinearMap.ext fun y => by
    refine Eq.trans ?_ (congrArg (e _)
      (LinearMap.congr_fun (H.tensorIso_unit_right D hN f hf) ((e _).symm y)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    generalize H.tensorIso D _ = z
    induction z using TensorProduct.induction_on <;> simp_all
  tensorIso_unit_left D hM f hf := LinearMap.ext fun y => by
    refine Eq.trans ?_ (congrArg (e _)
      (LinearMap.congr_fun (H.tensorIso_unit_left D hM f hf) ((e _).symm y)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    generalize H.tensorIso D _ = z
    induction z using TensorProduct.induction_on <;> simp_all
  τ_natural F := LinearMap.ext fun y => by
    simpa using LinearMap.congr_fun (H.τ_natural F) ((e _).symm y)
  τ_disjointUnion D := LinearMap.ext fun y => by
    have h' := LinearMap.congr_fun (H.τ_disjointUnion D) ((e _).symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, h']
    generalize H.tensorIso D.base₀ _ = z
    induction z using TensorProduct.induction_on <;> simp_all
  τ_gluing f G := LinearMap.ext fun y => by
    simpa using LinearMap.congr_fun (H.τ_gluing f G) ((e _).symm y)
  τ_cylinder C := LinearMap.ext fun y => by
    simpa using LinearMap.congr_fun (H.τ_cylinder C) ((e _).symm y)
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := LinearMap.ext fun y => by
    simpa using LinearMap.congr_fun (H.τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁) ((e _).symm y)

end HQFT

/-- A state sum theory carried to isomorphic spaces is a state sum theory. -/
theorem DefectTQFT.IsStateSumTheory.ofEquiv {X : Type v} [TopologicalSpace X] {x : X} {k : Type w}
    [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : G → ℕ}
    {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {γ : Grading G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{u} X x 2 k} (hH : IsStateSumTheory S γ φ H)
    {V : XManifold.{u} X x 2 → ModuleCat.{w} k} (e : ∀ M, H.space M ≃ₗ[k] V M) :
    IsStateSumTheory S γ φ (H.ofEquiv e) := by
  obtain ⟨hX, hγ, hD, hS, E, hact, hunion, hempty, hτ⟩ := hH
  refine ⟨hX, hγ, hD, hS, fun M T h δ => (e M).symm ≪≫ₗ E M T h δ, ?_, ?_, ?_, ?_⟩
  · intro M N f T T' h h' δ δ' i hi hδ a c hc y
    refine (congrArg (fun z => (E N T' h' δ' z).1 c) ((e N).symm_apply_apply _)).trans ?_
    exact hact M N f T T' h h' δ δ' i hi hδ a c hc _
  · intro M N L D T T' U h h' hU δ δ' ε i j hi hj hδ hδ' a b c ha hb y z
    refine Eq.trans ?_ (hunion M N L D T T' U h h' hU δ δ' ε i j hi hj hδ hδ' a b c ha hb _ _)
    refine congrArg (fun z => (E L U hU ε z).1 c) (((e L).symm_apply_apply _).trans ?_)
    exact congrArg (H.tensorIso D).symm (TensorProduct.congr_symm_tmul (e M) (e N) y z)
  · exact fun M T h δ hM y c => hempty M T h δ hM _ c
  · intro W T₀ T₁ h₀ h₁ δ₀ δ₁ F ε hF hε₀ hε₁ y
    refine (congrArg (fun z => (E _ T₁ h₁ δ₁ z).1) ((e _).symm_apply_apply _)).trans ?_
    exact hτ W T₀ T₁ h₀ h₁ δ₀ δ₁ F ε hF hε₀ hε₁ _

end
