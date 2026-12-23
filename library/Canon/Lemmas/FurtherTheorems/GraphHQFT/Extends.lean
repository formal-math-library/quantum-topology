/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Theory

/-!
# Extensions of isomorphic HQFTs

## Main results

* `FurtherTheorems.GraphHQFT.Extends.of_hom`: a graph HQFT that extends an HQFT extends every
  isomorphic one.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped TensorProduct

universe w w' v' v u

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A graph HQFT that extends an HQFT** extends every isomorphic one. -/
theorem Extends.of_hom {Z : FurtherTheorems.GraphHQFT S φ} {H H' : HQFT.{0} X x 2 k} (hZ : Z.Extends H)
    (f : HQFT.Hom H H') (hf : ∀ M, Function.Bijective (f.app M)) : Z.Extends H' := by
  obtain ⟨g, h₁, h₂, h₃⟩ := hZ
  let e : ∀ M, H.space M ≃ₗ[k] H'.space M := fun M => .ofBijective (f.app M) (hf M)
  have hact : ∀ {M N : XManifold.{0} X x 2} (u : M.XHomeomorph N) y,
      e N (H.act u y) = H'.act u (e M y) := fun u y => LinearMap.congr_fun (f.app_act u) y
  refine ⟨fun M => (e M).symm.trans (g M), fun W M N e₀ e₁ y => ?_, fun {M N L} D y => ?_,
    fun M hM y => ?_⟩
  · obtain ⟨y, rfl⟩ := (e M).surjective y
    have h : (H'.act e₁).symm (H'.τ W (H'.act e₀ (e M y))) =
        e N ((H.act e₁).symm (H.τ W (H.act e₀ y))) := by
      rw [LinearEquiv.symm_apply_eq, ← hact, ← hact, LinearEquiv.apply_symm_apply]
      exact (LinearMap.congr_fun (f.app_τ W) _).symm
    rw [h]
    simpa using h₁ W e₀ e₁ y
  · obtain ⟨y, rfl⟩ := (e L).surjective y
    have h : H'.tensorIso D (e L y) = TensorProduct.congr (e M) (e N) (H.tensorIso D y) :=
      LinearMap.congr_fun (f.app_tensor D) y
    have h' : ∀ t, TensorProduct.congr ((e M).symm.trans (g M)) ((e N).symm.trans (g N))
        (TensorProduct.congr (e M) (e N) t) = TensorProduct.congr (g M) (g N) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul a b => simp
    rw [h, h', ← h₂]
    simp
  · obtain ⟨y, rfl⟩ := (e M).surjective y
    have h : H'.unitIso M hM (e M y) = H.unitIso M hM y := LinearMap.congr_fun (f.app_unit M hM) y
    rw [h]
    simpa using h₃ M hM y

end FurtherTheorems.GraphHQFT
