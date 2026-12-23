/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.OfEquiv

/-!
# Isomorphisms of homotopy quantum field theories

A theory carried along linear isomorphisms to other spaces is isomorphic to the original one, and
every isomorphism of theories is of this kind.

## Main definitions

* `HQFT.ofEquivIso`: the isomorphism from a theory to the theory on other spaces.

## Main results

* `HQFT.nonempty_iso_of_bijective`: a morphism with bijective components is an isomorphism.
* `DefectTQFT.IsStateSumTheory.of_iso`: a theory isomorphic to a state sum theory is one.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold TensorProduct

universe u w w' v v₁ u₁

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]
  (H : HQFT.{u} X x n K) {V : XManifold.{u} X x n → ModuleCat.{w} K} (e : ∀ M, H.space M ≃ₗ[K] V M)

/-- A theory is isomorphic to the theory on other spaces. -/
def ofEquivIso : H ≅ H.ofEquiv e where
  hom :=
    { app := fun M => (e M).toLinearMap
      app_act := fun {M N} f => LinearMap.ext fun y =>
        congrArg (fun z => e N (H.act f z)) ((e M).symm_apply_apply y).symm
      app_tensor := fun {M N L} D => LinearMap.ext fun y =>
        congrArg (fun z => TensorProduct.congr (e M) (e N) (H.tensorIso D z))
          ((e L).symm_apply_apply y)
      app_unit := fun M hM => LinearMap.ext fun y =>
        congrArg (H.unitIso M hM) ((e M).symm_apply_apply y)
      app_τ := fun W => LinearMap.ext fun y =>
        congrArg (fun z => e _ (H.τ W z)) ((e _).symm_apply_apply y).symm }
  inv :=
    { app := fun M => (e M).symm.toLinearMap
      app_act := fun _ => LinearMap.ext fun _ => (e _).symm_apply_apply _
      app_tensor := fun {M N _} _ => LinearMap.ext fun _ =>
        ((TensorProduct.congr (e M) (e N)).symm_apply_apply _).symm
      app_unit := fun _ _ => rfl
      app_τ := fun _ => LinearMap.ext fun _ => (e _).symm_apply_apply _ }
  hom_inv_id := Hom.ext (funext fun M => LinearMap.ext (e M).symm_apply_apply)
  inv_hom_id := Hom.ext (funext fun M => LinearMap.ext (e M).apply_symm_apply)

variable {H} {H' : HQFT.{u} X x n K}

/-- A theory carried along an isomorphism to another theory is the other theory. -/
theorem ofEquiv_eq_of_hom (f : H ⟶ H') (hf : ∀ M, Function.Bijective (f.app M)) :
    H.ofEquiv (fun M => LinearEquiv.ofBijective (f.app M) (hf M)) = H' := by
  let e : ∀ M, H.space M ≃ₗ[K] H'.space M := fun M => LinearEquiv.ofBijective (f.app M) (hf M)
  have h₁ : ∀ {M N : XManifold.{u} X x n} (g : M.XHomeomorph N),
      (e M).symm ≪≫ₗ H.act g ≪≫ₗ e N = H'.act g := fun {M N} g => LinearEquiv.ext fun y => by
    obtain ⟨y, rfl⟩ := (e M).surjective y
    refine (congrArg (fun z => e N (H.act g z)) ((e M).symm_apply_apply y)).trans ?_
    exact LinearMap.congr_fun (f.app_act g) y
  have h₂ : ∀ W : XCobordism.{u} X x n, (e _).toLinearMap ∘ₗ H.τ W ∘ₗ (e _).symm.toLinearMap =
      H'.τ W := fun W => LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := (e _).surjective y
    refine (congrArg (fun z => e _ (H.τ W z)) ((e _).symm_apply_apply y)).trans ?_
    exact LinearMap.congr_fun (f.app_τ W) y
  have h₃ : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L),
      (e L).symm ≪≫ₗ H.tensorIso D ≪≫ₗ TensorProduct.congr (e M) (e N) = H'.tensorIso D :=
    fun {M N L} D => LinearEquiv.ext fun y => by
      obtain ⟨y, rfl⟩ := (e L).surjective y
      refine (congrArg (fun z => TensorProduct.congr (e M) (e N) (H.tensorIso D z))
        ((e L).symm_apply_apply y)).trans ?_
      exact (LinearMap.congr_fun (f.app_tensor D) y).symm
  have h₄ : ∀ M hM, (e M).symm ≪≫ₗ H.unitIso M hM = H'.unitIso M hM :=
    fun M hM => LinearEquiv.ext fun y => by
      obtain ⟨y, rfl⟩ := (e M).surjective y
      refine (congrArg (H.unitIso M hM) ((e M).symm_apply_apply y)).trans ?_
      exact (LinearMap.congr_fun (f.app_unit M hM) y).symm
  unfold ofEquiv
  cases H'
  congr 1
  · exact funext fun M => funext fun N => funext fun g => h₁ g
  · exact funext h₂
  · exact funext fun M => funext fun N => funext fun L => funext fun D => h₃ D
  · exact funext fun M => funext fun hM => h₄ M hM

/-- A morphism of theories with bijective components is an isomorphism. -/
theorem nonempty_iso_of_bijective (f : H ⟶ H') (hf : ∀ M, Function.Bijective (f.app M)) :
    Nonempty (H ≅ H') :=
  ofEquiv_eq_of_hom f hf ▸ ⟨H.ofEquivIso _⟩

/-- The components of an isomorphism of theories are bijective. -/
theorem bijective_app_hom (i : H ≅ H') (M : XManifold.{u} X x n) :
    Function.Bijective (i.hom.app M) :=
  Function.bijective_iff_has_inverse.2 ⟨i.inv.app M,
    fun y => LinearMap.congr_fun (congrFun (congrArg Hom.app i.hom_inv_id) M) y,
    fun y => LinearMap.congr_fun (congrFun (congrArg Hom.app i.inv_hom_id) M) y⟩

end HQFT

/-- **A theory isomorphic to a state sum theory is one.** -/
theorem DefectTQFT.IsStateSumTheory.of_iso {X : Type v} [TopologicalSpace X] {x : X} {k : Type w}
    [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : G → ℕ}
    {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {γ : Grading G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {H H' : HQFT.{u} X x 2 k} (hH : IsStateSumTheory S γ φ H)
    (i : H ≅ H') : IsStateSumTheory S γ φ H' :=
  ofEquiv_eq_of_hom i.hom (bijective_app_hom i) ▸ hH.ofEquiv _

end
