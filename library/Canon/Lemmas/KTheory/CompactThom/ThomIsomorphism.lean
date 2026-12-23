/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.ThomCompose
import Canon.Lemmas.KTheory.CompactThom.UnitaryActions
import Canon.Lemmas.KTheory.Spinors.DirectSum

/-!
# The Thom isomorphism of compact groups

Multiplication by the Thom class of a module of spinors is an isomorphism of the equivariant `K_0`
of an algebra with that of the functions on the representation with values in the algebra, for
every compact group.  The double of the representation is a complex one, for which the
isomorphism is known, and the isomorphism of the double is the square of that of the representation.

## Main results

* `KTheory.SpinorModule.k0EquivSpaceCurry_thomHom_prod`: the Thom homomorphism of a product.
* `KTheory.SpinorModule.thomHom_bijective_of_compact`: the Thom isomorphism.
-/

noncomputable section

open Matrix Topology

namespace KTheory.SpinorModule

section double

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)

include S in
/-- **The double of a representation with spinors is a unitary one.** -/
theorem exists_unitary_double :
    ∃ (γ : G →* Matrix.unitaryGroup (Fin (2 * S.m)) ℂ) (e : (V × V) ≃L[ℝ] (Fin (2 * S.m) → ℂ)),
      Continuous γ ∧ (∀ (g : G) v, e (g • v) = (γ g).val *ᵥ e v) ∧
        ∀ v, q v.1 + q v.2 = linesNorm (e v) := by
  have := S.finiteDimensional
  obtain ⟨e₀, he₀⟩ := FurtherNotions.exists_spinor_coordinates S
  choose act hact using S.exists_linearMap_smul
  let M : G →* Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) ℝ :=
    { toFun := fun g => LinearMap.toMatrix' (e₀.toLinearMap ∘ₗ act g ∘ₗ e₀.symm.toLinearMap)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        congr 1
        exact LinearMap.ext fun x => by simp [hact]
      map_mul' := fun g h => by
        rw [← LinearMap.toMatrix'_comp]
        congr 1
        exact LinearMap.ext fun x => by simp [hact, mul_smul] }
  have hM : ∀ g v, M g *ᵥ e₀ v = e₀ (g • v) := fun g v => by
    refine (LinearMap.toMatrix'_mulVec _ _).trans ?_
    simp [hact]
  have hMM : ∀ g, (M g)ᵀ * M g = 1 := fun g => by
    have hs : ∀ x, (M g *ᵥ x) ⬝ᵥ (M g *ᵥ x) = x ⬝ᵥ x := fun x => by
      obtain ⟨v, rfl⟩ := e₀.surjective x
      rw [hM, he₀, he₀, S.form_smul]
    have hd : ∀ x y, (M g *ᵥ x) ⬝ᵥ (M g *ᵥ y) = x ⬝ᵥ y := fun x y => by
      have h := hs (x + y)
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_dotProduct,
        dotProduct_add, dotProduct_add, hs, hs, dotProduct_comm (M g *ᵥ y),
        dotProduct_comm y x] at h
      linarith
    ext i j
    have h := hd (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rw [Pi.single_apply, one_apply]
  let γ : G →* Matrix.unitaryGroup (Fin (2 * S.m)) ℂ :=
    ((Complex.ofRealHom.mapMatrix.toMonoidHom).comp M).codRestrict _ fun g => by
      rw [mem_unitaryGroup_iff']
      show ((M g).map Complex.ofRealHom)ᴴ * (M g).map Complex.ofRealHom = 1
      rw [show ((M g).map Complex.ofRealHom)ᴴ = (M g)ᵀ.map Complex.ofRealHom from
        Matrix.ext fun i j => Complex.conj_ofReal _, ← Matrix.map_mul, hMM,
        Matrix.map_one _ (map_zero _) (map_one _)]
  let f : V × V →ₗ[ℝ] (Fin (2 * S.m) → ℂ) :=
    { toFun := fun v j => ⟨e₀ v.1 j, e₀ v.2 j⟩
      map_add' := fun v w => funext fun j => by simp [Complex.ext_iff]
      map_smul' := fun r v => funext fun j => by simp [Complex.ext_iff] }
  have hf : Function.Bijective f := by
    refine ⟨fun v w h => Prod.ext (e₀.injective (funext fun j => ?_))
      (e₀.injective (funext fun j => ?_)), fun z => ⟨(e₀.symm fun j => (z j).re,
        e₀.symm fun j => (z j).im), funext fun j => ?_⟩⟩
    · exact congrArg Complex.re (congrFun h j)
    · exact congrArg Complex.im (congrFun h j)
    · simp [f]
  refine ⟨γ, (LinearEquiv.ofBijective f hf).toContinuousLinearEquiv, ?_, fun g v => ?_, fun v => ?_⟩
  · refine Continuous.subtype_mk (continuous_matrix fun i j => Complex.continuous_ofReal.comp ?_) _
    have h : ∀ g, M g i j = e₀ (g • e₀.symm (Pi.single j 1)) i := fun g => by
      rw [← hM, e₀.apply_symm_apply, mulVec_single_one]
      rfl
    rw [show (fun g => M g i j) = _ from funext h]
    exact (continuous_apply i).comp (e₀.toContinuousLinearEquiv.continuous.comp
      (continuous_id.smul continuous_const))
  · refine funext fun j => ?_
    show (⟨e₀ (g • v.1) j, e₀ (g • v.2) j⟩ : ℂ) = ∑ k, (M g j k : ℂ) * ⟨e₀ v.1 k, e₀ v.2 k⟩
    rw [← hM, ← hM]
    refine Complex.ext ?_ ?_
    · simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct]
  · rw [← he₀, ← he₀, linesNorm, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = ‖(⟨e₀ v.1 j, e₀ v.2 j⟩ : ℂ)‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_mk]

end double

section product

variable {G V₁ V₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁] [T2Space V₁] [LocallyCompactSpace V₁]
  [MulAction G V₁] [ContinuousSMul G V₁] {q₁ : V₁ → ℝ} (S₁ : SpinorModule G V₁ q₁)
  [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₂] [T2Space V₂] [LocallyCompactSpace V₂]
  [MulAction G V₂] [ContinuousSMul G V₂] {q₂ : V₂ → ℝ} (S₂ : SpinorModule G V₂ q₂)
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] (α : AlgAction G A)

/-- **The Thom homomorphism of a product** is the composite of the Thom homomorphisms. -/
theorem k0EquivSpaceCurry_thomHom_prod (y : α.k0) :
    α.k0EquivSpaceCurry ((S₁.prod S₂).thomHom α y) =
      S₁.thomHom (α.zeroAtInftySpace V₂) (S₂.thomHom α y) :=
  α.thomHom_prod _ _ _ ((congrArg _ (S₁.symbolClass_prod S₂)).trans
    (S₁.isProperSymbol.map_symbolClass_sum S₂.isProperSymbol _ _ _ _)) y

/-- The Thom homomorphism of a factor is injective when that of a product is. -/
theorem thomHom_injective_of_prod (h : Function.Injective ((S₁.prod S₂).thomHom α)) :
    Function.Injective (S₂.thomHom α) := fun y z hyz => by
  have hc := S₁.k0EquivSpaceCurry_thomHom_prod S₂ α
  refine h (α.k0EquivSpaceCurry.injective ?_)
  rw [hc, hc, hyz]

/-- The Thom homomorphism of a factor is bijective when that of a product is and that of the other
factor is injective. -/
theorem thomHom_bijective_of_prod (h : Function.Bijective ((S₁.prod S₂).thomHom α))
    (h' : Function.Injective (S₁.thomHom (α.zeroAtInftySpace V₂))) :
    Function.Bijective (S₂.thomHom α) := by
  refine ⟨S₁.thomHom_injective_of_prod S₂ α h.1, fun w => ?_⟩
  obtain ⟨y, hy⟩ := h.2 (α.k0EquivSpaceCurry.symm (S₁.thomHom (α.zeroAtInftySpace V₂) w))
  refine ⟨y, h' ?_⟩
  rw [← S₁.k0EquivSpaceCurry_thomHom_prod S₂ α, hy, AddEquiv.apply_symm_apply]

end product

section isomorphism

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyCompactSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q) {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] (α : AlgAction G A)

/-- **The Thom isomorphism** of a compact group. -/
theorem thomHom_bijective_of_compact : Function.Bijective (S.thomHom α) := by
  obtain ⟨γ, e, hγ, he, hq⟩ := S.exists_unitary_double
  refine S.thomHom_bijective_of_prod S α ((S.prod S).thomHom_bijective_of_unitary hγ e he hq _)
    (S.thomHom_injective_of_prod S _ ?_)
  exact ((S.prod S).thomHom_bijective_of_unitary hγ e he hq _).1

end isomorphism

end KTheory.SpinorModule

end
