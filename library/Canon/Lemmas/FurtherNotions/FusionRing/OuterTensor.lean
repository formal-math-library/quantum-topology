/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.FurtherNotions.FusionRing.DoubleTensor
import Mathlib.Algebra.Lie.DirectSum

/-!
# Outer tensor products of modules of affine Lie algebras

For Lie algebras `g j` with invariant forms `κ j` and levels `ℓ j`, the product of the `g j` has the
invariant form `∑ j, ℓ j * κ j`.  At level `1` of its affine algebra the loops act on the tensor
product of modules of the levels `ℓ j`, each factor of a loop on its own module.  The conformal
blocks of such outer tensor products are multiplicative.

## Main definitions

* `FurtherNotions.FusionRing.productForm`: the form of the product.
* `FurtherNotions.FusionRing.outerTensor`: the outer tensor product.

## Main results

* `FurtherNotions.FusionRing.finrank_conformalBlocks_outerTensor`: the dimension of the conformal
  blocks is the product of the dimensions for the factors.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff DirectSum
open CFT LieAlgebra LieAlgebra.AffineLaurent LaurentSeries Module PiTensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.FusionRing

variable {J : Type*} [Fintype J] {g : J → Type*} [∀ j, LieRing (g j)] [∀ j, LieAlgebra ℂ (g j)]
  {κ : ∀ j, LinearMap.BilinForm ℂ (g j)} (ℓ : J → ℂ)

variable (κ) in
/-- The invariant form of a product of Lie algebras: the sum of the forms of the factors, each
multiplied by the level of the factor. -/
def productForm : LinearMap.BilinForm ℂ (⨁ j, g j) :=
  ∑ j, ℓ j • (κ j).compl₁₂ (DirectSum.component ℂ J g j) (DirectSum.component ℂ J g j)

/-- The values of the form of the product. -/
theorem productForm_apply (x y : ⨁ j, g j) :
    productForm κ ℓ x y = ∑ j, ℓ j * κ j (x j) (y j) := by
  simp only [productForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The form of the product is invariant if those of the factors are. -/
theorem productForm_lieInvariant (hκ : ∀ j, (κ j).lieInvariant (g j)) :
    (productForm κ ℓ).lieInvariant (⨁ j, g j) := fun x y z => by
  rw [productForm_apply, productForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [DirectSum.bracket_apply, DirectSum.bracket_apply, hκ, mul_neg]

/-- The form of the product is symmetric if those of the factors are. -/
theorem productForm_isSymm (hκs : ∀ j, (κ j).IsSymm) : (productForm κ ℓ).IsSymm :=
  ⟨fun x y => by
    rw [productForm_apply, productForm_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [← (hκs j).eq]⟩

variable {ℓ} [DecidableEq J] {hκ : ∀ j, (κ j).lieInvariant (g j)} {hκs : ∀ j, (κ j).IsSymm}
  {M : J → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)]
  (ρ : ∀ j, LevelModule (hκ j) (hκs j) (ℓ j) (M j))

/-- The loops of the product, acting on the tensor product. -/
def outerLoop : LaurentSeries ℂ ⊗[ℂ] (⨁ j, g j) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] j, M j) :=
  tupleOperator M ∘ₗ LinearMap.pi fun j => (ρ j).toLieHom.toLinearMap ∘ₗ
    loop (hκ j) (hκs j) ∘ₗ (DirectSum.component ℂ J g j).lTensor _

/-- The action of the loop `c x`, in which each factor acts by its own component of `x`. -/
theorem outerLoop_tmul (c : LaurentSeries ℂ) (x : ⨁ j, g j) :
    outerLoop ρ (c ⊗ₜ x) =
      tupleOperator M fun j => (ρ j).toLieHom (loop (hκ j) (hκs j) (c ⊗ₜ x j)) :=
  rfl

/-- The commutator of two loops. -/
theorem outerLoop_commutator (c d : LaurentSeries ℂ) (x y : ⨁ j, g j) :
    ⁅outerLoop ρ (c ⊗ₜ x), outerLoop ρ (d ⊗ₜ y)⁆ = outerLoop ρ ((c * d) ⊗ₜ ⁅x, y⁆) +
      (residuePairing ℂ c d * productForm κ ℓ x y) • 1 := by
  rw [LieRing.of_associative_ring_bracket, outerLoop_tmul, outerLoop_tmul, outerLoop_tmul,
    tupleOperator_commutator]
  have h : ∀ j, (ρ j).toLieHom (loop (hκ j) (hκs j) (c ⊗ₜ x j)) *
        (ρ j).toLieHom (loop (hκ j) (hκs j) (d ⊗ₜ y j)) -
      (ρ j).toLieHom (loop (hκ j) (hκs j) (d ⊗ₜ y j)) *
        (ρ j).toLieHom (loop (hκ j) (hκs j) (c ⊗ₜ x j)) =
      (ρ j).toLieHom (loop (hκ j) (hκs j) ((c * d) ⊗ₜ ⁅x, y⁆ j)) +
        (residuePairing ℂ c d * (ℓ j * κ j (x j) (y j))) • 1 := fun j => by
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, loop_lie_loop, map_add, map_smul,
      (ρ j).map_center, smul_smul, DirectSum.bracket_apply]
    ring_nf
  simp only [tupleOperator_apply, Pi.sub_apply, Pi.mul_apply, h, map_add, map_smul, factorMap_one,
    Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, productForm_apply]

/-- The action of the affine algebra of the product on the tensor product. -/
def outerAction : AffineLaurent _ (productForm_lieInvariant ℓ hκ) (productForm_isSymm ℓ hκs) →ₗ[ℂ]
    Module.End ℂ (⨂[ℂ] j, M j) where
  toFun z := outerLoop ρ ((ofProd _).symm z).1 +
    (TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm z).2) • 1
  map_add' z w := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' r z := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
      RingHom.id_apply, smul_add, smul_smul]

/-- The affine algebra of the product acts on loops by `FurtherNotions.FusionRing.outerLoop`. -/
theorem outerAction_loop (l : LaurentSeries ℂ ⊗[ℂ] (⨁ j, g j)) :
    outerAction ρ (loop _ _ l) = outerLoop ρ l := by
  simp [outerAction, loop]

/-- The central element of the affine algebra of the product acts by the identity. -/
theorem outerAction_center : outerAction ρ (AffineLaurent.center _ _) = 1 := by
  simp [outerAction, AffineLaurent.center]

/-- The action respects brackets. -/
theorem outerAction_lie
    (z w : AffineLaurent _ (productForm_lieInvariant ℓ hκ) (productForm_isSymm ℓ hκs)) :
    outerAction ρ ⁅z, w⁆ = ⁅outerAction ρ z, outerAction ρ w⁆ := by
  obtain ⟨l, a, rfl⟩ := exists_eq_loop_add z
  obtain ⟨l', a', rfl⟩ := exists_eq_loop_add w
  have hc : ∀ (a : ℂ) (T : Module.End ℂ (⨂[ℂ] j, M j)), ⁅a • (1 : Module.End ℂ _), T⁆ = 0 :=
    fun a T => by
      rw [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        sub_self]
  have hc' : ∀ (a : ℂ) (T : Module.End ℂ (⨂[ℂ] j, M j)), ⁅T, a • (1 : Module.End ℂ _)⁆ = 0 :=
    fun a T => by rw [← lie_skew, hc, neg_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, center_lie, lie_center_eq_zero, smul_zero,
    add_zero, map_add, map_smul, outerAction_center, hc, hc', outerAction_loop]
  induction l with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_lie, hp, hq]
  | tmul f x =>
    induction l' with
    | zero => simp
    | add p q hp hq => simp only [map_add, lie_add, hp, hq]
    | tmul h y =>
      rw [loop_lie_loop, map_add, map_smul, outerAction_center, outerAction_loop,
        outerLoop_commutator]

/-- **The outer tensor product** of modules of the levels `ℓ j`: the tensor product of the modules,
on which a loop of the product of the Lie algebras acts by the sum of the actions of its components,
each on its own module.  It has the level `1` for the form `productForm κ ℓ`. -/
def outerTensor : LevelModule (productForm_lieInvariant ℓ hκ) (productForm_isSymm ℓ hκs) (1 : ℂ)
    (⨂[ℂ] j, M j) :=
  ⟨{ outerAction ρ with map_lie' := outerAction_lie ρ _ _ },
    (outerAction_center ρ).trans (one_smul ℂ 1).symm⟩

/-- A loop of the product acts through its components. -/
theorem outerTensor_loop (c : LaurentSeries ℂ) (x : ⨁ j, g j) :
    (outerTensor ρ).toLieHom (loop _ _ (c ⊗ₜ x)) =
      ∑ j, factorMap M j ((ρ j).toLieHom (loop (hκ j) (hκs j) (c ⊗ₜ x j))) :=
  (outerAction_loop ρ _).trans ((outerLoop_tmul ρ c x).trans (tupleOperator_apply _))

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → J → Type*} [∀ i j, AddCommGroup (H i j)]
  [∀ i j, Module ℂ (H i j)]

omit [Fintype J] in
/-- An operator on one of the factors, in the two orders of the indices. -/
theorem swap_factorMap {σ : (⨂[ℂ] i, ⨂[ℂ] j, H i j) ≃ₗ[ℂ] ⨂[ℂ] j, ⨂[ℂ] i, H i j}
    (hσ : ∀ m : ∀ i j, H i j,
      σ (tprod ℂ fun i => tprod ℂ (m i)) = tprod ℂ fun j => tprod ℂ fun i => m i j)
    (i : ι) (j : J) (a : Module.End ℂ (H i j)) (v : ⨂[ℂ] i, ⨂[ℂ] j, H i j) :
    σ (factorMap _ i (factorMap (H i) j a) v) =
      factorMap (fun j => ⨂[ℂ] i, H i j) j (factorMap (fun i => H i j) i a) (σ v) := by
  refine LinearMap.congr_fun (ext_tprod_tprod (f := σ.toLinearMap ∘ₗ factorMap _ i _)
    (f' := factorMap (fun j => ⨂[ℂ] i, H i j) j _ ∘ₗ σ.toLinearMap) fun m => ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, factorMap_tprod, hσ]
  have h : Function.update (fun i => tprod ℂ (m i)) i
      (tprod ℂ (Function.update (m i) j (a (m i j)))) =
      fun i' => tprod ℂ (Function.update m i (Function.update (m i) j (a (m i j))) i') :=
    funext fun i' => (Function.apply_update (fun i => tprod ℂ (s := H i)) m i _ i').symm
  rw [h, hσ]
  refine congrArg _ (funext fun j' => ?_)
  rcases eq_or_ne j' j with rfl | hj
  · rw [Function.update_self]
    refine congrArg _ (funext fun i' => ?_)
    rcases eq_or_ne i' i with rfl | hi
    · rw [Function.update_self, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · rw [Function.update_of_ne hj]
    refine congrArg _ (funext fun i' => ?_)
    rcases eq_or_ne i' i with rfl | hi
    · rw [Function.update_self, Function.update_of_ne hj]
    · rw [Function.update_of_ne hi]

variable (π : ∀ i j, LevelModule (hκ j) (hκs j) (ℓ j) (H i j))

/-- The relations of outer tensor products are those with a relation as a factor. -/
theorem exists_map_tupleRelations (E : Submodule ℂ (ι → LaurentSeries ℂ)) :
    ∃ σ : (⨂[ℂ] i, ⨂[ℂ] j, H i j) ≃ₗ[ℂ] ⨂[ℂ] j, ⨂[ℂ] i, H i j,
      (tupleRelations (fun i => outerTensor (π i)) E).map σ.toLinearMap =
        tensorRelations fun j => tupleRelations (fun i => π i j) E := by
  obtain ⟨σ, hσ⟩ := exists_swap (K := ℂ) (M := H)
  have key : ∀ (c : ι → LaurentSeries ℂ) (x : ⨁ j, g j) (v : ⨂[ℂ] i, ⨂[ℂ] j, H i j),
      σ (tupleAction (fun i => outerTensor (π i)) c x v) =
        ∑ j, factorMap (fun j => ⨂[ℂ] i, H i j) j (tupleAction (fun i => π i j) c (x j)) (σ v) := by
    intro c x v
    simp only [tupleAction_apply, loopMap_apply, outerTensor_loop, map_sum, LinearMap.sum_apply,
      swap_factorMap hσ]
    exact Finset.sum_comm
  refine ⟨σ, le_antisymm ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, x, v, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, key]
    refine sum_mem fun j _ => ?_
    induction σ v using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      rw [map_smul, factorMap_tprod]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨j, _, by
        rw [Function.update_self]
        exact Submodule.subset_span ⟨c, hc, _, _, rfl⟩, rfl⟩)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, t, ht, rfl⟩
    suffices h : tupleRelations (fun i => π i j) E ≤
        ((tupleRelations (fun i => outerTensor (π i)) E).map σ.toLinearMap).comap
          ((PiTensorProduct.tprod ℂ).toLinearMap t j) by
      have h1 := h ht
      rwa [Submodule.mem_comap, MultilinearMap.toLinearMap_apply, Function.update_eq_self] at h1
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, x, v, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨c, hc, DirectSum.of g j x,
      σ.symm (tprod ℂ (Function.update t j v)), rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, key, LinearEquiv.apply_symm_apply, Finset.sum_eq_single j,
      DirectSum.of_eq_same, factorMap_tprod, Function.update_idem, Function.update_self]
    · rfl
    · intro j' _ hj'
      rw [DirectSum.of_eq_of_ne _ _ _ hj', map_zero, map_zero, LinearMap.zero_apply]
    · exact fun h => absurd (Finset.mem_univ j) h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty ι]

/-- The conformal blocks have the dimension of the coinvariants. -/
theorem finrank_conformalBlocks_eq_quotient {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
    {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] (P : InsertionData X ι)
    (ρ : ∀ i, LevelModule hκ hκs ℓ (H i)) : finrank ℂ (conformalBlocks P ρ) =
      finrank ℂ ((⨂[ℂ] i, H i) ⧸ tupleRelations ρ P.expansions) := by
  rw [← conformalRelations_eq_tupleRelations]
  exact (conformalRelations P ρ).dualQuotEquivDualAnnihilator.symm.finrank_eq.trans
    Subspace.dual_finrank_eq

/-- **Conformal blocks of outer tensor products** are multiplicative. -/
theorem finrank_conformalBlocks_outerTensor (P : InsertionData X ι) :
    finrank ℂ (conformalBlocks P fun i => outerTensor (π i)) =
      ∏ j, finrank ℂ (conformalBlocks P fun i => π i j) := by
  obtain ⟨σ, hσ⟩ := exists_map_tupleRelations π P.expansions
  simp only [finrank_conformalBlocks_eq_quotient]
  rw [(Submodule.Quotient.equiv _ _ σ hσ).finrank_eq, finrank_quotient_tensorRelations]

end Blocks

end FurtherNotions.FusionRing
