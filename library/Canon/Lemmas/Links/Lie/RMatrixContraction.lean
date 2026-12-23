/-
The contraction of the classical Yang–Baxter equation with two linear forms.
-/
import Canon.Algebra.Lie.Bialgebra.Dressing

/-!
# The contracted classical Yang–Baxter equation

For a tensor `r` in `L ⊗ L` let `r₊ ξ = (ξ ⊗ 1) r` and `r₋ ξ = -(1 ⊗ ξ) r` be the two components of
the map from the dual of `L` to `L ⊕ L`. If `r` satisfies the classical Yang–Baxter equation, then
`⁅r₊ ξ, r₊ η⁆ = r₊ (ξ ∘ ad (r₋ η) - η ∘ ad (r₊ ξ))` for all linear forms `ξ` and `η`.
-/

noncomputable section

namespace Published.Lie

open TensorProduct HopfAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The contraction `a ⊗ (b ⊗ c) ↦ ξ(a) η(b) c`. -/
def contractTwo (ξ η : Module.Dual K L) : L ⊗[K] (L ⊗[K] L) →ₗ[K] L :=
  (TensorProduct.lid K L).toLinearMap ∘ₗ (TensorProduct.lid K (K ⊗[K] L)).toLinearMap ∘ₗ
    TensorProduct.map ξ (η.rTensor L)

theorem contractTwo_tmul (ξ η : Module.Dual K L) (a b c : L) :
    contractTwo ξ η (a ⊗ₜ[K] (b ⊗ₜ[K] c)) = (ξ a * η b) • c := by
  simp [contractTwo, mul_smul]

/-- The contraction of the classical Yang–Baxter expression of two tensors. -/
theorem contractTwo_yangBaxter (ξ η : Module.Dual K L) (r s : L ⊗[K] L) :
    let μ : L ⊗[K] L →ₗ[K] L := (LieModule.toModuleHom K L L : L ⊗[K] L →ₗ[K] L)
    let t := (TensorProduct.tensorTensorTensorComm K L L L L).toLinearMap
    contractTwo ξ η ((μ.rTensor (L ⊗[K] L) ∘ₗ t +
      (μ.rTensor L).lTensor L ∘ₗ (TensorProduct.assoc K L L L).symm.toLinearMap.lTensor L ∘ₗ
        (TensorProduct.assoc K L L (L ⊗[K] L)).toLinearMap +
      (TensorProduct.assoc K L L L).toLinearMap ∘ₗ μ.lTensor (L ⊗[K] L) ∘ₗ t) (r ⊗ₜ s)) =
      ⁅(dressingEmbedding r ξ).1, (dressingEmbedding s η).1⁆ +
        (dressingEmbedding s
          (η ∘ₗ (LieAlgebra.ad K L (dressingEmbedding r ξ).1 : L →ₗ[K] L))).1 -
        (dressingEmbedding s
          (ξ ∘ₗ (LieAlgebra.ad K L (dressingEmbedding r η).2 : L →ₗ[K] L))).1 := by
  intro μ t
  induction r using TensorProduct.induction_on with
  | zero => simp [dressingEmbedding_apply]
  | add r r' hr hr' =>
    rw [add_tmul, map_add, map_add, hr, hr', dressingEmbedding_add]
    simp only [LinearMap.add_apply, Prod.fst_add, Prod.snd_add, map_add, add_lie,
      LinearMap.comp_add]
    abel
  | tmul a b =>
    induction s using TensorProduct.induction_on with
    | zero => simp [dressingEmbedding_apply]
    | add s s' hs hs' =>
      rw [tmul_add, map_add, map_add, hs, hs', dressingEmbedding_add]
      simp only [LinearMap.add_apply, Prod.fst_add, lie_add]
      abel
    | tmul a' b' =>
      have μ' : ∀ x y : L, μ (x ⊗ₜ y) = ⁅x, y⁆ := fun x y => LieModule.toModuleHom_apply K L L x y
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, t,
        TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, map_add, contractTwo_tmul,
        dressingEmbedding_tmul]
      simp only [μ', smul_lie, lie_smul, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply, LieAlgebra.ad_apply, smul_eq_mul]
      module

/-- The contracted classical Yang–Baxter equation. -/
theorem lie_dressingEmbedding_fst {r : L ⊗[K] L} (hr : LieAlgebra.IsClassicalYangBaxter K r)
    (ξ η : Module.Dual K L) :
    ⁅(dressingEmbedding r ξ).1, (dressingEmbedding r η).1⁆ =
      (dressingEmbedding r (ξ ∘ₗ (LieAlgebra.ad K L (dressingEmbedding r η).2 : L →ₗ[K] L) -
        η ∘ₗ (LieAlgebra.ad K L (dressingEmbedding r ξ).1 : L →ₗ[K] L))).1 := by
  have h := contractTwo_yangBaxter ξ η r r
  have h0 : contractTwo ξ η (LieAlgebra.classicalYangBaxter K r) = 0 := by
    rw [hr, map_zero]
  rw [LieAlgebra.classicalYangBaxter, h, add_sub_assoc, add_eq_zero_iff_eq_neg, neg_sub] at h0
  rw [h0, map_sub, Prod.fst_sub]

end Published.Lie
