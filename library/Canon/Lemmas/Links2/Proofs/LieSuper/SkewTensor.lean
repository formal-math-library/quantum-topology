import Canon.Lemmas.LieSuper.Ladder.BrauerBracket
import Canon.Lemmas.Links2.Proofs.LieSuper.SymmetricTensor
import Canon.Published2.SuperLinear.SkewTensor

/-!
# Skew-symmetric tensors over a super vector space

The proofs describe a tensor with two factors over a super vector space by its coefficients in a
homogeneous basis and call the coefficients skew-symmetric if `x_ba = -(-1)^(|a||b|) x_ab`.  These
are the coefficients of the official skew-symmetric tensors.

## Main results

* `Published2.Links.SuperForm.isSkew_iff`: the two notions agree.
-/

open scoped TensorProduct

namespace Published2.Links.SuperForm

variable {K : Type*} [Field K] {I : Type*} (F : LieSuper.FormData K I) {V : Type*} [AddCommGroup V]
  [Module K V] (𝓛 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝓛] (b : Module.Basis I K V)
  (hb : ∀ a, b a ∈ 𝓛 (F.ε a))
include hb

/-- The official exchange of the factors in the coefficients of a homogeneous basis. -/
theorem repr_superSwap (t : V ⊗[K] V) (a c : I) :
    (b.tensorProduct b).repr (TensorProduct.superSwap 𝓛 t) (a, c) =
      F.κ c a * (b.tensorProduct b).repr t (c, a) := by
  suffices h : Finsupp.lapply (a, c) ∘ₗ (b.tensorProduct b).repr.toLinearMap ∘ₗ
      (TensorProduct.superSwap 𝓛).toLinearMap =
        F.κ c a • Finsupp.lapply (c, a) ∘ₗ (b.tensorProduct b).repr.toLinearMap from
    LinearMap.congr_fun h t
  refine (b.tensorProduct b).ext fun ⟨i, j⟩ => ?_
  have hs : ∀ i j : ZMod 2, (((-1 : ℤˣ) ^ (i * j) : ℤˣ) : ℤ) =
      if j = 1 ∧ i = 1 then -1 else 1 := by decide
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    Module.Basis.tensorProduct_apply, SymmetricTensor.superSwap_tmul 𝓛 (hb i) (hb j), map_zsmul,
    Finsupp.lapply_apply, Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, hs]
  by_cases h1 : i = c
  · by_cases h2 : j = a
    · subst h1 h2
      rw [LieSuper.FormData.κ]
      split_ifs <;> simp
    · simp [h2]
  · simp [h1]

/-- A function of two indices is skew-symmetric in the sense of the proofs exactly if it gives the
coefficients of an official skew-symmetric tensor, in any homogeneous basis. -/
theorem isSkew_iff [Fintype I] (x : I → I → K) :
    F.IsSkew x ↔ ∑ a, ∑ c, x a c • (b a ⊗ₜ[K] b c) ∈ SuperLinear.skewTensors 𝓛 := by
  classical
  have hx : ∀ a c, (b.tensorProduct b).repr (∑ a, ∑ c, x a c • (b a ⊗ₜ[K] b c)) (a, c) = x a c := by
    intro a c
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [SuperLinear.skewTensors, LinearMap.mem_eqLocus, ← (b.tensorProduct b).repr.injective.eq_iff,
    Finsupp.ext_iff, Prod.forall]
  refine forall₂_congr fun a c => ?_
  have h := repr_superSwap F 𝓛 b hb (∑ a, ∑ c, x a c • (b a ⊗ₜ[K] b c)) a c
  rw [hx] at h
  simp only [LinearEquiv.coe_coe, h, LinearMap.neg_apply, LinearMap.id_apply, map_neg,
    Finsupp.neg_apply, hx, F.κ_comm c a]
  refine ⟨fun h => by rw [h, mul_neg, F.κ_mul_self_mul], fun h => ?_⟩
  rw [← F.κ_mul_self_mul a c (x c a), h, mul_neg]

end Published2.Links.SuperForm
