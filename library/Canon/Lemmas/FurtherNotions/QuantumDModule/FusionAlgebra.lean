/-
Fusion families as homomorphisms of algebras.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.ProductForm

/-!
# Fusion families as homomorphisms of algebras

Let `A` be an algebra with a linear bijection `e : O → A`, such that the images of the canonical
matrices are a fusion family.  Then every fusion family over an algebra `X` is the image of this one
under exactly one homomorphism `A → X` (`exists_algHom_of_isFusionFamily`, `algHom_eq_of_lTensor`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]

/-- A family that becomes a fusion family in a larger algebra is one. -/
theorem isFusionFamily_of_injective {a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}
    {φ : X →ₐ[k] Y} (hφ : Function.Injective φ)
    (h : 𝓡.IsFusionFamily fun W hW => Algebra.TensorProduct.map (AlgHom.id k _) φ (a W hW)) :
    𝓡.IsFusionFamily a := by
  have hi : ∀ (E : Type _) [AddCommGroup E] [Module k E],
      Function.Injective (φ.toLinearMap.lTensor E) := fun E _ _ =>
    Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap hφ
  have hi' : ∀ (E : Type _) [AddCommGroup E] [Module k E], Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k E)) φ) := fun E _ _ s t hst => by
    rw [map_id_eq_lTensor, map_id_eq_lTensor] at hst
    exact hi _ hst
  refine ⟨hi' _ (h.trivial.trans (map_one _).symm), fun V W hV hW f hf => hi _ ?_,
    fun V W hV hW => hi' _ ?_⟩
  · have e : ∀ {E F : Type _} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
        (g : E →ₗ[k] F) (t : E ⊗[k] X),
        φ.toLinearMap.lTensor F (g.rTensor X t) = g.rTensor Y (φ.toLinearMap.lTensor E t) :=
      fun g t => by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          LinearMap.lTensor_comp_rTensor]
    have h' := h.natural V W hV hW f hf
    rw [map_id_eq_lTensor, map_id_eq_lTensor] at h'
    rw [e, e, h']
  · have h' := h.fusion V W hV hW
    rw [map_mul, map_mul, map_mul, map_id_firstLeg, map_id_secondLeg, map_id_tmul_one]
    exact h'

variable {A : Type*} [Ring A] [Algebra k A] (e : 𝓡.coefficientSpace ≃ₗ[k] A)

/-- A homomorphism is given by its values on the canonical matrices. -/
theorem algHom_eq_of_lTensor {f g : A →ₐ[k] X}
    (h : ∀ W hW, (f.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
      (g.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW)) : f = g := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨c, rfl⟩ := e.surjective x
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have h' := congrArg (fun t => TensorProduct.lid k X (ω.rTensor X t)) (h W hW)
  rwa [lid_rTensor_canonicalElement, lid_rTensor_canonicalElement] at h'

/-- The entry of the identity matrix of size one. -/
private theorem entry_one (Z : Type*) [Ring Z] [Algebra k Z] : TensorProduct.lid k Z
    ((LinearMap.applyₗ (1 : k)).rTensor Z (1 : Module.End k k ⊗[k] Z)) = 1 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact one_smul k 1

/-- **A fusion family is one homomorphism of algebras.** -/
theorem exists_algHom_of_isFusionFamily
    (he : 𝓡.IsFusionFamily fun W hW => e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW))
    {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c) :
    ∃ f : A →ₐ[k] X, ∀ W hW,
      (f.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) = c W hW := by
  obtain ⟨T, hT⟩ := exists_linearMap_of_natural c hc.natural
  have he' : ∀ W hW ω, e (𝓡.coefficient W hW ω) = TensorProduct.lid k A (ω.rTensor A
      (e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW))) := fun W hW ω =>
    (lid_rTensor_canonicalElement 𝓡 e.toLinearMap W hW ω).symm
  refine ⟨AlgHom.ofLinearMap (T ∘ₗ e.symm.toLinearMap) ?_ fun x y => ?_, fun W hW => ?_⟩
  · have h := he' _ 𝓡.trivial_mem (LinearMap.applyₗ (1 : k))
    rw [he.trivial] at h
    have h' : e.symm 1 = _ := (e.symm_apply_eq).2 ((entry_one A).symm.trans h.symm)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h', hT, hc.trivial]
    exact entry_one X
  · obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient p
    obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient q
    have h : e.symm (e (𝓡.coefficient V hV ω) * e (𝓡.coefficient W hW ψ)) =
        𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) (productForm 𝓡 V W hV hW ω ψ) := by
      rw [e.symm_apply_eq, he', he', he']
      exact (lid_rTensor_productForm 𝓡 V W hV hW he ω ψ).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, LinearEquiv.symm_apply_apply, hT]
    exact lid_rTensor_productForm 𝓡 V W hV hW hc ω ψ
  · refine lid_rTensor_ext fun ω => ?_
    rw [lid_rTensor_canonicalElement]
    exact (congrArg T (e.symm_apply_apply _)).trans (hT W hW ω)

end FurtherNotions.QuantumDModule

end
