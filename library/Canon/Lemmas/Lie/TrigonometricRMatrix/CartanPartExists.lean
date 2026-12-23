import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPart

/-!
# Cartan parts with a given operator

An endomorphism of the Cartan subalgebra that adds up to the identity with its transpose and
sends `t - t'` to `-t'` for the elements of each label of the first set of a triple and of its
image is the operator of a compatible Cartan part. The Cartan subalgebra may be any subalgebra on
which the form is nondegenerate.

## Main results

* `LieAlgebra.BelavinDrinfeld.exists_isCompatibleCartanPart_of_bijective`: the Cartan part.
* `LieAlgebra.BelavinDrinfeld.exists_isCompatibleCartanPart_cartanOperator_eq`: the case of a Cartan
  subalgebra.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} {B : LinearMap.BilinForm ℂ g} {ι : Type*} {α : ι → Dual ℂ H}

/-- On a subalgebra on which the form is nondegenerate, an endomorphism with the two properties is
the operator of a compatible Cartan part. -/
theorem exists_isCompatibleCartanPart_of_bijective
    (hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)))
    (hB_symm : B.IsSymm) (T : BelavinDrinfeldTriple (H.dualForm B) α) (f : H →ₗ[ℂ] H)
    (hf : ∀ x y : H, B (f x : g) (y : g) + B (x : g) (f y : g) = B (x : g) (y : g))
    (hT : ∀ (γ : T.source) (t t' : H), (∀ h : H, B (t : g) (h : g) = α γ h) →
      (∀ h : H, B (t' : g) (h : g) = α (T.map γ) h) → f (t - t') = -t') :
    ∃ r₀ : H ⊗[ℂ] H, IsCompatibleCartanPart T r₀ ∧
      ∀ x : H, cartanOperator B r₀ (x : g) = (f x : g) := by
  have hsymm : LinearMap.BilinForm.IsSymm
      (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := ⟨fun u v ↦ hB_symm.eq _ _⟩
  obtain ⟨s, hs⟩ := (LinearMap.BilinForm.tensorOperator_bijective hbij).2 f
  refine ⟨TensorProduct.comm ℂ H H s, ?_⟩
  have hcomm : TensorProduct.comm ℂ H H (TensorProduct.comm ℂ H H s) = s := by
    rw [← TensorProduct.comm_symm]
    exact LinearEquiv.apply_symm_apply _ _
  have hop : ∀ x : H, cartanOperator B (TensorProduct.comm ℂ H H s) (x : g) = (f x : g) :=
    fun x ↦ by rw [cartanOperator_eq_restrict, hcomm, hs]
  refine ⟨⟨?_, fun γ ↦ ?_⟩, hop⟩
  · rw [hcomm, add_comm]
    refine (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hsymm s).mpr fun x y ↦ ?_
    rw [hs]
    exact hf x y
  · have hdual : ∀ χ : Dual ℂ H, ∃ t : H, ∀ z : H, B (t : g) (z : g) = χ z := fun χ ↦
      ⟨_, fun z ↦ LinearMap.congr_fun (hbij.2 χ).choose_spec z⟩
    obtain ⟨t, ht⟩ := hdual (α γ)
    obtain ⟨t', ht'⟩ := hdual (α (T.map γ))
    refine hbij.1 (LinearMap.ext fun h ↦ ?_)
    rw [map_zero, LinearMap.zero_apply]
    simp only [LinearMap.compl₁₂_apply, map_add, LinearMap.add_apply]
    change B (TensorProduct.lid ℂ H ((α (T.map γ)).rTensor H (TensorProduct.comm ℂ H H s)) : g)
        (h : g) +
      B (TensorProduct.rid ℂ H ((α γ).lTensor H (TensorProduct.comm ℂ H H s)) : g) (h : g) = 0
    rw [apply_lid_rTensor hB_symm _ ht' h, apply_rid_lTensor hB_symm _ ht, hop, hop]
    have h1 := hf t' h
    have h2 := congrArg (fun v : H ↦ B (v : g) (h : g)) (hT γ t t' ht ht')
    simp only [map_sub, AddSubgroupClass.coe_sub, NegMemClass.coe_neg, LinearMap.sub_apply,
      map_neg, LinearMap.neg_apply] at h2
    linear_combination h1 + h2

/-- An endomorphism of a Cartan subalgebra with the two properties is the operator of a compatible
Cartan part. -/
theorem exists_isCompatibleCartanPart_cartanOperator_eq [IsKilling ℂ g] [H.IsCartanSubalgebra]
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)
    (T : BelavinDrinfeldTriple (H.dualForm B) α) (f : H →ₗ[ℂ] H)
    (hf : ∀ x y : H, B (f x : g) (y : g) + B (x : g) (f y : g) = B (x : g) (y : g))
    (hT : ∀ (γ : T.source) (t t' : H), (∀ h : H, B (t : g) (h : g) = α γ h) →
      (∀ h : H, B (t' : g) (h : g) = α (T.map γ) h) → f (t - t') = -t') :
    ∃ r₀ : H ⊗[ℂ] H, IsCompatibleCartanPart T r₀ ∧
      ∀ x : H, cartanOperator B r₀ (x : g) = (f x : g) :=
  exists_isCompatibleCartanPart_of_bijective (bijective_restrict_cartan hB hB_inv) hB_symm T f hf hT

end LieAlgebra.BelavinDrinfeld

end
