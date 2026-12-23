import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.ClassicalRMatrix.CayleyPairs
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator

/-!
# A multiple of the Killing form on a Cartan subalgebra

For a nonzero multiple `B` of the Killing form the restriction to a Cartan subalgebra is perfect,
the induced form on linear forms is the corresponding multiple of the Killing one, and the
operator of a tensor in the Cartan subalgebra evaluates on the elements of linear forms by
contraction.

## Main results

* `LieAlgebra.BelavinDrinfeld.dualForm_eq_mul`: the form on the dual of the Cartan subalgebra.
* `LieAlgebra.BelavinDrinfeld.tensorOperator_restrict_symm`: contraction of a Cartan tensor.
* `LieAlgebra.BelavinDrinfeld.linearMap_ext_rootVectors`: maps agreeing on the Cartan subalgebra
  and on nonzero root vectors are equal.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {B : LinearMap.BilinForm K g} {c : K}

omit [CharZero K] [FiniteDimensional K g] [H.IsCartanSubalgebra] [IsTriangularizable K H g] in
/-- A nonzero multiple of the Killing form is nondegenerate, symmetric and invariant. -/
theorem nondegenerate_of_eq_mul (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) :
    B.Nondegenerate ∧ B.IsSymm ∧ B.lieInvariant g := by
  have hs : B.IsSymm := ⟨fun x y ↦ by
    simp only [hB, LieModule.traceForm_comm K g g x y]⟩
  refine ⟨?_, hs, fun x y z ↦ ?_⟩
  · refine hs.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
    refine (IsKilling.killingForm_nondegenerate K g).1 x fun y ↦ ?_
    simpa [hB, hc] using hx y
  · rw [hB, hB, LieModule.traceForm_lieInvariant K g g x y z, mul_neg]

omit [CharZero K] [IsTriangularizable K H g] in
theorem restrict_symm_apply (hB : ∀ x y, B x y = c * killingForm K g x y) (μ : Dual K H) (t : H) :
    B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) ((cartanEquivDual H).symm μ) t =
      c * μ t := by
  simp [hB, killingForm_cartanEquivDual_symm]

omit [CharZero K] [IsTriangularizable K H g] in
/-- The restriction to the Cartan subalgebra is perfect. -/
theorem bijective_restrict (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) := by
  refine ⟨fun x y h ↦ ?_, fun l ↦ ⟨c⁻¹ • (cartanEquivDual H).symm l, ?_⟩⟩
  · refine (cartanEquivDual H).injective (LinearMap.ext fun t ↦ mul_left_cancel₀ hc ?_)
    rw [← restrict_symm_apply hB, ← restrict_symm_apply hB, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, h]
  · ext t
    rw [map_smul, LinearMap.smul_apply, restrict_symm_apply hB, smul_eq_mul,
      inv_mul_cancel_left₀ hc]

omit [CharZero K] [IsTriangularizable K H g] in
/-- The induced form on linear forms. -/
theorem dualForm_eq_mul (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (μ ν : Dual K H) : H.dualForm B μ ν = c⁻¹ * μ ((cartanEquivDual H).symm ν) := by
  have h : ∀ (l : Dual K H) (z : H),
      B ((c⁻¹ • (cartanEquivDual H).symm l : H) : g) z = l z := fun l z ↦ by
    rw [hB, SetLike.val_smul, map_smul, LinearMap.smul_apply,
      killingForm_cartanEquivDual_symm, smul_eq_mul, mul_inv_cancel_left₀ hc]
  rw [H.dualForm_eq_apply_of_forall_apply_eq (bijective_restrict hc hB) (h μ) (h ν), h, map_smul,
    smul_eq_mul]

omit [CharZero K] [IsTriangularizable K H g] in
/-- The operator of a Cartan tensor on the element of a linear form. -/
theorem tensorOperator_restrict_symm (hB : ∀ x y, B x y = c * killingForm K g x y)
    (t : H ⊗[K] H) (μ : Dual K H) :
    LinearMap.BilinForm.tensorOperator (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g)) t
        ((cartanEquivDual H).symm μ) =
      c • TensorProduct.lid K H (μ.rTensor H t) := by
  induction t with
  | zero => simp
  | tmul a b =>
    have : B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g) a ((cartanEquivDual H).symm μ) =
        c * μ a := by
      simp [hB, LieModule.traceForm_comm K g g (a : g), killingForm_cartanEquivDual_symm]
    rw [LinearMap.BilinForm.tensorOperator_tmul, this, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, mul_smul]
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

omit [CharZero K] [IsKilling K g] [FiniteDimensional K g] [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] in
/-- Contracting the second leg is contracting the first leg of the flipped tensor. -/
theorem rid_lTensor_eq_lid_rTensor_comm (t : H ⊗[K] H) (μ : Dual K H) :
    TensorProduct.rid K H (μ.lTensor H t) =
      TensorProduct.lid K H (μ.rTensor H (TensorProduct.comm K H H t)) := by
  induction t with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [map_add, hx, hy]

/-- Linear maps which agree on the Cartan subalgebra and on a nonzero vector of every root are
equal. -/
theorem linearMap_ext_rootVectors {M : Type*} [AddCommGroup M] [Module K M] {F G : g →ₗ[K] M}
    (base : (rootSystem H).Base) {e : Dual K H → g}
    (he : ∀ k : H.root, e ((rootSystem H).root k) ∈ rootSpace H k.1 ∧
      e ((rootSystem H).root k) ≠ 0)
    (hH : ∀ x ∈ H, F x = G x)
    (hroot : ∀ k : H.root, F (e ((rootSystem H).root k)) = G (e ((rootSystem H).root k))) :
    F = G := by
  have hk : ∀ k : H.root, (rootSpace H k.1).toSubmodule ≤ LinearMap.eqLocus F G := fun k x hx ↦ by
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (he k).1 (he k).2 hx
    change F _ = G _
    rw [map_smul, map_smul, hroot k]
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨p, hp, t, ht, m, hm, rfl⟩ := exists_triangular_decomposition base x
  have hp' : posRootSpan base ≤ LinearMap.eqLocus F G := iSup_le fun β ↦ hk β.1
  have hm' : negRootSpan base ≤ LinearMap.eqLocus F G := iSup_le fun β ↦ hk β.1
  simp only [map_add, show F p = G p from hp' hp, show F m = G m from hm' hm, hH t ht]

end LieAlgebra.BelavinDrinfeld
