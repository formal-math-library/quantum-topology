import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Points of the cone of a cokernel

For a map `u : N' → N` of `R`-modules, the points over a field-valued point `R → K` of the cone
`Spec Sym (coker u)` are the covectors on `K ⊗ N` killed by the transpose of `u`. For the complex
computing the tangent of a stack of local systems this identifies the fibre of the cone of `H¹`
with the dual of the top de Rham cohomology at that local system.

## Main results

* `SymmetricAlgebra.cokernelPointsEquiv`: the identification, with its values on generators.
* `SymmetricAlgebra.cokernelPointsEquiv_symm_ι`: the point of a covector evaluates it on classes.
-/

open scoped TensorProduct

namespace SymmetricAlgebra

variable {R K N N' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N'] (u : N' →ₗ[R] N)

/-- A covector on `K ⊗ N` is killed by the transpose of `u` exactly when its restriction to `N`
vanishes on the image of `u`. -/
theorem mem_ker_dualMap_baseChange_iff (ψ : Module.Dual K (K ⊗[R] N)) :
    ψ ∈ LinearMap.ker (u.baseChange K).dualMap ↔
      LinearMap.range u ≤ LinearMap.ker ((LinearMap.liftBaseChangeEquiv K).symm ψ) := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    simpa using LinearMap.congr_fun (LinearMap.mem_ker.1 h) (1 ⊗ₜ x)
  · intro h
    refine LinearMap.mem_ker.2 ?_
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    have hx : ψ (1 ⊗ₜ u x) = 0 := h ⟨x, rfl⟩
    simpa [TensorProduct.smul_tmul', hx] using (ψ.map_smul a (1 ⊗ₜ u x))

/-- The points of the cone of `coker u` over `R → K` are the covectors killed by the transpose. -/
noncomputable def cokernelPointsEquiv :
    (SymmetricAlgebra R (N ⧸ LinearMap.range u) →ₐ[R] K) ≃
      LinearMap.ker (u.baseChange K).dualMap where
  toFun F := ⟨LinearMap.liftBaseChangeEquiv K ((lift.symm F).comp (LinearMap.range u).mkQ), by
    rw [mem_ker_dualMap_baseChange_iff, LinearEquiv.symm_apply_apply]
    intro x hx
    simp [(Submodule.Quotient.mk_eq_zero _).2 hx]⟩
  invFun ψ := lift ((LinearMap.range u).liftQ ((LinearMap.liftBaseChangeEquiv K).symm ψ.1)
    ((mem_ker_dualMap_baseChange_iff u _).1 ψ.2))
  left_inv F := by
    apply lift.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Submodule.linearMap_qext _ ?_
    ext x
    simp
  right_inv ψ := by
    refine Subtype.ext ?_
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    simp

/-- The point attached to a covector evaluates it on the class of an element. -/
theorem cokernelPointsEquiv_symm_ι (ψ : LinearMap.ker (u.baseChange K).dualMap) (x : N) :
    (cokernelPointsEquiv u).symm ψ (ι R _ (Submodule.Quotient.mk x)) = ψ.1 (1 ⊗ₜ x) := by
  simp [cokernelPointsEquiv]

end SymmetricAlgebra
