/-
The rank of a Lie algebra after an extension of the field.
-/
import Mathlib.Algebra.Lie.Rank
import Mathlib.RingTheory.Flat.Basic

/-!
# The rank after an extension of scalars

The rank of a Lie algebra and the dimensions of the centralisers of its elements do not change if
the field is extended, nor under isomorphisms.

## Main results

* `CurveTorsor.rank_tensorProduct`, `CurveTorsor.finrank_ker_ad_tmul`: extensions of the field.
* `CurveTorsor.rank_eq_of_equiv`, `CurveTorsor.finrank_ker_ad_apply`: isomorphisms.
-/

open TensorProduct Module

namespace CurveTorsor

attribute [local instance 100] LieRing.ofAssociativeRing

section Extension

variable {k : Type*} [Field k] (Ω : Type*) [Field Ω] [Algebra k Ω] {L : Type*} [LieRing L]
  [LieAlgebra k L]

/-- The adjoint action of an element of the Lie algebra after an extension of scalars. -/
theorem ad_tmul (x : L) :
    LieAlgebra.ad Ω (Ω ⊗[k] L) (1 ⊗ₜ x) = (LieAlgebra.ad k L x).baseChange Ω :=
  AlgebraTensorModule.curry_injective (LinearMap.ext fun c => LinearMap.ext fun y => by simp)

/-- The dimension of a centraliser does not change under an extension of scalars. -/
theorem finrank_ker_ad_tmul (x : L) :
    finrank Ω (LinearMap.ker (LieAlgebra.ad Ω (Ω ⊗[k] L) (1 ⊗ₜ x))) =
      finrank k (LinearMap.ker (LieAlgebra.ad k L x)) := by
  have h : Function.Exact ((LinearMap.ker (LieAlgebra.ad k L x)).subtype.baseChange Ω)
    ((LieAlgebra.ad k L x).baseChange Ω) :=
    Module.Flat.lTensor_exact Ω (LinearMap.exact_subtype_ker_map _)
  rw [ad_tmul, h.linearMap_ker_eq, LinearMap.finrank_range_of_inj, finrank_baseChange]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)

variable (L) in
/-- **The rank does not change under an extension of scalars.** -/
theorem rank_tensorProduct [FiniteDimensional k L] :
    LieAlgebra.rank Ω (Ω ⊗[k] L) = LieAlgebra.rank k L := by
  classical
  let b := finBasis k L
  have h : (LieAlgebra.ad Ω (Ω ⊗[k] L)).toLinearMap =
      LinearMap.tensorProduct k Ω L L ∘ₗ (LieAlgebra.ad k L).toLinearMap.baseChange Ω :=
    AlgebraTensorModule.ext fun c x => AlgebraTensorModule.ext fun d y =>
      (LieAlgebra.ExtendScalars.bracket_tmul k Ω L L c d x y).trans (by
        rw [← smul_eq_mul, ← smul_tmul']
        rfl)
  rw [LieAlgebra.rank_eq_natTrailingDegree Ω _ (Algebra.TensorProduct.basis Ω b),
    LieAlgebra.rank_eq_natTrailingDegree k L b, h, LinearMap.polyCharpoly_baseChange,
    Polynomial.natTrailingDegree, Polynomial.natTrailingDegree, Polynomial.trailingDegree,
    Polynomial.trailingDegree, Polynomial.support_map_of_injective]
  exact MvPolynomial.map_injective _ (algebraMap k Ω).injective

end Extension

section Equiv

variable {k L L' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
  (e : L ≃ₗ⁅k⁆ L')

/-- An isomorphism preserves the dimensions of centralisers. -/
theorem finrank_ker_ad_apply (x : L) : finrank k (LinearMap.ker (LieAlgebra.ad k L' (e x))) =
    finrank k (LinearMap.ker (LieAlgebra.ad k L x)) := by
  have h : LinearMap.ker (LieAlgebra.ad k L' (e x)) =
      (LinearMap.ker (LieAlgebra.ad k L x)).map (e.toLinearEquiv : L →ₗ[k] L') := by
    ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    have h1 : ⁅e x, e y⁆ = 0 ↔ ⁅x, y⁆ = 0 := by
      rw [← LieEquiv.coe_toLieHom, ← LieHom.map_lie]
      exact e.toLinearEquiv.map_eq_zero_iff
    refine h1.trans ⟨fun h => ⟨y, h, rfl⟩, ?_⟩
    rintro ⟨z, hz, h⟩
    exact e.injective h ▸ hz
  rw [h, LinearEquiv.finrank_map_eq]

variable [Infinite k] [FiniteDimensional k L] [FiniteDimensional k L']

include e in
/-- An isomorphism does not raise the rank. -/
theorem rank_le_of_equiv : LieAlgebra.rank k L' ≤ LieAlgebra.rank k L := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular k L
  rw [← (LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank k x).1 hx,
    ← LinearEquiv.charpoly_conj e.toLinearEquiv, LieAlgebra.conj_ad_apply]
  exact LieAlgebra.rank_le_natTrailingDegree_charpoly_ad k _

include e in
/-- An isomorphism preserves the rank. -/
theorem rank_eq_of_equiv : LieAlgebra.rank k L = LieAlgebra.rank k L' :=
  (rank_le_of_equiv e.symm).antisymm (rank_le_of_equiv e)

end Equiv

end CurveTorsor
