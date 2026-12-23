/-
The quotient of a free abelian group by the rows of a square integer matrix.
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The quotient by the rows of a square integer matrix

The quotient of `ι → ℤ` by the span of the rows of a square matrix `A` has `|det A|` elements,
read as `0` when it is infinite.

## Main results

* `Matrix.natCard_quotient_span_range`: the count.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square integer matrix with determinant `0` has rows whose span has infinite index. -/
theorem infinite_quotient_span_range (A : Matrix ι ι ℤ) (h : A.det = 0) :
    Infinite ((ι → ℤ) ⧸ Submodule.span ℤ (Set.range A)) := by
  obtain ⟨β, hβ0, hβ⟩ := exists_mulVec_eq_zero_iff.2 h
  let f : (ι → ℤ) →ₗ[ℤ] ℤ := ∑ i, β i • LinearMap.proj i
  have hf : ∀ x, f x = ∑ i, β i * x i := fun x => by simp [f]
  let g : ((ι → ℤ) ⧸ Submodule.span ℤ (Set.range A)) →ₗ[ℤ] ℤ :=
    (Submodule.span ℤ (Set.range A)).liftQ f (Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hf]
      simpa [mulVec, dotProduct, mul_comm] using congrFun hβ j))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ0
  refine Infinite.of_injective
    (fun k : ℤ => Submodule.Quotient.mk (Pi.single i k : ι → ℤ)) fun a b hab => ?_
  have := congrArg g hab
  exact (by simpa [g, hf, Pi.single_apply] using this : a = b ∨ β i = 0).resolve_right hi

/-- The quotient of `ι → ℤ` by the rows of a square integer matrix has `|det A|` elements, and
is infinite exactly when this number is `0`. -/
theorem natCard_quotient_span_range (A : Matrix ι ι ℤ) :
    Nat.card ((ι → ℤ) ⧸ Submodule.span ℤ (Set.range A)) = A.det.natAbs := by
  by_cases h : A.det = 0
  · have := infinite_quotient_span_range A h
    rw [Nat.card_eq_zero_of_infinite, h, Int.natAbs_zero]
  · have hli : LinearIndependent ℤ A := linearIndependent_rows_of_det_ne_zero h
    rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ ι) _ (Module.Basis.span hli)]
    congr 1
    rw [Pi.basisFun_det_apply]
    refine congrArg det (Matrix.ext fun i j => ?_)
    exact congrFun (congrArg Subtype.val (Module.Basis.span_apply hli i)) j

end Matrix
