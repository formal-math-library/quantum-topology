/-
Averages of operators over the right multiplications by unitaries.
-/
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Published2.UnitaryAverages

/-!
# Averages over right multiplications

For a finite von Neumann algebra `M` the proofs average an operator on `L²(M)` over its conjugates
by the right multiplications by the unitaries of `M`. These are the official averages over the
unitaries of the star algebra of right multiplications.

## Main results

* `Published2.Links.Averages.rightAlgebra`: the star algebra of the right multiplications.
* `Published2.Links.Averages.averages_eq`: the averages.
-/

open Canon.FiniteVonNeumannAlgebra ContinuousLinearMap

namespace Published2.Links.Averages

universe u

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M]

/-- Two operators that agree on the vectors of the elements of `M` are equal. -/
theorem ext_toL2 {S T : L2 M →L[ℂ] L2 M} (h : ∀ a, S (toL2 a) = T (toL2 a)) : S = T :=
  ContinuousLinearMap.ext fun ξ ↦
    denseRange_toL2.induction_on ξ (isClosed_eq S.continuous T.continuous) h

variable (M) in
/-- The star algebra of the right multiplications on `L²(M)`. -/
noncomputable def rightAlgebra : StarSubalgebra ℂ (L2 M →L[ℂ] L2 M) where
  carrier := Set.range rightMul
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b * a, rightMul_mul b a⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, ext_toL2 fun c ↦ by simp [mul_add]⟩
  algebraMap_mem' c := ⟨c • 1, ext_toL2 fun a ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨star a, (adjoint_rightMul a).symm⟩

/-- **The averages** of an operator are the official averages over the right multiplications. -/
theorem averages_eq (Q : L2 M →L[ℂ] L2 M) : averages Q = unitaryAverages (rightAlgebra M) Q := by
  refine congrArg _ (Set.ext fun T ↦ ⟨?_, ?_⟩)
  · rintro ⟨u, hu, rfl⟩
    refine ⟨rightMul (star u), ?_, ⟨star u, rfl⟩, ?_⟩
    · rw [Unitary.mem_iff, star_eq_adjoint, adjoint_rightMul, star_star, ← rightMul_mul,
        ← rightMul_mul, Unitary.star_mul_self_of_mem hu, Unitary.mul_star_self_of_mem hu]
      exact ⟨rightMul_one, rightMul_one⟩
    · rw [star_eq_adjoint, adjoint_rightMul, star_star]
      rfl
  · rintro ⟨_, hv, ⟨v, rfl⟩, rfl⟩
    rw [Unitary.mem_iff, star_eq_adjoint, adjoint_rightMul, ← rightMul_mul, ← rightMul_mul,
      ← rightMul_one, rightMul_injective.eq_iff, rightMul_injective.eq_iff] at hv
    refine ⟨star v, Unitary.star_mem (Unitary.mem_iff.2 hv.symm), ?_⟩
    change rightMul (star (star v)) * Q * rightMul (star v) = _
    rw [star_star, star_eq_adjoint, adjoint_rightMul]

end Published2.Links.Averages
