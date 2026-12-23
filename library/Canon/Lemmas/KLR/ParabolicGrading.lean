import Canon.KLR.Juxtaposition
import Canon.Lemmas.GradedModule.TensorGrading
import Canon.Lemmas.KLR.Juxtaposition

/-!
# The parabolic inclusion is a homomorphism of graded rings

The tensor product `R(ν) ⊗ R(ν')` is graded by the total degree, and the parabolic inclusion
`ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` sends an element of total degree `n` to an element of
degree `n`, and the unit to the idempotent `1_{ν,ν'}`. The same holds for the parabolic
inclusion of `R(ν') ⊗ R(ν)` after the exchange of the two factors.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (ν ν' : Multiset I)

/-- The parabolic inclusion `ι_{ν,ν'}` preserves degrees: an element of total degree `n` of
`R(ν) ⊗ R(ν')` goes to an element of degree `n` of `R(ν + ν')`. -/
theorem juxt_mem_tensorGrading {n : ℤ} {t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (ht : t ∈ Submodule.tensorGrading (grading c Q ν) (grading c Q ν') n) :
    juxt Q ν ν' t ∈ grading c Q (ν + ν') n := by
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨a, b, rfl, v, hv, w, hw, rfl⟩ := h
    exact juxt_mem_grading Q c hv hw
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The parabolic inclusion, as a homomorphism of rings, sends the unit to the idempotent
`1_{ν,ν'}`. -/
theorem juxt_coe_one :
    (juxt Q ν ν' :
      KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙ+* KLRAlgebra Q (ν + ν')) 1 = splitIdem Q ν ν' :=
  juxt_one Q ν ν'

/-- The parabolic inclusion of `R(ν') ⊗ R(ν)` after the exchange of the two factors, read in
`R(ν + ν')`, preserves degrees. -/
theorem congr_juxt_comm_mem_grading {n : ℤ}
    {t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (ht : t ∈ Submodule.tensorGrading (grading c Q ν) (grading c Q ν') n) :
    congr Q (add_comm ν' ν) (juxt Q ν' ν
      (Algebra.TensorProduct.comm k (KLRAlgebra Q ν) (KLRAlgebra Q ν') t)) ∈
        grading c Q (ν + ν') n :=
  congr_mem_grading Q c (add_comm ν' ν)
    (juxt_mem_tensorGrading c Q ν' ν (Submodule.comm_mem_tensorGrading ht))

/-- The parabolic inclusion of `R(ν') ⊗ R(ν)` after the exchange of the two factors, read in
`R(ν + ν')`, sends the unit to the idempotent `1_{ν',ν}`. -/
theorem congr_juxt_comm_one :
    congr Q (add_comm ν' ν) (juxt Q ν' ν
      (Algebra.TensorProduct.comm k (KLRAlgebra Q ν) (KLRAlgebra Q ν') 1)) =
        congr Q (add_comm ν' ν) (splitIdem Q ν' ν) := by
  rw [map_one]
  exact congrArg _ (juxt_one Q ν' ν)

end KLRAlgebra
