import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The trivial group is reductive

Its coordinate ring is the field, so its base change has injective counit.

## Main results

* `LanglandsSatake.isReductive_field`.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra WithConv

namespace LanglandsSatake

/-- The trivial group over a field is reductive. -/
theorem isReductive_field (k : Type*) [Field k] : IsReductive k k := by
  let K := AlgebraicClosure k
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨⟨?_, fun h hh b => ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit _ _
        smooth := HopfPoint.smooth_quotient_ker_counit _ _
        connected := HopfPoint.connectedSpace_quotient_ker_counit _ _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J - c hc
  suffices c = 0 from this ▸ J.zero_mem
  have key : ∀ x : K ⊗[k] k, x = (Coalgebra.counit (R := K) x) ⊗ₜ[k] (1 : k) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, CommSemiring.counit_apply,
        TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add p q hp hq => rw [map_add, TensorProduct.add_tmul, ← hp, ← hq]
  rw [key c, show Coalgebra.counit (R := K) c = 0 from hc, TensorProduct.zero_tmul]

end LanglandsSatake

end
