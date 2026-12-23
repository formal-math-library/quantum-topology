import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.WeightFiltration
import Canon.Published3.LinearAlgebra.MonodromyFiltration

/-!
# The monodromy filtration

The weight filtration of an endomorphism in the proofs of the Hodge–Riemann relations decreases,
and the official monodromy filtration increases; they have the same steps, with opposite indices.
-/

namespace Published3.Links.MonodromyFiltration

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The weight filtration** of an endomorphism is the monodromy filtration with the opposite
indices. -/
theorem weightFiltration_eq (c : Module.End K V) (y : ℤ) :
    HodgeRiemann.weightFiltration c y = monodromyFiltration c (-y) := by
  refine le_antisymm (HodgeRiemann.weightFiltration_le_iff.2 fun j x hx => ?_)
    (iSup_le fun a => iSup_le fun b => iSup_le fun h x hx => ?_)
  · obtain hj | hj := lt_or_ge (j : ℤ) y
    · rw [HodgeRiemann.pow_apply_eq_zero_of_le (by omega) hx]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem (j - y).toNat (Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (by omega) ⟨LinearMap.mem_ker.2 ?_, x, rfl⟩))
      rw [← Module.End.mul_apply, ← pow_add]
      exact HodgeRiemann.pow_apply_eq_zero_of_le (by omega) hx
  · obtain ⟨h0, z, rfl⟩ := hx
    have hz : (c ^ (a + 1 + b)) z = 0 := by
      rw [pow_add, Module.End.mul_apply]
      exact h0
    exact HodgeRiemann.pow_apply_mem_weightFiltration (by omega) hz

end Published3.Links.MonodromyFiltration
