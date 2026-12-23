/-
The formal character as a sum over the weights of a module of the Lie algebra.
-/
import Canon.Lie.FormalCharacter

/-!
# The formal character by the weights of the Lie module

A finite-dimensional module `M` of a semisimple Lie algebra `g` is also a module of the enveloping
algebra. Its formal character is the sum of the dimensions of its weight spaces over its weights,
both taken for the Cartan subalgebra as a nilpotent Lie algebra that acts on `M`.

## Main results

* `LieAlgebra.IsKilling.formalCharacter_eq_sum_weight`: `ch M = ∑ χ, dim M[χ] e^χ`, over the weights
  `χ` of `M`.
-/

noncomputable section

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] {M : Type*} [AddCommGroup M] [Module K M]
  [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M]

/-- The formal character of a finite-dimensional module is `∑ χ, dim M[χ] e^χ`, over the weights
`χ` of the Lie module `M`. -/
theorem formalCharacter_eq_sum_weight (hM : ∀ (x : L) (v : M), ι K x • v = ⁅x, v⁆) :
    formalCharacter H M =
      ∑ χ : Weight K H M, AddMonoidAlgebra.single (Weight.toLinear K H M χ)
        (finrank K (LieModule.weightSpace M χ) : ℤ) := by
  have h (ν : Dual K H) : formalCharacter.weightSpace H M ν =
      (LieModule.weightSpace M (ν : H → K)).toSubmodule := by
    ext v
    rw [formalCharacter.weightSpace, Submodule.mem_iInf, LieSubmodule.mem_toSubmodule,
      LieModule.mem_weightSpace]
    exact forall_congr' fun x => by
      rw [Module.End.mem_eigenspace_iff, LieSubalgebra.coe_bracket_of_module, ← hM]
      rfl
  have hi : Function.Injective (Weight.toLinear K H M) := fun χ ψ h =>
    DFunLike.coe_injective (congrArg (fun l : Dual K H => (l : H → K)) h)
  rw [formalCharacter, finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨_, hi⟩),
    Finset.sum_map]
  · exact Finset.sum_congr rfl fun χ _ => by rw [h]; rfl
  · intro ν hν
    rw [Function.mem_support, h] at hν
    have h0 : genWeightSpace M (ν : H → K) ≠ ⊥ := fun h0 => hν <| by
      rw [eq_bot_mono (weightSpace_le_genWeightSpace M _) h0]
      simp
    exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨ν, h0⟩, Finset.mem_univ _, rfl⟩)

end LieAlgebra.IsKilling
