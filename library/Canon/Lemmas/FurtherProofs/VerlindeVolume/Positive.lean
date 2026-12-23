/-
The Verlinde numbers of a simple group are not zero.
-/
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.Verlinde.Numbers

/-!
# The Verlinde numbers are not zero

The vacuum is a weight of every level, and every weight has a positive part in the number of a
genus.

## Main results

* `Verlinde.number_ne_zero`
-/

open QuantumGroup

namespace Verlinde

/-- **The Verlinde numbers** of a simple group are not zero. -/
theorem number_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (k g : ℕ) : number C k g ≠ 0 := by
  have h0 : (0 : I → ℤ) ∈ levelWeights C k := by
    rw [← Finset.mem_coe, LevelWeights.coe_eq, CartanDatum.mem_levelWeights_iff,
      C.corootPairing_highestRoot_eq_sum_comark]
    exact ⟨hC, hI, fun _ => le_rfl, by simp⟩
  have hpos (σ : {σ // σ ∈ levelWeights C k}) :
      0 < projectorTrace C k σ * (projectorTrace C k σ)⁻¹ ^ g := by
    have := LevelWeights.projectorTrace_pos C k σ.2
    positivity
  rw [LevelWeights.number_eq_sum]
  exact_mod_cast (Finset.sum_pos (fun σ _ => hpos σ) ⟨⟨0, h0⟩, Finset.mem_univ _⟩).ne'

end Verlinde
