import Canon.Lemmas.Quantum.OperatorSpreading
import Canon.Published.Quantum.LocalityPreserving

/-!
# Locality-preserving unitary operators on qubits

The property `Quantum.Spreads` of an operator `U` on a register of qubits bounds how far conjugation
by `U` and by its adjoint enlarge the sets of qubits that support an operator. For unitary operators
it says that they are locality-preserving, `Published.Quantum.IsLocalityPreserving`.

## Main results

* `Published.Links.LocalityPreserving.spreads_iff`: the two properties agree.
-/

namespace Published.Links.LocalityPreserving

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Locality-preserving unitary operators.** A unitary operator on a register of qubits has the
property `Quantum.Spreads` for a distance and a bound `ρ` exactly when it is locality-preserving with
spread at most `ρ`, `Published.Quantum.IsLocalityPreserving`. -/
theorem spreads_iff (dist : ι → ι → ℕ) (ρ : ℕ)
    (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    Spreads dist ρ (U : QubitSpace ι →L[ℂ] QubitSpace ι) ↔
      Published.Quantum.IsLocalityPreserving dist ρ U := by
  classical
  refine ⟨fun h O => ?_, fun h A O hO => ?_⟩
  · have hO := h (support O).toFinset O ((supportedOn_iff_support_subset _ _).2 (by simp))
    simp only [supportedOn_iff_support_subset] at hO
    exact ⟨fun b hb => by simpa [ballOf] using hO.1 hb, fun b hb => by simpa [ballOf] using hO.2 hb⟩
  · rw [supportedOn_iff_support_subset] at hO
    simp only [supportedOn_iff_support_subset]
    exact ⟨fun b hb => mem_ballOf.2 (((h O).1 b hb).imp fun _ => .imp_left (hO ·)),
      fun b hb => mem_ballOf.2 (((h O).2 b hb).imp fun _ => .imp_left (hO ·))⟩

end Published.Links.LocalityPreserving
