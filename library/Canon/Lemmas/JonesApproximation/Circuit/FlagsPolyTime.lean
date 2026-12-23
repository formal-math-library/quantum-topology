import Canon.Lemmas.JonesApproximation.Circuit.Flags
import Canon.Lemmas.Complexity.PolyTime.RawCircuit

/-!
# The flag program is computable in polynomial time

The list of operations `JonesApproximation.flagOps L tok base` of
`Canon.Lemmas.JonesApproximation.Circuit.Flags` is a polynomial-time function of its parameters:
the number of letters `L` (given in unary), the first wire `base` of the flag region, and the
table `tok` of token wires, all of them functions of an input `c`.

This is the uniformity half of the flag program; the semantic half is `runOps_flagOps_*`.
-/

namespace JonesApproximation

open Complexity Quantum.Wire

/-- The flag program is a polynomial-time function of its parameters: if the unary numeral of
the number of letters `L c`, the base wire `base c` and the table of token wires
`(c, τ, a) ↦ tok c τ a` are computable in polynomial time, then so is the list of operations
`flagOps (L c) (tok c) (base c)`. -/
theorem polyTime_flagOps {γ : Type} [PCode γ] {L base : γ → ℕ} {tok : γ → ℕ → ℕ → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ()) (hbase : PolyTime base)
    (htok : PolyTime fun p : γ × ℕ × ℕ => tok p.1 p.2.1 p.2.2) :
    PolyTime fun c => flagOps (L c) (tok c) (base c) := by
  have hLn : PolyTime L := PolyTime.of_unary hL
  obtain ⟨B, hB, hBe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ c, L c = (B c).length :=
    ⟨fun c => List.replicate (L c) (), hL, fun c => by simp⟩
  obtain ⟨B1, hB1, hB1e⟩ : ∃ B1 : γ → List Unit, PolyTime B1 ∧ ∀ c, L c + 1 = (B1 c).length :=
    ⟨fun c => () :: List.replicate (L c) (), PolyTime.cons (polyTime_const ()) hL,
      fun c => by simp⟩
  obtain ⟨B2, hB2, hB2e⟩ : ∃ B2 : γ → List Unit, PolyTime B2 ∧ ∀ c, 2 * L c = (B2 c).length :=
    ⟨fun c => List.replicate (L c) () ++ List.replicate (L c) (), hL.append hL,
      fun c => by simp [two_mul]⟩
  have hR0 : ∀ c, List.range (L c) = List.range (B c).length := fun c => by rw [← hBe]
  have hR1 : ∀ c, List.range (L c + 1) = List.range (B1 c).length := fun c => by rw [← hB1e]
  have hR2 : ∀ c, List.range (2 * L c) = List.range (B2 c).length := fun c => by rw [← hB2e]
  have hR : List.range 2 = [0, 1] := rfl
  simp only [flagOps, flagAssign, Flags.validAssign, Flags.signAssign, Flags.letterAssign,
    Flags.orientAssign, Flags.eqAssign, Flags.crossAssign, Flags.parityAssign, Flags.validWire,
    Flags.signWire, Flags.letterWire, Flags.orientWire, Flags.eqWire, Flags.crossWire,
    Flags.parityWire, show assignOps = fun a => a.2.map fun ctl => ctl ++ [a.1] from rfl,
    ite_and, hR0, hR1, hR2, hR]
  fun_prop

end JonesApproximation
