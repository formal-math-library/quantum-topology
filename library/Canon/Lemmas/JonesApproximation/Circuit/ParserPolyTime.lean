import Canon.Lemmas.JonesApproximation.Circuit.Parser
import Canon.Lemmas.JonesApproximation.Circuit.FlagsPolyTime

/-!
# The parser is computable in polynomial time

The programs `JonesApproximation.tokOps L base` (the tokenizer) and
`JonesApproximation.parseOps L base` (the parser: the tokenizer followed by the flags) are
polynomial-time functions of the length `L` of the code, given in unary, and of the first wire
`base` of their region. The number of wires of the parser is a polynomial in `L`
(`JonesApproximation.parseSize_eq`).
-/

namespace JonesApproximation

open Complexity Quantum.Wire

/-- The tokenizer is a polynomial-time function of its parameters: if the unary numeral of the
length `L c` of the code and the base wire `base c` are computable in polynomial time, then so
is the list of operations `tokOps (L c) (base c)`. -/
theorem polyTime_tokOps {γ : Type} [PCode γ] {L base : γ → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ()) (hbase : PolyTime base) :
    PolyTime fun c => tokOps (L c) (base c) := by
  have hLn : PolyTime L := PolyTime.of_unary hL
  obtain ⟨B, hB, hBe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ c, L c = (B c).length :=
    ⟨fun c => List.replicate (L c) (), hL, fun c => by simp⟩
  obtain ⟨B1, hB1, hB1e⟩ : ∃ B1 : γ → List Unit, PolyTime B1 ∧ ∀ c, L c + 1 = (B1 c).length :=
    ⟨fun c => () :: List.replicate (L c) (), PolyTime.cons (polyTime_const ()) hL,
      fun c => by simp⟩
  have hR0 : ∀ c, List.range (L c) = List.range (B c).length := fun c => by rw [← hBe]
  have hR1 : ∀ c, List.range (L c + 1) = List.range (B1 c).length := fun c => by rw [← hB1e]
  simp only [tokOps, tokAssign]
  delta tokStep
  simp only [gridAssign, stateWire, negWire, tokWire, tokStride,
    show assignOps = fun a => a.2.map fun ctl => ctl ++ [a.1] from rfl, hR0, hR1]
  fun_prop

/-- The parser is a polynomial-time function of its parameters: if the unary numeral of the
length `L c` of the code and the base wire `base c` are computable in polynomial time, then so
is the list of operations `parseOps (L c) (base c)`. -/
theorem polyTime_parseOps {γ : Type} [PCode γ] {L base : γ → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ()) (hbase : PolyTime base) :
    PolyTime fun c => parseOps (L c) (base c) := by
  have hLn : PolyTime L := PolyTime.of_unary hL
  refine (polyTime_tokOps hL hbase).append (polyTime_flagOps hL ?_ ?_)
  · simp only [tokSize, tokStride]
    fun_prop
  · simp only [tokWire, tokStride]
    fun_prop

/-- The number of wires of the tokenizer for codes of length `L` is `(L + 1) * (L + 2) ^ 2`. -/
theorem tokSize_eq (L : ℕ) : tokSize L = (L + 1) * (L + 2) ^ 2 := by
  simp only [tokSize, tokStride]
  ring

/-- The number of wires of the parser for codes of length `L` is the value at `L` of the
polynomial `L ^ 3 + 9 * L ^ 2 + 19 * L + 5`. -/
theorem parseSize_eq (L : ℕ) : parseSize L = L ^ 3 + 9 * L ^ 2 + 19 * L + 5 := by
  simp only [parseSize, tokSize_eq, flagSize]
  ring

end JonesApproximation
