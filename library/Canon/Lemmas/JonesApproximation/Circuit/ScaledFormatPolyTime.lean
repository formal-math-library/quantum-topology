import Canon.Lemmas.JonesApproximation.Circuit.ScaledFormat
import Canon.Lemmas.Quantum.Wire.LookupUniform

/-!
# The program that writes a scaled answer is computed in polynomial time

The list of controlled negations `JonesApproximation.scaledOps E W T A tab sa hbase stride base`
of `Canon.Lemmas.JonesApproximation.Circuit.ScaledFormat` is a polynomial-time function of its
parameters, when the numbers `E`, `W`, `T`, `A` are given in unary and the entry of the table is
computed in polynomial time from its row and column in unary.
-/

namespace JonesApproximation

open Complexity Quantum.Wire

variable {γ : Type} [PCode γ]

/-- The program that exchanges two rows of wires is computed in polynomial time from the number
of wires of a row in unary and the first wire of the second row. -/
theorem polyTime_swapOps {m stag : γ → ℕ} (hm : PolyTime fun c => List.replicate (m c) ())
    (hstag : PolyTime stag) : PolyTime fun c => swapOps (m c) (stag c) := by
  obtain ⟨B, hB, hBe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ c, m c = (B c).length :=
    ⟨fun c => List.replicate (m c) (), hm, fun c => by simp⟩
  have hR0 : ∀ c, List.range (m c) = List.range (B c).length := fun c => by rw [← hBe]
  simp only [swapOps, hR0]
  fun_prop

/-- **The program that writes a scaled answer is computed in polynomial time** from the numbers
`E`, `W`, `T`, `A` in unary and the wires, when the entry of the table is computed in polynomial
time from its row and column in unary. -/
theorem polyTime_scaledOps {E W T A sa h₀ stride base : γ → ℕ} {tab : γ → ℕ → ℕ → List Bool}
    (hE : PolyTime fun c => List.replicate (E c) ())
    (hW : PolyTime fun c => List.replicate (W c) ())
    (hT : PolyTime fun c => List.replicate (T c) ())
    (hA : PolyTime fun c => List.replicate (A c) ())
    (htab : PolyTime fun p : γ × List Unit × List Unit => tab p.1 p.2.1.length p.2.2.length)
    (hsa : PolyTime sa) (hh₀ : PolyTime h₀) (hstride : PolyTime stride) (hbase : PolyTime base) :
    PolyTime fun c =>
      scaledOps (E c) (W c) (T c) (A c) (tab c) (sa c) (h₀ c) (stride c) (base c) := by
  have hEn : PolyTime E := PolyTime.of_unary hE
  have hWn : PolyTime W := PolyTime.of_unary hW
  have hTn : PolyTime T := PolyTime.of_unary hT
  have hcs : PolyTime fun c => countSize (T c) := by
    simp only [countSize]
    fun_prop
  have hT1 : PolyTime fun c => List.replicate (T c + 1) () :=
    (PolyTime.cons (polyTime_const ()) hT).congr fun c => by simp [List.replicate_succ]
  have hm : PolyTime fun c => List.replicate (E c + 1 + 2 * W c) () :=
    (((hE.append (polyTime_const [()])).append hW).append hW).congr fun c => by
      rw [two_mul, ← Nat.add_assoc, List.replicate_add, List.replicate_add, List.replicate_add]
      rfl
  have hpre : PolyTime fun c => (List.range (E c)).map fun i =>
      (base c + 2 * countSize (T c) + i, ([[]] : List (List ℕ))) := by
    obtain ⟨B, hB, hBe⟩ : ∃ B : γ → List Unit, PolyTime B ∧ ∀ c, E c = (B c).length :=
      ⟨fun c => List.replicate (E c) (), hE, fun c => by simp⟩
    have hR0 : ∀ c, List.range (E c) = List.range (B c).length := fun c => by rw [← hBe]
    simp only [hR0, countSize]
    fun_prop
  have hassign : PolyTime fun c =>
      scaledAssign (E c) (W c) (T c) (A c) (tab c) (sa c) (h₀ c) (stride c) (base c) := by
    unfold scaledAssign
    refine (polyTime_countAssign hT hh₀ hstride hbase).append
      ((polyTime_countAssign hT (by fun_prop) hstride (by fun_prop)).append (hpre.append
        ((polyTime_lookupAssign hW hA hT1 hsa ?_ (by fun_prop) htab).append
          (polyTime_lookupAssign hW hA hT1 hsa ?_ (by fun_prop) htab))))
    · simp only [countWire]
      fun_prop
    · simp only [countWire]
      fun_prop
  have hops : PolyTime fun c => (scaledAssign (E c) (W c) (T c) (A c) (tab c) (sa c) (h₀ c)
      (stride c) (base c)).flatMap assignOps :=
    PolyTime.flatMap (g := fun _ a => assignOps a) (by unfold assignOps; fun_prop) hassign
  unfold scaledOps
  exact hops.append (polyTime_swapOps hm (by fun_prop))

end JonesApproximation
