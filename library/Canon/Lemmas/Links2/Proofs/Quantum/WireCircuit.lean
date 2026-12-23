import Canon.Lemmas.Quantum.Wire.Route
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Circuits with gates on arbitrary wires and the official circuits

In an official quantum circuit (`Quantum.circuitMatrix`) each gate is placed on consecutive qubits.
In a circuit of the proofs (`Quantum.wireCircuitMatrix`) each step names the wires of its gate, in
any order. The official circuits are those circuits of the proofs whose steps name consecutive
wires in their order (`circuitMatrix_eq`). Over every gate set that contains the exchange of two
qubits, the two kinds of circuits have the same matrices (`range_wireCircuitMatrix`).

## Main results

* `Published2.Links.WireCircuit.circuitMatrix_eq`
* `Published2.Links.WireCircuit.range_wireCircuitMatrix`
-/

open Quantum Quantum.Wire Complexity.CircuitAcceptance

namespace Published2.Links.WireCircuit

/-- A step of an official circuit, with the wires of its gate named one by one: they are the
consecutive qubits on which the gate is placed. -/
def wireStep {ι : Type*} (G : ι → Gate) (s : ι × ℕ) : ι × List ℕ :=
  (s.1, List.range' s.2 (G s.1).1)

/-- The wires of a step of an official circuit are valid when the gate fits into the register. -/
theorem isValid_range' {k n p : ℕ} (h : p + k ≤ n) : IsValid k n (List.range' p k) :=
  ⟨List.length_range', List.nodup_range', fun a ha => by
    rw [List.mem_range'_1] at ha
    omega⟩

/-- A step of an official circuit is the step of the proofs on the same wires. Only a gate on no
qubits, placed outside the register, is excluded: the official circuit skips it. -/
theorem stepMatrix_eq {ι : Type*} (G : ι → Gate) (n : ℕ) {s : ι × ℕ}
    (h : 0 < (G s.1).1 ∨ s.2 ≤ n) : stepMatrix G n s = wireStepMatrix G n (wireStep G s) := by
  unfold stepMatrix
  split_ifs with hs
  · rw [wireStepMatrix_of_isValid G n (isValid_range' hs : IsValid _ n (wireStep G s).2),
      ← opAt_eq_placeGate]
    congr 1
    funext m
    exact Fin.ext (by simp [toFun_val, wireStep])
  · rw [wireStepMatrix, dif_neg]
    intro hv
    have := hv.2.2 (s.2 + ((G s.1).1 - 1)) (by
      simp only [wireStep, List.mem_range'_1]
      omega)
    omega

/-- **The official circuits are circuits of the proofs**: those whose steps name consecutive wires,
for all gate sets and all circuits (without gates on no qubits outside the register). -/
theorem circuitMatrix_eq {ι : Type*} (G : ι → Gate) (n : ℕ) (c : List (ι × ℕ))
    (h : ∀ s ∈ c, 0 < (G s.1).1 ∨ s.2 ≤ n) :
    circuitMatrix G n c = wireCircuitMatrix G n (c.map (wireStep G)) := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    rw [circuitMatrix, List.map_cons, wireCircuitMatrix,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht), stepMatrix_eq G n (h s List.mem_cons_self)]

/-- Every permutation of the wires is made by exchanges of neighbours. -/
theorem exists_permOfSwaps {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ l, permOfSwaps n l = σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], rfl⟩
  | swap_mul f a b hab ih =>
    obtain ⟨l, rfl⟩ := ih
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨l ++ swapPath a b, by rw [permOfSwaps_append, permOfSwaps_swapPath h b.2]⟩
    · exact ⟨l ++ swapPath b a, by
        rw [permOfSwaps_append, permOfSwaps_swapPath h a.2, Equiv.swap_comm]⟩

/-- A step on arbitrary wires is an official circuit, when the exchange of two qubits is a gate:
the wires are brought to the first qubits, the gate is applied, and the wires are brought back. -/
theorem exists_circuitMatrix_eq_wireStepMatrix {ι : Type} (G : ι → Gate) {iS : ι}
    (hS : G iS = swapGate) (n : ℕ) (s : ι × List ℕ) :
    ∃ c, circuitMatrix G n c = wireStepMatrix G n s := by
  by_cases h : IsValid (G s.1).1 n s.2
  · have hk : 0 + (G s.1).1 ≤ n := by
      simpa using Fintype.card_le_of_injective _ (toFun_injective h)
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.isMultiplyPretransitive (Fin n) (G s.1).1).exists_smul_eq
      ⟨fun m => ⟨0 + m, by omega⟩, fun a b hab => Fin.ext (by simpa using hab)⟩
      ⟨toFun h, toFun_injective h⟩
    obtain ⟨l, rfl⟩ := exists_permOfSwaps σ
    refine ⟨(l.reverse.map fun p => (iS, p)) ++ ((s.1, 0) :: l.map fun p => (iS, p)), ?_⟩
    rw [circuitMatrix_append_mul, circuitMatrix, circuitMatrix_map_swap G hS,
      circuitMatrix_map_swap G hS, permOfSwaps_reverse, wireStepMatrix_of_isValid G n h,
      stepMatrix, dif_pos hk, ← opAt_eq_placeGate, moveMatrix_mul_opAt_mul]
    congr 1
    funext m
    exact DFunLike.congr_fun hσ m
  · exact ⟨[], by rw [wireStepMatrix, dif_neg h, circuitMatrix]⟩

/-- **The two kinds of circuits have the same matrices**, for every number of qubits and every gate
set that contains the exchange of two qubits. -/
theorem range_wireCircuitMatrix {ι : Type} (G : ι → Gate) {iS : ι} (hS : G iS = swapGate) (n : ℕ) :
    Set.range (wireCircuitMatrix G n) = Set.range (circuitMatrix G n) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    induction c with
    | nil => exact ⟨[], rfl⟩
    | cons s c ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he⟩ := exists_circuitMatrix_eq_wireStepMatrix G hS n s
      exact ⟨e ++ d, by rw [circuitMatrix_append_mul, hd, he, wireCircuitMatrix]⟩
  · rintro _ ⟨c, rfl⟩
    induction c with
    | nil => exact ⟨[], rfl⟩
    | cons s c ih =>
      obtain ⟨d, hd⟩ := ih
      by_cases hs : s.2 + (G s.1).1 ≤ n
      · exact ⟨wireStep G s :: d, by
          rw [wireCircuitMatrix, hd, circuitMatrix, stepMatrix_eq G n (by omega)]⟩
      · exact ⟨d, by rw [hd, circuitMatrix, stepMatrix, dif_neg hs, mul_one]⟩

end Published2.Links.WireCircuit
