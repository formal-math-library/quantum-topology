import Canon.Complexity.Counting
import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.JonesCounting.Verifier
import Canon.Lemmas.Quantum.Wire.Counting
import Canon.Lemmas.Quantum.Wire.Uniform

/-!
# The counting circuit of a verifier

Let a program of controlled negations leave on the wire `out` the value `R y` of a relation
when the wires `1, …, e` hold a word `y` of `e` bits and every other wire holds `false`. The
counting circuit applies the Hadamard gate to the wires `1, …, e`, runs the program and negates
the wire `0` when the wire `out` holds `true`. Started in the zero state, its first qubit shows
`1` with probability `N / 2 ^ e`, where `N` is the number of words `y` with `R y = true`.

* `JonesCounting.countGate`: the five gates of the circuits.
* `JonesCounting.countCircuit e out ops`: the circuit, on consecutive qubits.
* `JonesCounting.measureProb_countCircuit`: the probability.
* `JonesCounting.polyTime_countCircuit`, `JonesCounting.add_le_of_mem_countCircuit`: the
  circuit is written in polynomial time, and every gate has two idle qubits to its right in a
  register of `out + e + 7` qubits.
* `JonesCounting.exists_counting_circuit`: every function in #P is counted by such circuits,
  written in polynomial time.
-/

namespace JonesCounting

open Quantum Quantum.Wire Complexity Complexity.CircuitAcceptance

/-- The gates of the counting circuits: the negation, the controlled negation, the Toffoli gate,
the exchange of two qubits and the Hadamard gate. -/
noncomputable def countGate : Fin 5 → Quantum.Gate :=
  ![Wire.mcxGate 0, Wire.mcxGate 1, Wire.mcxGate 2, swapGate, Wire.hadamardGate]

/-- The index of the controlled negation on `k` qubits among the five gates. -/
def countIndex (k : ℕ) : Fin 5 :=
  if k ≤ 1 then 0 else if k ≤ 2 then 1 else 2

/-- The gate of index `countIndex (k + 1)` is the controlled negation with `k` controls. -/
theorem countGate_countIndex (k : ℕ) (hk : k < 3) :
    countGate (countIndex (k + 1)) = mcxGate k := by
  interval_cases k <;> rfl

/-- Every gate of the counting circuits acts on at most three qubits. -/
theorem countGate_fst_le (i : Fin 5) : (countGate i).1 ≤ 3 := by
  fin_cases i <;> simp [countGate, mcxGate, permGate, swapGate, hadamardGate]

/-- The index of the controlled negation on a number of qubits is computed in polynomial
time. -/
theorem polyTime_countIndex : PolyTime countIndex := by
  unfold countIndex
  exact PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 1)) (polyTime_const 0)
    (PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 2)) (polyTime_const 1)
      (polyTime_const 2))

/-- The counting circuit of a program `ops` with the certificate wires `1, …, e` and the answer
wire `out`: the Hadamard gate on each certificate wire, the controlled negations of the
program, and the negation of the wire `0` controlled by the wire `out`. Every step is carried
out on a bench that starts at the qubit `out + e + 1`, to which exchanges of neighbouring
qubits (the gate of index `3`) bring its wires. -/
def countCircuit (e out : ℕ) (ops : List (List ℕ)) : List (Fin 5 × ℕ) :=
  route 3 (out + e + 1) (countingSteps countIndex 4 1 e (ops ++ [[out, 0]]))

/-- Every gate of the counting circuit has two idle qubits to its right in a register of
`out + e + 7` qubits, when the controlled negations of the program have at most three wires. -/
theorem add_le_of_mem_countCircuit {e out : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op.length ≤ 3) {s : Fin 5 × ℕ} (hs : s ∈ countCircuit e out ops) :
    s.2 + ((countGate s.1).1 + 2) ≤ out + e + 7 := by
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
  have hlen : t.2.length ≤ 3 := by
    refine forall_mem_countingSteps countIndex 4 1 e _ (fun t => t.2.length ≤ 3)
      (fun _ _ => by simp) (fun op hop => ?_) t ht
    rcases List.mem_append.1 hop with hop | hop
    · exact hops op hop
    · rw [List.mem_singleton] at hop
      rw [hop]
      simp
  have hgate := countGate_fst_le s.1
  simp only [routeStep, List.mem_append, List.mem_map, List.mem_cons, List.mem_reverse] at hs
  rcases hs with ⟨p, hp, rfl⟩ | rfl | ⟨p, hp, rfl⟩
  · have := lt_add_length_of_mem_benchSwaps hp
    change p + ((countGate 3).1 + 2) ≤ out + e + 7
    have h3 : (countGate 3).1 = 2 := rfl
    omega
  · change out + e + 1 + ((countGate t.1).1 + 2) ≤ out + e + 7
    have := countGate_fst_le t.1
    omega
  · have := lt_add_length_of_mem_benchSwaps hp
    change p + ((countGate 3).1 + 2) ≤ out + e + 7
    have h3 : (countGate 3).1 = 2 := rfl
    omega

/-- **The counting circuit is written in polynomial time** from the program, the number of
certificate wires in unary and the answer wire in unary. -/
theorem polyTime_countCircuit {γ : Type} [PCode γ] {e out : γ → ℕ} {ops : γ → List (List ℕ)}
    (he : PolyTime fun c => List.replicate (e c) ())
    (hout : PolyTime fun c => List.replicate (out c) ()) (hops : PolyTime ops) :
    PolyTime fun c => countCircuit (e c) (out c) (ops c) := by
  have hB : PolyTime fun c => List.replicate (out c + e c + 1) () :=
    ((hout.append he).append (polyTime_const (List.replicate 1 ()))).congr fun c => by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
  have hops' : PolyTime fun c => ops c ++ [[out c, 0]] := by
    have h2 : PolyTime fun c => out c := PolyTime.of_unary hout
    exact hops.append (by fun_prop)
  have hop : PolyTime fun p : γ × List ℕ => (countIndex p.2.length, p.2) :=
    (polyTime_countIndex.comp (PolyTime.natLength PolyTime.snd')).prodMk PolyTime.snd'
  have hhad : PolyTime fun c => (List.range (e c)).map fun t => ((4 : Fin 5), [1 + t]) :=
    PolyTime.map (g := fun (_ : γ) (t : ℕ) => ((4 : Fin 5), [1 + t])) (by fun_prop)
      (PolyTime.listRange he)
  have hsteps : PolyTime fun c => countingSteps countIndex 4 1 (e c) (ops c ++ [[out c, 0]]) :=
    hhad.append
      (PolyTime.map (g := fun (_ : γ) (op : List ℕ) => (countIndex op.length, op)) hop hops')
  exact polyTime_route 3 hB hsteps

/-- The number of words of `e` bits with a given property is at most `2 ^ e`. -/
theorem card_words_le (e : ℕ) (P : List Bool → Prop) :
    Nat.card {y : List Bool // y.length = e ∧ P y} ≤ 2 ^ e := by
  have h := Nat.card_le_card_of_injective (β := List.Vector Bool e)
    (fun y : {y : List Bool // y.length = e ∧ P y} => ⟨y.1, y.2.1⟩)
    fun y y' h => Subtype.ext (congrArg (Subtype.val : List.Vector Bool e → List Bool) h)
  rwa [Nat.card_eq_fintype_card (α := List.Vector Bool e), card_vector, Fintype.card_bool] at h

/-- **The probability of the counting circuit.** Let every controlled negation of the program
`ops` have at least one and at most three distinct wires among `1, …, out`, and let the program
leave `R y` on the wire `out` whenever the wires from `1` on hold a word `y` of `e` bits and
every other wire holds `false`. Then the counting circuit, on a register of at least
`out + e + 4` qubits started in the zero state, shows `true` on the qubit `0` with probability
`N / 2 ^ e`, where `N` is the number of words `y` of `e` bits with `R y = true`. -/
theorem measureProb_countCircuit {e out n : ℕ} {ops : List (List ℕ)} (hn : out + e + 4 ≤ n)
    (hout : 1 ≤ out)
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, 1 ≤ a ∧ a ≤ out)
    (R : List Bool → Bool)
    (hR : ∀ y : List Bool, y.length = e → runOps ops (loadWord 1 y) out = R y) :
    measureProb (circuitMatrix countGate n (countCircuit e out ops)) (fun _ => false)
        {y | y ⟨0, by omega⟩ = true} =
      (Nat.card {y : List Bool // y.length = e ∧ R y = true} : ℝ) / 2 ^ e :=
  measureProb_route_countingSteps countGate countIndex countGate_countIndex
    (iH := 4) (iS := 3) rfl rfl (B := out + e + 1) (by omega) Nat.zero_lt_one (by omega) hout
    (by omega) ops
    (fun op hop => ⟨(hops op hop).1, (hops op hop).2.1, (hops op hop).2.2.1,
      fun a ha => ⟨((hops op hop).2.2.2 a ha).1, by
        have := ((hops op hop).2.2.2 a ha).2
        omega⟩⟩)
    R hR

/-- **The counting circuit.** For a function `g` in #P there are circuits `c x` over the five
gates, written in polynomial time, on `Q x` qubits, every gate with two idle qubits to its
right, such that the first qubit of the circuit applied to the zero state shows `1` with
probability exactly `g x / 2 ^ e x`. -/
theorem exists_counting_circuit {g : List Bool → ℕ} (hg : SharpP g) :
    ∃ (c : List Bool → List (Fin 5 × ℕ)) (Q e : List Bool → ℕ),
      PolyTime c ∧ PolyTime (fun x => List.replicate (Q x) ()) ∧
      PolyTime (fun x => List.replicate (e x) ()) ∧
      ∀ x, 3 ≤ Q x ∧ (∀ s ∈ c x, s.2 + ((countGate s.1).1 + 2) ≤ Q x) ∧ g x ≤ 2 ^ e x ∧
        ∀ hQ : 0 < Q x, measureProb (circuitMatrix countGate (Q x) (c x)) (fun _ => false)
          {y | y ⟨0, hQ⟩ = true} = (g x : ℝ) / 2 ^ e x := by
  obtain ⟨R, q, hR, hg⟩ := hg
  obtain ⟨ops, out, hops, hout, h⟩ := exists_verifierOps_of_inFP hR q
  have he : PolyTime fun x : List Bool => List.replicate (q.eval x.length) () :=
    ((polyTime_unary_eval q).comp polyTime_length).congr fun x => by rw [List.length_replicate]
  refine ⟨fun x => countCircuit (q.eval x.length) (out x) (ops x),
    fun x => out x + q.eval x.length + 7, fun x => q.eval x.length,
    polyTime_countCircuit he hout hops, ?_, he,
    fun x => ⟨(show 3 ≤ 7 by norm_num).trans (Nat.le_add_left 7 _), fun s hs => ?_, ?_,
      fun hQ => ?_⟩⟩
  · exact ((hout.append he).append (polyTime_const (List.replicate 7 ()))).congr fun x => by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
  · exact add_le_of_mem_countCircuit (fun op hop => ((h x).2.1 op hop).2.1) hs
  · rw [hg x]
    exact card_words_le _ _
  · rw [hg x]
    exact measureProb_countCircuit (Nat.add_le_add_left (by norm_num) _) (h x).1 (h x).2.1 (R x)
      (h x).2.2

end JonesCounting
