import Canon.Lemmas.JonesApproximation.Circuit.InstrPolyTime
import Canon.Lemmas.JonesApproximation.Circuit.Layout
import Canon.Lemmas.JonesApproximation.Circuit.ParserPolyTime
import Canon.Lemmas.Quantum.Wire.Uniform

/-!
# The circuits for the Jones polynomial form a uniform family

The circuit `JonesApproximation.idealCircuit r L A fs F` of
`Canon.Lemmas.JonesApproximation.Circuit.Layout` is written in polynomial time from the length
`L` of the input in unary, when the number `A` of bits of the answer and the number `fs` of
qubits of the program `F` are computed in unary, and the program `F` itself, in polynomial time
from `L` in unary (`JonesApproximation.inFP_circuitCode_idealCircuit`).
-/

namespace JonesApproximation

open Complexity Quantum Quantum.Wire

/-- The number of samples is at most `1024 * L ^ 2 + 255`. -/
theorem two_pow_sampleExp_le (L : ℕ) : 2 ^ sampleExp L ≤ 1024 * (L * L) + 256 := by
  unfold sampleExp
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hs : 0 < Nat.size L := Nat.size_pos.2 hL
    have h₁ : 2 ^ (Nat.size L - 1) ≤ L := Nat.lt_size.1 (Nat.sub_lt hs one_pos)
    have h₂ : 2 ^ Nat.size L = 2 * 2 ^ (Nat.size L - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    have h₃ : 2 ^ Nat.size L ≤ 2 * L := by omega
    have h₄ : 2 ^ (2 * Nat.size L + 8) = 256 * (2 ^ Nat.size L * 2 ^ Nat.size L) := by
      rw [pow_add, two_mul, pow_add]
      norm_num
      ring
    have h₅ := Nat.mul_le_mul h₃ h₃
    rw [h₄]
    nlinarith

/-- Two lists of units of the same length are equal. -/
theorem unit_list_ext {l l' : List Unit} (h : l.length = l'.length) : l = l' := by
  rw [eq_replicate_length_unit l, eq_replicate_length_unit l', h]

/-- The number of samples of each part is computed in unary in polynomial time from the length
of the input in unary. -/
theorem polyTime_sampleCount :
    PolyTime fun l : List Unit => List.replicate (sampleCount l.length) () := by
  have hLn : PolyTime fun l : List Unit => l.length := PolyTime.natLength polyTime_id
  have hsize : PolyTime fun l : List Unit => List.replicate (Nat.size l.length) () :=
    PolyTime.natSize hLn
  have hexp : PolyTime fun l : List Unit => List.replicate (sampleExp l.length) () :=
    ((hsize.append hsize).append (polyTime_const (List.replicate 8 ()))).congr fun l =>
      unit_list_ext (by simp [sampleExp, two_mul])
  have hbound : PolyTime fun l : List Unit =>
      List.replicate (1024 * (l.length * l.length) + 256) () :=
    (polyTime_unary_eval (1024 * (Polynomial.X * Polynomial.X) + 256)).congr fun l => by simp
  have hpow : PolyTime fun l : List Unit => List.replicate (2 ^ sampleExp l.length) () :=
    PolyTime.unary_of_le (PolyTime.two_pow hexp) hbound fun l => two_pow_sampleExp_le l.length
  exact hpow.tail.congr fun l => List.tail_replicate

/-- The index of the controlled negation on a number of qubits is computed in polynomial
time. -/
theorem polyTime_opIndex : PolyTime opIndex := by
  unfold opIndex
  exact PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 1)) (polyTime_const 0)
    (PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 2)) (polyTime_const 1)
      (polyTime_const 2))

section Flags

variable {γ : Type} [PCode γ]

/-- The number `1` or `0` of a truth value computed in polynomial time. -/
theorem polyTime_toNat {f : γ → Bool} (hf : PolyTime f) : PolyTime fun c => (f c).toNat :=
  (PolyTime.of_finite Bool.toNat).comp hf

/-- The wire of a letter flag is computed in polynomial time. -/
theorem polyTime_letterFlag {L base : γ → ℕ} (hL : PolyTime L) (hbase : PolyTime base) :
    PolyTime fun p : γ × ℕ × ℕ × Bool => letterFlag (L p.1) (base p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hb : PolyTime fun p : γ × ℕ × ℕ × Bool => p.2.2.2.toNat :=
    polyTime_toNat (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd'))
  have hL' : PolyTime fun p : γ × ℕ × ℕ × Bool => L p.1 := hL.comp PolyTime.fst'
  have hbase' : PolyTime fun p : γ × ℕ × ℕ × Bool => base p.1 := hbase.comp PolyTime.fst'
  have hj : PolyTime fun p : γ × ℕ × ℕ × Bool => p.2.1 := PolyTime.fst'.comp PolyTime.snd'
  have ha : PolyTime fun p : γ × ℕ × ℕ × Bool => p.2.2.1 :=
    PolyTime.fst'.comp (PolyTime.snd'.comp PolyTime.snd')
  exact (hbase'.add ((polyTime_const 3).mul hL')).add
    ((((hj.mul ((polyTime_const 2).mul hL')).add ha).mul (polyTime_const 2)).add hb)

/-- The wire of a crossing flag is computed in polynomial time. -/
theorem polyTime_crossFlag {L base : γ → ℕ} (hL : PolyTime L) (hbase : PolyTime base) :
    PolyTime fun p : γ × ℕ × Bool × Bool => crossFlag (L p.1) (base p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have hb : PolyTime fun p : γ × ℕ × Bool × Bool => p.2.2.1.toNat :=
    polyTime_toNat (PolyTime.fst'.comp (PolyTime.snd'.comp PolyTime.snd'))
  have hq : PolyTime fun p : γ × ℕ × Bool × Bool => p.2.2.2.toNat :=
    polyTime_toNat (PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd'))
  have hL' : PolyTime fun p : γ × ℕ × Bool × Bool => L p.1 := hL.comp PolyTime.fst'
  have hbase' : PolyTime fun p : γ × ℕ × Bool × Bool => base p.1 := hbase.comp PolyTime.fst'
  have hc : PolyTime fun p : γ × ℕ × Bool × Bool => p.2.1 := PolyTime.fst'.comp PolyTime.snd'
  exact (hbase'.add (((polyTime_const 7).mul hL').add ((polyTime_const 4).mul (hL'.mul hL')))).add
    ((((polyTime_const 4).mul hc).add ((polyTime_const 2).mul hb)).add hq)

/-- The wire of the parity flag is computed in polynomial time. -/
theorem polyTime_parityFlag {L base : γ → ℕ} (hL : PolyTime L) (hbase : PolyTime base) :
    PolyTime fun c => parityFlag (L c) (base c) :=
  hbase.add (((polyTime_const 11).mul hL).add ((polyTime_const 4).mul (hL.mul hL)))

/-- The negations that write the walk `1, 2, 1, 2, …` are computed in polynomial time from the
bound on the number of letters, in unary, and the first wire of the walk register. -/
theorem polyTime_zigzagOps (r : ℕ) {L wb : γ → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ()) (hwb : PolyTime wb) :
    PolyTime fun c => zigzagOps r (L c) (wb c) := by
  have hL1 : PolyTime fun c => List.replicate (L c + 1) () :=
    PolyTime.cons (polyTime_const ()) hL
  have hwb' : PolyTime fun p : γ × ℕ => wb p.1 := hwb.comp PolyTime.fst'
  have hu : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have h₁ : PolyTime fun p : γ × ℕ => wb p.1 + 2 * p.2 * r + 1 :=
    (hwb'.add (((polyTime_const 2).mul hu).mul (polyTime_const r))).add (polyTime_const 1)
  have h₂ : PolyTime fun p : γ × ℕ => wb p.1 + (2 * p.2 + 1) * r + 2 :=
    (hwb'.add ((((polyTime_const 2).mul hu).add (polyTime_const 1)).mul (polyTime_const r))).add
      (polyTime_const 2)
  have hg : PolyTime fun p : γ × ℕ =>
      [[wb p.1 + 2 * p.2 * r + 1], [wb p.1 + (2 * p.2 + 1) * r + 2]] :=
    (h₁.cons (polyTime_const [])).cons ((h₂.cons (polyTime_const [])).cons (polyTime_const []))
  exact PolyTime.flatMap
    (g := fun c u => [[wb c + 2 * u * r + 1], [wb c + (2 * u + 1) * r + 2]]) hg
    (PolyTime.listRange hL1)

end Flags

section Family

variable (r : ℕ) {A fs : ℕ → ℕ} {F : ℕ → List (List ℕ)}

/-- The number of qubits of the parser is computed in polynomial time. -/
theorem polyTime_parseSize : PolyTime fun l : List Unit => parseSize l.length := by
  have hLn : PolyTime fun l : List Unit => l.length := PolyTime.natLength polyTime_id
  have h : PolyTime fun l : List Unit =>
      l.length ^ 3 + 9 * l.length ^ 2 + 19 * l.length + 5 :=
    ((((hLn.pow_const 3).add ((polyTime_const 9).mul (hLn.pow_const 2))).add
      ((polyTime_const 19).mul hLn)).add (polyTime_const 5))
  exact h.congr fun l => (parseSize_eq l.length).symm

/-- The first qubit of the copies is computed in polynomial time. -/
theorem polyTime_copyBase (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ()) :
    PolyTime fun l : List Unit => copyBase l.length (A l.length) :=
  (((PolyTime.natLength polyTime_id).add (PolyTime.of_unary hA)).add (polyTime_const 1)).add
    polyTime_parseSize

/-- The program that the circuit runs first is computed in polynomial time from the length of
the input in unary. -/
theorem polyTime_preOps (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ()) :
    PolyTime fun l : List Unit => preOps r l.length (A l.length) := by
  have hL : PolyTime fun l : List Unit => List.replicate l.length () := polyTime_length
  have hLn : PolyTime fun l : List Unit => l.length := PolyTime.natLength polyTime_id
  have hAn : PolyTime fun l : List Unit => A l.length := PolyTime.of_unary hA
  have hparse : PolyTime fun l : List Unit => parseOps l.length (parseBase l.length (A l.length)) :=
    polyTime_parseOps hL ((hLn.add hAn).add (polyTime_const 1))
  have hone : PolyTime fun l : List Unit => [oneWire l.length (A l.length)] :=
    (hLn.add hAn).cons (polyTime_const [])
  have hcount : PolyTime fun l : List Unit => List.replicate (2 * sampleCount l.length) () :=
    (polyTime_sampleCount.append polyTime_sampleCount).congr fun l =>
      unit_list_ext (by simp [two_mul])
  have hwb : PolyTime fun p : List Unit × ℕ =>
      copyBase p.1.length (A p.1.length) + p.2 * (walkSize r p.1.length + 1) + 1 :=
    (((polyTime_copyBase hA).comp PolyTime.fst').add (PolyTime.snd'.mul
      (((((polyTime_const 2).mul (hLn.comp PolyTime.fst')).add (polyTime_const 2)).mul
        (polyTime_const r)).add (polyTime_const 1)))).add (polyTime_const 1)
  have hzig : PolyTime fun p : List Unit × ℕ => zigzagOps r p.1.length
      (copyBase p.1.length (A p.1.length) + p.2 * (walkSize r p.1.length + 1) + 1) :=
    polyTime_zigzagOps r (hL.comp PolyTime.fst') hwb
  have hall : PolyTime fun l : List Unit => (List.range (2 * sampleCount l.length)).flatMap
      fun t => zigzagOps r l.length (copyBase l.length (A l.length) +
        t * (walkSize r l.length + 1) + 1) :=
    PolyTime.flatMap (g := fun (l : List Unit) t => zigzagOps r l.length
      (copyBase l.length (A l.length) + t * (walkSize r l.length + 1) + 1)) hzig
      (PolyTime.listRange hcount)
  exact hparse.append (hone.cons hall)

/-- The instructions of the Hadamard tests are computed in polynomial time from the length of
the input in unary and the index of the copy. -/
theorem polyTime_instrs (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ()) :
    PolyTime fun p : List Unit × ℕ => instrs r p.1.length (A p.1.length) p.2 := by
  have hL : PolyTime fun p : List Unit × ℕ => List.replicate p.1.length () :=
    polyTime_length.comp PolyTime.fst'
  have hLn : PolyTime fun p : List Unit × ℕ => p.1.length := PolyTime.of_unary hL
  have hAn : PolyTime fun p : List Unit × ℕ => A p.1.length :=
    (PolyTime.of_unary hA).comp PolyTime.fst'
  have hbase : PolyTime fun p : List Unit × ℕ =>
      parseBase p.1.length (A p.1.length) + tokSize p.1.length := by
    have h : PolyTime fun p : List Unit × ℕ =>
        p.1.length + A p.1.length + 1 + (p.1.length + 1) * (p.1.length + 2) ^ 2 :=
      ((hLn.add hAn).add (polyTime_const 1)).add
        ((hLn.add (polyTime_const 1)).mul ((hLn.add (polyTime_const 2)).pow_const 2))
    exact h.congr fun p => by rw [tokSize_eq]; rfl
  have hcount : PolyTime fun p : List Unit × ℕ => sampleCount p.1.length :=
    (PolyTime.of_unary polyTime_sampleCount).comp PolyTime.fst'
  have himag : PolyTime fun p : List Unit × ℕ =>
      if sampleCount p.1.length ≤ p.2 then imagInstrs r (oneWire p.1.length (A p.1.length))
      else [] :=
    PolyTime.ite (PolyTime.natLE hcount PolyTime.snd') (polyTime_imagInstrs r (hLn.add hAn))
      (polyTime_const [])
  exact ((polyTime_pathInstrs r hL (polyTime_letterFlag hLn hbase)).append
    (polyTime_phaseInstrs r hL (polyTime_crossFlag hLn hbase)
      (polyTime_parityFlag hLn hbase))).append himag

/-- The steps of the circuit, each gate with the list of its wires, are computed in polynomial
time from the length of the input in unary, when the program that writes the answer is. -/
theorem polyTime_wireSteps (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ())
    (hF : PolyTime fun l : List Unit => F l.length) :
    PolyTime fun l : List Unit => wireSteps r l.length (A l.length) (F l.length) := by
  have hLn : PolyTime fun l : List Unit => l.length := PolyTime.natLength polyTime_id
  have hcount : PolyTime fun l : List Unit => List.replicate (2 * sampleCount l.length) () :=
    (polyTime_sampleCount.append polyTime_sampleCount).congr fun l =>
      unit_list_ext (by simp [two_mul])
  have hwalk : PolyTime fun l : List Unit => walkSize r l.length :=
    (((polyTime_const 2).mul hLn).add (polyTime_const 2)).mul (polyTime_const r)
  exact polyTime_samplingSteps polyTime_opIndex 4 (polyTime_preOps r hA) hF hcount
    (polyTime_copyBase hA) hwalk (polyTime_instrs r hA)

/-- The first qubit of the bench is computed in unary in polynomial time from the length of the
input in unary. -/
theorem polyTime_benchBase (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ())
    (hfs : PolyTime fun l : List Unit => List.replicate (fs l.length) ()) :
    PolyTime fun l : List Unit =>
      List.replicate (benchBase r l.length (A l.length) (fs l.length)) () := by
  have hpoly := polyTime_unary_eval
    (Polynomial.X + 1 + (Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 + 19 * Polynomial.X + 5) +
      2 * (1024 * (Polynomial.X * Polynomial.X) + 256) *
        ((2 * Polynomial.X + 2) * Polynomial.C r + 1) + 1)
  refine ((hpoly.append hA).append hfs).congr fun l => unit_list_ext ?_
  simp only [List.length_append, List.length_replicate, benchBase, zeroWire, copyBase,
    walkSize, parseSize_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C]
  ring

/-- The circuits for the Jones polynomial form a polynomial-time uniform family, when the number
`A L` of bits of the answer and the number `fs L` of qubits of the program `F L` that writes the
answer are computed in unary, and the program itself, in polynomial time from the length `L` of
the input in unary, and every step of the circuit has fewer than `k` wires. -/
theorem inFP_circuitCode_idealCircuit
    (hA : PolyTime fun l : List Unit => List.replicate (A l.length) ())
    (hfs : PolyTime fun l : List Unit => List.replicate (fs l.length) ())
    (hF : PolyTime fun l : List Unit => F l.length) {k : ℕ}
    (hk : ∀ L, ∀ s ∈ wireSteps r L (A L) (F L), s.2.length + 1 ≤ k) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun L => idealCircuit r L (A L) (fs L) (F L) := by
  have hzero : PolyTime fun l : List Unit => zeroWire r l.length (A l.length) (fs l.length) := by
    have h : PolyTime fun l : List Unit =>
        (List.replicate (benchBase r l.length (A l.length) (fs l.length)) ()).tail.length :=
      PolyTime.natLength (polyTime_benchBase r hA hfs).tail
    exact h.congr fun l => by simp [benchBase]
  have hstep : PolyTime fun p : List Unit × Fin 8 × List ℕ =>
      (p.2.1, zeroWire r p.1.length (A p.1.length) (fs p.1.length) :: p.2.2) :=
    (PolyTime.fst'.comp PolyTime.snd').prodMk
      ((hzero.comp PolyTime.fst').cons (PolyTime.snd'.comp PolyTime.snd'))
  have hc : PolyTime fun l : List Unit =>
      (wireSteps r l.length (A l.length) (F l.length)).map fun s =>
        (s.1, zeroWire r l.length (A l.length) (fs l.length) :: s.2) :=
    PolyTime.map (g := fun (l : List Unit) (s : Fin 8 × List ℕ) =>
      (s.1, zeroWire r l.length (A l.length) (fs l.length) :: s.2)) hstep
      (polyTime_wireSteps r hA hF)
  refine inFP_circuitCode_route (N := 8) 3 (polyTime_benchBase r hA hfs) hc (k := k)
    fun L s hs => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  simpa using hk L t ht

end Family

section Lengths

/-- For inputs of at least two bits, the steps of the program that the circuit runs first have
at most three wires. -/
theorem length_le_of_mem_preOps {r L A : ℕ} (hL : 2 ≤ L) {op : List ℕ}
    (hop : op ∈ preOps r L A) : op.length ≤ 3 := by
  simp only [preOps, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range] at hop
  rcases hop with hop | rfl | ⟨t, -, hop⟩
  · exact (forall_mem_parseOps hL (show L ≤ parseBase L A by unfold parseBase; omega) le_rfl
      op hop).2.1
  · simp
  · simp only [zigzagOps, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hop
    obtain ⟨u, -, rfl | rfl⟩ := hop <;> simp

/-- The gates of the instructions of a Hadamard test act on at most `3 * r` wires. -/
theorem length_le_of_mem_instrs {r L A t : ℕ} {x : Fin 8 × ℕ × List ℕ}
    (hx : x ∈ instrs r L A t) : x.2.2.length ≤ 3 * r := by
  have htriple : ∀ a, (tripleList r a).length = 3 * r := fun a => by simp [tripleList]
  simp only [instrs, pathInstrs, phaseInstrs, imagInstrs, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hx
  rcases hx with (⟨j, -, a, -, rfl | rfl⟩ | ⟨c, -, b, -, q, -, -, rfl⟩ | ⟨-, rfl⟩) | hx
  · exact (htriple a).le
  · exact (htriple a).le
  · simp
  · simp
  · split_ifs at hx
    · rw [List.mem_replicate] at hx
      rw [hx.2]
      simp
    · exact absurd hx List.not_mem_nil

/-- For inputs of at least two bits, the steps of the circuit have at most `3 * r + 3` wires,
when the steps of the program that writes the answer have at most three. -/
theorem length_le_of_mem_wireSteps {r L A : ℕ} {F : List (List ℕ)} (hL : 2 ≤ L)
    (hF : ∀ op ∈ F, op.length ≤ 3) {s : Fin 8 × List ℕ} (hs : s ∈ wireSteps r L A F) :
    s.2.length ≤ 3 * r + 3 := by
  simp only [wireSteps, samplingSteps, testSteps, List.mem_append, List.mem_map,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (⟨op, hop, rfl⟩ | ⟨t, -, rfl | ⟨x, hx, rfl⟩ | rfl⟩) | ⟨op, hop, rfl⟩
  · exact (length_le_of_mem_preOps hL hop).trans (Nat.le_add_left 3 _)
  · simp
  · have := length_le_of_mem_instrs hx
    simp only [instrStep, List.length_cons, List.length_map]
    omega
  · simp
  · exact (hF op hop).trans (Nat.le_add_left 3 _)

/-- Finitely many lists of steps have a common bound on the number of wires of a step. -/
theorem exists_forall_length_le {α : Type*} (c : ℕ → List (α × List ℕ)) (N : ℕ) :
    ∃ K, ∀ L < N, ∀ s ∈ c L, s.2.length ≤ K := by
  induction N with
  | zero => exact ⟨0, fun L hL => absurd hL (Nat.not_lt_zero L)⟩
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + ((c N).map fun s => s.2.length).sum, fun L hL s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hL with h | rfl
    · exact (hK L h s hs).trans (Nat.le_add_right _ _)
    · exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun s : α × List ℕ => s.2.length) hs)).trans
          (Nat.le_add_left _ _)

/-- **The circuits for the Jones polynomial form a polynomial-time uniform family.** If the
numbers of bits of the answer and of qubits of the program `F L` that writes the answer are
polynomials in the length `L` of the input, the program is computed in polynomial time from `L`
in unary and its steps have at most three wires, then a machine writes the description of the
circuit for inputs of length `L` in polynomial time from `L` in unary. -/
theorem inFP_idealCircuit (r : ℕ) (alen fsz : Polynomial ℕ) (F : ℕ → List (List ℕ))
    (hFpoly : PolyTime fun u : List Unit => F u.length)
    (hFops : ∀ L, ∀ op ∈ F L, op.length ≤ 3) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode
      fun L => idealCircuit r L (alen.eval L) (fsz.eval L) (F L) := by
  obtain ⟨K, hK⟩ := exists_forall_length_le (fun L => wireSteps r L (alen.eval L) (F L)) 2
  refine inFP_circuitCode_idealCircuit r (polyTime_unary_eval alen) (polyTime_unary_eval fsz)
    hFpoly (k := K + (3 * r + 3) + 1) fun L s hs => ?_
  rcases Nat.lt_or_ge L 2 with hL | hL
  · have := hK L hL s hs
    omega
  · have := length_le_of_mem_wireSteps hL (hFops L) hs
    omega

end Lengths

end JonesApproximation
