import Canon.Lemmas.JonesApproximation.Circuit.TestMatrix

/-!
# The state after the first program of the circuit

The circuit that approximates the Jones polynomial of a plat closure
(`JonesApproximation.idealCircuit`) first runs the program `JonesApproximation.preOps`: the
parser, a negation of the wire `oneWire`, and negations that write the zigzag walk
`1, 2, 1, 2, …` on the walk register of every copy. This file computes the values of the wires
after this program on the code of an instance, and shows that the controlled negations of the
program and the instructions of the Hadamard tests are valid.

* `Quantum.Wire.runOps_map_singleton`: negations of distinct wires negate exactly these wires.
* `JonesApproximation.runOps_zigzagOps`: the zigzag negations negate, in every walk register,
  exactly the wires `j` with `j % r = zigzagVertex (j / r)`.
* `JonesApproximation.preState`: the values of the wires after the first program, with its
  values on an instance: `preState_of_lt` (the input is kept), `preState_of_lt_oneWire`,
  `preState_oneWire`, `preState_of_lt_copyBase` (the region of the parser holds what the parser
  leaves), `preState_letterFlag`, `preState_crossFlag`, `preState_parityFlag` (the flags of the
  instance), `preState_control`, `preState_walk` (the copies) and `preState_of_fmtBase_le`.
* `JonesApproximation.forall_mem_preOps`, `JonesApproximation.forall_mem_instrs`: validity of
  the controlled negations of the first program and of the instructions of the Hadamard tests.
-/

namespace Quantum.Wire

/-- Negations of distinct wires negate exactly these wires. -/
theorem runOps_map_singleton {l : List ℕ} (hl : l.Nodup) (s : ℕ → Bool) (i : ℕ) :
    runOps (l.map fun a => [a]) s i = if i ∈ l then !s i else s i := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, runOps_cons, ih (List.nodup_cons.1 hl).2, applyOp_singleton]
    by_cases hia : i = a
    · subst hia
      rw [if_neg (List.nodup_cons.1 hl).1, if_pos List.mem_cons_self, Function.update_self]
    · rw [Function.update_of_ne hia]
      simp only [List.mem_cons, hia, false_or]

/-- Lists of numbers without repetition that lie in consecutive intervals make a list without
repetition when put one after the other: here the `t`-th list lies in the interval from `lo t`
to `lo (t + 1)`. -/
theorem nodup_flatMap_range_of_mem {f : ℕ → List ℕ} {n : ℕ} (lo : ℕ → ℕ)
    (hlo : ∀ t, lo t ≤ lo (t + 1)) (hf : ∀ t < n, (f t).Nodup)
    (hmem : ∀ t < n, ∀ a ∈ f t, lo t ≤ a ∧ a < lo (t + 1)) :
    ((List.range n).flatMap f).Nodup := by
  have hmono : ∀ t t', t ≤ t' → lo t ≤ lo t' := fun t t' h =>
    Nat.le_induction le_rfl (fun k _ ih => ih.trans (hlo k)) t' h
  rw [List.nodup_flatMap]
  refine ⟨fun t ht => hf t (List.mem_range.1 ht), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro t t' ht ht' htt'
  rw [Function.onFun, List.disjoint_left]
  intro a ha hb
  have h1 := (hmem t (List.mem_range.1 ht) a ha).2
  have h2 := (hmem t' (List.mem_range.1 ht') a hb).1
  have h3 := hmono (t + 1) t' htt'
  omega

end Quantum.Wire

namespace JonesApproximation

open Quantum Quantum.Wire

/-- The wires negated by the zigzag negations of `n` walk registers of `2 * L + 2` vertices, the
register `t` starting at the wire `cb + t * ((2 * L + 2) * r + 1) + 1`. -/
theorem mem_zigzagTargets {r L cb n : ℕ} (hr : 3 ≤ r) (i : ℕ) :
    (i ∈ (List.range n).flatMap fun t => (List.range (L + 1)).flatMap fun u =>
        [cb + t * ((2 * L + 2) * r + 1) + 1 + 2 * u * r + 1,
          cb + t * ((2 * L + 2) * r + 1) + 1 + (2 * u + 1) * r + 2]) ↔
      ∃ t < n, ∃ j < (2 * L + 2) * r, i = cb + t * ((2 * L + 2) * r + 1) + 1 + j ∧
        j % r = zigzagVertex (j / r) := by
  have hr0 : 0 < r := by omega
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.1 h
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 h
    rw [List.mem_range] at ht hu
    have hur : u * r ≤ L * r := Nat.mul_le_mul_right r (by omega)
    have e1 : 2 * u * r = 2 * (u * r) := by ring
    have e2 : (2 * u + 1) * r = 2 * (u * r) + r := by ring
    have e3 : (2 * L + 2) * r = 2 * (L * r) + 2 * r := by ring
    rcases List.mem_pair.1 h with rfl | rfl
    · refine ⟨t, ht, 2 * u * r + 1, by omega, by omega, ?_⟩
      rw [show 2 * u * r + 1 = 1 + 2 * u * r by omega, Nat.add_mul_mod_self_right,
        Nat.add_mul_div_right _ _ hr0, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
        zigzagVertex, if_pos (by omega)]
    · refine ⟨t, ht, (2 * u + 1) * r + 2, by omega, by omega, ?_⟩
      rw [show (2 * u + 1) * r + 2 = 2 + (2 * u + 1) * r by omega, Nat.add_mul_mod_self_right,
        Nat.add_mul_div_right _ _ hr0, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
        zigzagVertex, if_neg (by omega)]
  · rintro ⟨t, ht, j, hj, rfl, hjz⟩
    refine List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, ?_⟩
    have hdm := Nat.div_add_mod j r
    have hv : j / r < 2 * L + 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
    unfold zigzagVertex at hjz
    split_ifs at hjz with hpar
    · refine List.mem_flatMap.2 ⟨j / r / 2, List.mem_range.2 (by omega),
        List.mem_pair.2 (Or.inl ?_)⟩
      have e : 2 * (j / r / 2) = j / r := by omega
      rw [e, Nat.mul_comm (j / r) r]
      omega
    · refine List.mem_flatMap.2 ⟨j / r / 2, List.mem_range.2 (by omega),
        List.mem_pair.2 (Or.inr ?_)⟩
      have e : 2 * (j / r / 2) + 1 = j / r := by omega
      rw [e, Nat.mul_comm (j / r) r]
      omega

/-- The zigzag negations of `n` walk registers negate exactly the wires `j` of the registers
with `j % r = zigzagVertex (j / r)`: the wire of the vertex `1` or `2` of each place. -/
theorem runOps_zigzagOps {r L cb n : ℕ} (hr : 3 ≤ r) (s : ℕ → Bool) (i : ℕ) :
    runOps ((List.range n).flatMap fun t => zigzagOps r L (cb + t * (walkSize r L + 1) + 1)) s i =
      if ∃ t < n, ∃ j < walkSize r L, i = cb + t * (walkSize r L + 1) + 1 + j ∧
          j % r = zigzagVertex (j / r) then !s i else s i := by
  have hops : ((List.range n).flatMap fun t =>
      zigzagOps r L (cb + t * (walkSize r L + 1) + 1)) =
      ((List.range n).flatMap fun t => (List.range (L + 1)).flatMap fun u =>
        [cb + t * ((2 * L + 2) * r + 1) + 1 + 2 * u * r + 1,
          cb + t * ((2 * L + 2) * r + 1) + 1 + (2 * u + 1) * r + 2]).map fun a => [a] := by
    simp only [zigzagOps, walkSize, List.map_flatMap, List.map_cons, List.map_nil]
  have e3 : (2 * L + 2) * r = 2 * (L * r) + 2 * r := by ring
  have hinner : ∀ (g u : ℕ), u < L + 1 →
      ∀ a ∈ [g + 2 * u * r + 1, g + (2 * u + 1) * r + 2],
        g + 2 * u * r ≤ a ∧ a < g + 2 * (u + 1) * r := by
    intro g u hu a ha
    have e1 : 2 * u * r = 2 * (u * r) := by ring
    have e2 : (2 * u + 1) * r = 2 * (u * r) + r := by ring
    have e4 : 2 * (u + 1) * r = 2 * (u * r) + 2 * r := by ring
    rcases List.mem_pair.1 ha with rfl | rfl <;> omega
  have hnodup : ((List.range n).flatMap fun t => (List.range (L + 1)).flatMap fun u =>
      [cb + t * ((2 * L + 2) * r + 1) + 1 + 2 * u * r + 1,
        cb + t * ((2 * L + 2) * r + 1) + 1 + (2 * u + 1) * r + 2]).Nodup := by
    refine nodup_flatMap_range_of_mem (fun t => cb + t * ((2 * L + 2) * r + 1))
      (fun t => by simp only [Nat.succ_mul]; omega) (fun t _ => ?_) (fun t _ a ha => ?_)
    · refine nodup_flatMap_range_of_mem
        (fun u => cb + t * ((2 * L + 2) * r + 1) + 1 + 2 * u * r) (fun u => ?_) (fun u _ => ?_)
        (fun u hu a ha => hinner _ u hu a ha)
      · have e1 : 2 * u * r = 2 * (u * r) := by ring
        have e4 : 2 * (u + 1) * r = 2 * (u * r) + 2 * r := by ring
        omega
      · have e1 : 2 * u * r = 2 * (u * r) := by ring
        have e2 : (2 * u + 1) * r = 2 * (u * r) + r := by ring
        refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
        rw [List.mem_singleton]
        omega
    · obtain ⟨u, hu, ha⟩ := List.mem_flatMap.1 ha
      rw [List.mem_range] at hu
      have h1 := hinner (cb + t * ((2 * L + 2) * r + 1) + 1) u hu a ha
      have hur : u * r ≤ L * r := Nat.mul_le_mul_right r (by omega)
      have e1 : 2 * u * r = 2 * (u * r) := by ring
      have e4 : 2 * (u + 1) * r = 2 * (u * r) + 2 * r := by ring
      have e5 : (t + 1) * ((2 * L + 2) * r + 1) =
          t * ((2 * L + 2) * r + 1) + ((2 * L + 2) * r + 1) := Nat.succ_mul _ _
      omega
  rw [hops, runOps_map_singleton hnodup]
  by_cases h : ∃ t < n, ∃ j < walkSize r L, i = cb + t * (walkSize r L + 1) + 1 + j ∧
      j % r = zigzagVertex (j / r)
  · rw [if_pos h, if_pos ((mem_zigzagTargets hr i).2 h)]
  · rw [if_neg h, if_neg fun h' => h ((mem_zigzagTargets hr i).1 h')]

/-- The values of the wires after the first program of the circuit, on the input `x`. -/
def preState (r L A : ℕ) (x : List Bool) : ℕ → Bool :=
  runOps (preOps r L A) fun i => x.getD i false

/-- The state after the first program: the state after the parser, with the wire `oneWire`
negated and then the wires of the zigzag walk of every copy negated. -/
theorem preState_eq {r : ℕ} (hr : 3 ≤ r) (L A : ℕ) (x : List Bool) (i : ℕ) :
    preState r L A x i =
      if ∃ t < 2 * sampleCount L, ∃ j < walkSize r L,
          i = copyBase L A + t * (walkSize r L + 1) + 1 + j ∧ j % r = zigzagVertex (j / r) then
        !applyOp [oneWire L A] (runOps (parseOps L (parseBase L A)) fun i => x.getD i false) i
      else applyOp [oneWire L A]
        (runOps (parseOps L (parseBase L A)) fun i => x.getD i false) i := by
  rw [preState, preOps, runOps_append, runOps_cons, runOps_zigzagOps hr]

section

variable {r : ℕ} {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
  {o : (Braid.platClosure n w).Orientation} {M L : ℕ} (A : ℕ)

/-- A wire that is not a wire of a walk register keeps, in the first program, the value that
the parser and the negation of `oneWire` leave. -/
theorem preState_of_not_walk (hr : 3 ≤ r) (x : List Bool) {i : ℕ}
    (hi : ∀ t < 2 * sampleCount L, ∀ j < walkSize r L,
      i ≠ copyBase L A + t * (walkSize r L + 1) + 1 + j) :
    preState r L A x i =
      applyOp [oneWire L A] (runOps (parseOps L (parseBase L A)) fun i => x.getD i false) i := by
  rw [preState_eq hr, if_neg]
  rintro ⟨t, ht, j, hj, h, -⟩
  exact hi t ht j hj h

/-- The parser of the circuit, on the code of an instance: it changes no wire outside its
region, which ends where the copies start. -/
theorem runOps_parseOps_parseBase (hx : (instanceCode n w o M).length = L) {i : ℕ}
    (hi : i < parseBase L A ∨ copyBase L A ≤ i) :
    runOps (parseOps L (parseBase L A)) (fun i => (instanceCode n w o M).getD i false) i =
      (instanceCode n w o M).getD i false :=
  (runOps_parseOps hx (base := parseBase L A) (by simp only [parseBase]; omega)
    (fun _ _ => rfl) (fun i h1 _ => List.getD_eq_default _ _ (by
      simp only [parseBase] at h1
      omega))).1 i (by simp only [parseBase, copyBase] at hi ⊢; omega)

/-- The first program keeps the input: the first `L` wires hold the code of the instance. -/
theorem preState_of_lt (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {i : ℕ} (hi : i < L) :
    preState r L A (instanceCode n w o M) i = (instanceCode n w o M).getD i false := by
  rw [preState_of_not_walk A hr _ fun t _ j _ => by simp only [copyBase]; omega,
    applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega),
    runOps_parseOps_parseBase A hx (Or.inl (by simp only [parseBase]; omega))]

/-- After the first program the wires between the input and `oneWire` hold `false`. -/
theorem preState_of_lt_oneWire (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {i : ℕ}
    (hi : L ≤ i) (hi' : i < oneWire L A) :
    preState r L A (instanceCode n w o M) i = false := by
  simp only [oneWire] at hi'
  rw [preState_of_not_walk A hr _ fun t _ j _ => by simp only [copyBase]; omega,
    applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega),
    runOps_parseOps_parseBase A hx (Or.inl (by simp only [parseBase]; omega)),
    List.getD_eq_default _ _ (by omega)]

/-- After the first program the wire `oneWire` holds `true`. -/
theorem preState_oneWire (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) :
    preState r L A (instanceCode n w o M) (oneWire L A) = true := by
  rw [preState_of_not_walk A hr _ fun t _ j _ => by simp only [copyBase, oneWire]; omega,
    applyOp_singleton, Function.update_self,
    runOps_parseOps_parseBase A hx (Or.inl (by simp only [parseBase, oneWire]; omega)),
    List.getD_eq_default _ _ (by simp only [oneWire]; omega)]
  rfl

/-- After the first program the wires of the region of the parser hold what the parser
leaves on them. -/
theorem preState_of_lt_copyBase (hr : 3 ≤ r) (_hx : (instanceCode n w o M).length = L) {i : ℕ}
    (hi : parseBase L A ≤ i) (hi' : i < copyBase L A) :
    preState r L A (instanceCode n w o M) i =
      runOps (parseOps L (parseBase L A)) (fun i => (instanceCode n w o M).getD i false) i := by
  simp only [parseBase] at hi
  rw [preState_of_not_walk A hr _ fun t _ j _ => by omega,
    applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega)]

/-- After the first program the wires from `fmtBase` on hold `false`. -/
theorem preState_of_fmtBase_le (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {i : ℕ}
    (hi : fmtBase r L A ≤ i) : preState r L A (instanceCode n w o M) i = false := by
  simp only [fmtBase] at hi
  have hcb : L + A + 1 ≤ copyBase L A := by simp only [copyBase]; omega
  rw [preState_of_not_walk A hr _ fun t ht j hj => by
      have h1 := Nat.mul_le_mul_right (walkSize r L + 1) (Nat.succ_le_of_lt ht)
      rw [Nat.succ_mul] at h1
      omega,
    applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega),
    runOps_parseOps_parseBase A hx (Or.inr (by omega)), List.getD_eq_default _ _ (by omega)]

/-- After the first program the control qubit of every copy holds `false`. -/
theorem preState_control (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {t : ℕ}
    (_ht : t < 2 * sampleCount L) :
    preState r L A (instanceCode n w o M) (copyBase L A + t * (walkSize r L + 1)) = false := by
  have hcb : L + A + 1 ≤ copyBase L A := by simp only [copyBase]; omega
  rw [preState_of_not_walk A hr _ fun t' _ j hj => by
      rcases Nat.lt_or_ge t' t with h | h
      · have h1 := Nat.mul_le_mul_right (walkSize r L + 1) (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at h1
        omega
      · have h1 := Nat.mul_le_mul_right (walkSize r L + 1) h
        omega,
    applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega),
    runOps_parseOps_parseBase A hx (Or.inr (by omega)), List.getD_eq_default _ _ (by omega)]

/-- After the first program the walk register of every copy holds the zigzag walk: its wire
`j` holds `true` exactly when `j % r` is the vertex `zigzagVertex (j / r)` of the place `j / r`. -/
theorem preState_walk (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {t : ℕ}
    (ht : t < 2 * sampleCount L) {j : ℕ} (hj : j < walkSize r L) :
    preState r L A (instanceCode n w o M) (copyBase L A + t * (walkSize r L + 1) + 1 + j) =
      decide (j % r = zigzagVertex (j / r)) := by
  have hcb : L + A + 1 ≤ copyBase L A := by simp only [copyBase]; omega
  have hval : applyOp [oneWire L A] (runOps (parseOps L (parseBase L A))
      fun i => (instanceCode n w o M).getD i false)
        (copyBase L A + t * (walkSize r L + 1) + 1 + j) = false := by
    rw [applyOp_of_notMem _ (by simp only [oneWire, List.mem_singleton]; omega),
      runOps_parseOps_parseBase A hx (Or.inr (by omega)), List.getD_eq_default _ _ (by omega)]
  rw [preState_eq hr, hval]
  by_cases h : j % r = zigzagVertex (j / r)
  · rw [if_pos ⟨t, ht, j, hj, rfl, h⟩, decide_eq_true h]
    rfl
  · rw [if_neg, decide_eq_false h]
    rintro ⟨t', -, j', hj', e, h'⟩
    have htt : t' = t := by
      rcases Nat.lt_trichotomy t' t with h1 | h1 | h1
      · have h2 := Nat.mul_le_mul_right (walkSize r L + 1) (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at h2
        omega
      · exact h1
      · have h2 := Nat.mul_le_mul_right (walkSize r L + 1) (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at h2
        omega
    subst htt
    have hjj : j' = j := by omega
    subst hjj
    exact h h'

/-- The region of the flags of the parser lies in the region of the parser. -/
theorem parseBase_add_tokSize_add_flagSize (L A : ℕ) :
    parseBase L A + tokSize L + flagSize L = copyBase L A := by
  simp only [parseBase, copyBase, parseSize]
  omega

/-- After the first program the letter flag of `j < L`, `a < 2 * L` and `b` tells whether the
word has a letter at the place `j` and this letter is the generator `a` with the sign `b`. -/
theorem preState_letterFlag (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {j a : ℕ}
    (hj : j < L) (ha : a < 2 * L) (b : Bool) :
    preState r L A (instanceCode n w o M) (letterFlag L (parseBase L A + tokSize L) j a b) =
      decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b) := by
  have h1 := letterFlag_mem (parseBase L A + tokSize L) hj ha b
  have h2 := parseBase_add_tokSize_add_flagSize L A
  rw [preState_of_lt_copyBase A hr hx (by omega) (by omega)]
  exact (runOps_parseOps hx (base := parseBase L A) (by simp only [parseBase]; omega)
    (fun _ _ => rfl) (fun i h1 _ => List.getD_eq_default _ _ (by
      simp only [parseBase] at h1
      omega))).2.1 j hj a ha b

/-- After the first program the crossing flag of `c < L`, `b` and `q` tells whether the word has
a letter at the place `c` with the sign `b` and the directions of the orientation at the ends
`0` and `1` of its crossing agree, for `q = true`, or differ, for `q = false`. -/
theorem preState_crossFlag (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) {c : ℕ}
    (hc : c < L) (b q : Bool) :
    preState r L A (instanceCode n w o M) (crossFlag L (parseBase L A + tokSize L) c b q) =
      decide (∃ h : c < w.length,
        (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q) := by
  have h1 := crossFlag_mem (parseBase L A + tokSize L) hc b q
  have h2 := parseBase_add_tokSize_add_flagSize L A
  rw [preState_of_lt_copyBase A hr hx (by omega) (by omega)]
  exact (runOps_parseOps hx (base := parseBase L A) (by simp only [parseBase]; omega)
    (fun _ _ => rfl) (fun i h1 _ => List.getD_eq_default _ _ (by
      simp only [parseBase] at h1
      omega))).2.2.1 c hc b q

/-- After the first program the parity flag tells whether the half of the number of strands is
even. -/
theorem preState_parityFlag (hr : 3 ≤ r) (hx : (instanceCode n w o M).length = L) :
    preState r L A (instanceCode n w o M) (parityFlag L (parseBase L A + tokSize L)) =
      decide (n % 2 = 0) := by
  have h1 := parityFlag_mem L (parseBase L A + tokSize L)
  have h2 := parseBase_add_tokSize_add_flagSize L A
  rw [preState_of_lt_copyBase A hr hx (by omega) (by omega)]
  exact (runOps_parseOps hx (base := parseBase L A) (by simp only [parseBase]; omega)
    (fun _ _ => rfl) (fun i h1 _ => List.getD_eq_default _ _ (by
      simp only [parseBase] at h1
      omega))).2.2.2

/-- The controlled negations of the first program: at most three wires, distinct, before the
program that writes the answer. -/
theorem forall_mem_preOps (hr : 3 ≤ r) (hL : 2 ≤ L) :
    ∀ op ∈ preOps r L A, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < fmtBase r L A := by
  have hcb : L + A + 1 + parseSize L = copyBase L A := rfl
  have hfb : copyBase L A + 2 * sampleCount L * (walkSize r L + 1) = fmtBase r L A := rfl
  intro op hop
  rw [preOps, List.mem_append, List.mem_cons] at hop
  rcases hop with hop | rfl | hop
  · obtain ⟨h1, h2, h3, h4, -⟩ := forall_mem_parseOps hL (base := parseBase L A)
      (n := fmtBase r L A) (by simp only [parseBase]; omega)
      (by simp only [parseBase]; omega) op hop
    exact ⟨h1, h2, h3, h4⟩
  · refine ⟨by simp, by simp, List.nodup_singleton _, fun i hi => ?_⟩
    rw [List.mem_singleton] at hi
    simp only [oneWire] at hi
    omega
  · obtain ⟨t, ht, hop⟩ := List.mem_flatMap.1 hop
    obtain ⟨u, hu, hop⟩ := List.mem_flatMap.1 hop
    rw [List.mem_range] at ht hu
    have h1 := Nat.mul_le_mul_right (walkSize r L + 1) (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at h1
    have hur : u * r ≤ L * r := Nat.mul_le_mul_right r (by omega)
    have e1 : 2 * u * r = 2 * (u * r) := by ring
    have e2 : (2 * u + 1) * r = 2 * (u * r) + r := by ring
    have e3 : walkSize r L = 2 * (L * r) + 2 * r := by simp only [walkSize]; ring
    rcases List.mem_pair.1 hop with rfl | rfl
    · refine ⟨by simp, by simp, List.nodup_singleton _, fun i hi => ?_⟩
      rw [List.mem_singleton] at hi
      omega
    · refine ⟨by simp, by simp, List.nodup_singleton _, fun i hi => ?_⟩
      rw [List.mem_singleton] at hi
      omega

/-- The instructions of the Hadamard tests: gates of index 5, 6, 7 on valid wires of the walk
register, controlled by wires before the copies. -/
theorem forall_mem_instrs (_hr : 3 ≤ r) (t : ℕ) :
    ∀ x ∈ instrs r L A t, (x.1 = 5 ∨ x.1 = 6 ∨ x.1 = 7) ∧
      IsValid (innerGate r x.1).1 (walkSize r L) x.2.2 ∧ x.2.1 < copyBase L A := by
  have hcb := parseBase_add_tokSize_add_flagSize L A
  have h5 : (innerGate r 5).1 = 0 := by
    unfold innerGate
    rw [if_neg (by decide), if_neg (by decide)]
    rfl
  have h6 : (innerGate r 6).1 = 3 * r := by
    unfold innerGate
    rw [if_pos rfl]
  have h7 : (innerGate r 7).1 = 3 * r := by
    unfold innerGate
    rw [if_neg (by decide), if_pos rfl]
  have hnil : IsValid (innerGate r 5).1 (walkSize r L) [] := by
    rw [h5]
    exact ⟨rfl, List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
  have htri : ∀ a < 2 * L, IsValid (3 * r) (walkSize r L) (tripleList r a) := fun a ha =>
    isValid_tripleList (N := 2 * L + 1) (by omega)
  intro x hx
  simp only [instrs, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simp only [pathInstrs, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    obtain ⟨j, hj, a, ha, rfl | rfl⟩ := hx
    · refine ⟨Or.inr (Or.inl rfl), ?_, ?_⟩
      · rw [h6]
        exact htri a ha
      · have := (letterFlag_mem (parseBase L A + tokSize L) hj ha true).2
        change letterFlag L (parseBase L A + tokSize L) j a true < copyBase L A
        omega
    · refine ⟨Or.inr (Or.inr rfl), ?_, ?_⟩
      · rw [h7]
        exact htri a ha
      · have := (letterFlag_mem (parseBase L A + tokSize L) hj ha false).2
        change letterFlag L (parseBase L A + tokSize L) j a false < copyBase L A
        omega
  · simp only [phaseInstrs, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_replicate] at hx
    rcases hx with ⟨c, hc, b, -, q, -, -, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨Or.inl rfl, hnil, ?_⟩
      have := (crossFlag_mem (parseBase L A + tokSize L) hc b q).2
      change crossFlag L (parseBase L A + tokSize L) c b q < copyBase L A
      omega
    · refine ⟨Or.inl rfl, hnil, ?_⟩
      have := (parityFlag_mem L (parseBase L A + tokSize L)).2
      change parityFlag L (parseBase L A + tokSize L) < copyBase L A
      omega
  · split_ifs at hx with hs
    · simp only [imagInstrs, List.mem_replicate] at hx
      obtain ⟨-, rfl⟩ := hx
      refine ⟨Or.inl rfl, hnil, ?_⟩
      change oneWire L A < copyBase L A
      simp only [oneWire, copyBase]
      omega
    · exact absurd hx List.not_mem_nil

end

end JonesApproximation
