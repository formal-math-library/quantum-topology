import Canon.Lemmas.Quantum.Wire.StraightLine
import Canon.JonesApproximation

/-!
# A reversible program that reads a unary code

The instances of the approximation problems for the Jones polynomial are unary codes of lists of
natural numbers (`JonesApproximation.wordCode.unaryCode`). A circuit that solves such a problem
first has to find the numbers. This file gives a reversible program, made of controlled
negations into fresh wires, that turns the unary code of a list `l`, held by the first `L` wires,
into a table: the wire `(τ, a)` of the table holds `true` exactly when the number of index `τ` of
`l` is `a`.

The program follows the automaton that reads the code bit by bit. Its state after `t` bits is
the pair of the number of complete numbers and the number of units of the current number
(`JonesApproximation.tokState`). For every time `t` a grid of wires holds the state in one-hot
form (`JonesApproximation.stateWire`); a bit `true` moves the state one column to the right, a
bit `false` moves it to the first column of the next row. The wire `(τ, a)` of the table
(`JonesApproximation.tokWire`) collects the states `(τ, a)` at the times at which the bit read
is `false`.

## Main declarations

* `JonesApproximation.tokAssign`, `JonesApproximation.tokOps`: the assignments and the program
  of the tokenizer, built from `List.range`, `List.flatMap`, `List.map`, sums and products.
* `JonesApproximation.runOps_tokOps`: the program leaves the table of the list on the wires
  `tokWire` and changes no wire outside its own `tokSize L` wires.
* `JonesApproximation.tokOps_valid`, `JonesApproximation.tokOps_getLast`: its controlled
  negations are valid members of a program on wires and negate its own wires only.
* `JonesApproximation.pairwise_tokAssign`, `JonesApproximation.tokAssign_ctl`,
  `JonesApproximation.le_of_mem_tokAssign`: the targets of the assignments increase, the control
  wires are less than the targets, and the targets are wires of the tokenizer.
-/

namespace JonesApproximation

open Quantum.Wire

/-- The number of wires of one time step of the tokenizer for inputs of length `L`: a grid of
`L + 2` rows and `L + 1` columns of state wires, and one wire for the negation of the input
bit. -/
def tokStride (L : ℕ) : ℕ :=
  (L + 2) * (L + 1) + 1

/-- The state wire of the tokenizer at the time `t`, row `τ`, column `a`: it holds `true` when,
after `t` bits of the input, `τ` numbers are complete and the current number has `a` units. -/
def stateWire (L base t τ a : ℕ) : ℕ :=
  base + t * tokStride L + τ * (L + 1) + a

/-- The wire of the tokenizer that holds the negation of the bit `t` of the input. -/
def negWire (L base t : ℕ) : ℕ :=
  base + t * tokStride L + (L + 2) * (L + 1)

/-- The wire of the token table at the row `τ`, column `a`: it holds `true` when the number of
index `τ` of the list is `a`. -/
def tokWire (L base τ a : ℕ) : ℕ :=
  base + (L + 1) * tokStride L + τ * (L + 1) + a

/-- The number of wires of the tokenizer for inputs of length `L`. -/
def tokSize (L : ℕ) : ℕ :=
  (L + 1) * tokStride L + (L + 1) * (L + 1)

/-- The assignments of one grid of state wires, the grid that starts at the wire `c`: in each
row `τ`, the wire of the column `a + 1` receives the terms `succ τ a`, and then the first wire of
the next row receives the terms `reset τ`. -/
def gridAssign (L c : ℕ) (succ : ℕ → ℕ → List (List ℕ)) (reset : ℕ → List (List ℕ)) :
    List (ℕ × List (List ℕ)) :=
  (List.range (L + 1)).flatMap fun τ =>
    ((List.range L).map fun a => (c + τ * (L + 1) + (a + 1), succ τ a)) ++
      [(c + (τ + 1) * (L + 1), reset τ)]

/-- The assignments of the tokenizer at the time `t + 1`: the negation of the bit `t`, then the
state wires of the time `t + 1` from those of the time `t`. A bit `true` moves the state one
column to the right; a bit `false` moves it to the first column of the next row. -/
def tokStep (L base t : ℕ) : List (ℕ × List (List ℕ)) :=
  (negWire L base t, [[t], []]) :: (stateWire L base (t + 1) 0 0, []) ::
    gridAssign L (base + (t + 1) * tokStride L) (fun τ a => [[t, stateWire L base t τ a]])
      fun τ => (List.range (L + 1)).map fun a => [negWire L base t, stateWire L base t τ a]

/-- The assignments of the tokenizer for inputs of length `L` on the wires `0, …, L - 1`, with
its own wires from `base` on: the state wires of the time `0`, the steps, and the token table,
whose wire `(τ, a)` collects the states `(τ, a)` at the times at which the input bit is
`false`. -/
def tokAssign (L base : ℕ) : List (ℕ × List (List ℕ)) :=
  ((base, [[]]) :: gridAssign L base (fun _ _ => []) fun _ => []) ++
    (List.range L).flatMap (tokStep L base) ++
    (List.range (L + 1)).flatMap fun τ => (List.range (L + 1)).map fun a =>
      (tokWire L base τ a,
        (List.range L).map fun t => [negWire L base t, stateWire L base t τ a])

/-- The program of the tokenizer: the controlled negations of its assignments. -/
def tokOps (L base : ℕ) : List (List ℕ) :=
  (tokAssign L base).flatMap assignOps

/-- The targets of a grid of assignments increase. -/
theorem pairwise_gridAssign (L c : ℕ) (succ : ℕ → ℕ → List (List ℕ))
    (reset : ℕ → List (List ℕ)) :
    (gridAssign L c succ reset).Pairwise fun a b => a.1 < b.1 := by
  refine pairwise_flatMap_range (fun τ => c + τ * (L + 1) + 1) (fun τ => ?_) (fun τ _ => ?_)
    (fun τ _ a ha => ?_)
  · simp only [Nat.succ_mul]
    omega
  · rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => by simpa using h
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton] at hb
      rw [hb]
      have := List.mem_range.1 hi
      simp only [Nat.succ_mul]
      omega
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hi
      simp only [Nat.succ_mul]
      omega
    · rw [List.mem_singleton] at ha
      rw [ha]
      simp only [Nat.succ_mul]
      omega

/-- The targets of a grid of assignments lie after the first wire of the grid, among the wires
of the grid. -/
theorem lt_of_mem_gridAssign {L c : ℕ} {succ : ℕ → ℕ → List (List ℕ)}
    {reset : ℕ → List (List ℕ)} {a : ℕ × List (List ℕ)} (ha : a ∈ gridAssign L c succ reset) :
    c < a.1 ∧ a.1 < c + (L + 2) * (L + 1) := by
  obtain ⟨τ, hτ, ha⟩ := List.mem_flatMap.1 ha
  have hτ' := List.mem_range.1 hτ
  have h1 : τ * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (L + 2) * (L + 1) = L * (L + 1) + (L + 1) + (L + 1) := by ring
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    simp only
    omega
  · rw [List.mem_singleton] at ha
    rw [ha]
    simp only [Nat.succ_mul]
    omega

/-- The targets of a step of the tokenizer lie between the wire of the negated bit of the step
and that of the next step. -/
theorem le_of_mem_tokStep {L base t : ℕ} {a : ℕ × List (List ℕ)} (ha : a ∈ tokStep L base t) :
    negWire L base t ≤ a.1 ∧ a.1 < negWire L base (t + 1) := by
  have hS : (t + 1) * tokStride L = t * tokStride L + tokStride L := Nat.succ_mul _ _
  have hS' : (t + 1 + 1) * tokStride L = (t + 1) * tokStride L + tokStride L := Nat.succ_mul _ _
  have hP : tokStride L = (L + 2) * (L + 1) + 1 := rfl
  have hpos : 0 < (L + 2) * (L + 1) := Nat.mul_pos (by omega) (by omega)
  unfold negWire
  rcases List.mem_cons.1 ha with rfl | ha
  · simp only [negWire]
    omega
  rcases List.mem_cons.1 ha with rfl | ha
  · simp only [stateWire, Nat.zero_mul]
    omega
  · have := lt_of_mem_gridAssign ha
    omega

/-- The targets of a step of the tokenizer increase. -/
theorem pairwise_tokStep (L base t : ℕ) :
    (tokStep L base t).Pairwise fun a b => a.1 < b.1 := by
  have hS : (t + 1) * tokStride L = t * tokStride L + tokStride L := Nat.succ_mul _ _
  have hP : tokStride L = (L + 2) * (L + 1) + 1 := rfl
  unfold tokStep
  rw [List.pairwise_cons, List.pairwise_cons]
  refine ⟨fun a ha => ?_, fun a ha => ?_, pairwise_gridAssign _ _ _ _⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · simp only [negWire, stateWire]
      omega
    · have := lt_of_mem_gridAssign ha
      simp only [negWire]
      omega
  · have := lt_of_mem_gridAssign ha
    simp only [stateWire]
    omega

/-- The assignments of the token table have increasing targets, which are the wires of the
table. -/
theorem pairwise_tokTable (L base : ℕ) (T : ℕ → ℕ → List (List ℕ)) :
    ((List.range (L + 1)).flatMap fun τ => (List.range (L + 1)).map fun a =>
      (tokWire L base τ a, T τ a)).Pairwise fun a b => a.1 < b.1 := by
  refine pairwise_flatMap_range (fun τ => base + (L + 1) * tokStride L + τ * (L + 1))
    (fun τ => ?_) (fun τ _ => ?_) (fun τ _ a ha => ?_)
  · simp only [Nat.succ_mul]
    omega
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by simpa [tokWire] using h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    simp only [tokWire, Nat.succ_mul]
    omega

/-- The targets of the assignments of the token table are wires of the table. -/
theorem le_of_mem_tokTable {L base : ℕ} {T : ℕ → ℕ → List (List ℕ)} {a : ℕ × List (List ℕ)}
    (ha : a ∈ (List.range (L + 1)).flatMap fun τ => (List.range (L + 1)).map fun a =>
      (tokWire L base τ a, T τ a)) :
    base + (L + 1) * tokStride L ≤ a.1 ∧ a.1 < base + tokSize L := by
  obtain ⟨τ, hτ, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  have hτ' := List.mem_range.1 hτ
  have hi' := List.mem_range.1 hi
  have h1 : τ * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (L + 1) * (L + 1) = L * (L + 1) + (L + 1) := by ring
  simp only [tokWire, tokSize]
  omega

/-- The targets of the assignments of the tokenizer increase. -/
theorem pairwise_tokAssign (L base : ℕ) :
    (tokAssign L base).Pairwise fun a b => a.1 < b.1 := by
  have hP : tokStride L = (L + 2) * (L + 1) + 1 := rfl
  have hL : (L + 1) * tokStride L = L * tokStride L + tokStride L := Nat.succ_mul _ _
  have hpos : 0 < (L + 2) * (L + 1) := Nat.mul_pos (by omega) (by omega)
  have hstep : ∀ t < L, ∀ a ∈ tokStep L base t,
      base + (L + 2) * (L + 1) ≤ a.1 ∧ a.1 < base + (L + 1) * tokStride L := by
    intro t ht a ha
    have h1 := le_of_mem_tokStep ha
    have h2 : (t + 1) * tokStride L ≤ L * tokStride L := Nat.mul_le_mul_right _ ht
    have h3 : 0 ≤ t * tokStride L := Nat.zero_le _
    simp only [negWire] at h1
    omega
  unfold tokAssign
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, pairwise_tokTable L base _, ?_⟩
  · rw [List.pairwise_cons]
    exact ⟨fun a ha => (lt_of_mem_gridAssign ha).1, pairwise_gridAssign _ _ _ _⟩
  · refine pairwise_flatMap_range (negWire L base) (fun t => ?_)
      (fun t _ => pairwise_tokStep L base t) (fun t _ a ha => le_of_mem_tokStep ha)
    simp only [negWire, Nat.succ_mul]
    omega
  · intro a ha b hb
    obtain ⟨t, ht, hb⟩ := List.mem_flatMap.1 hb
    have h1 := (hstep t (List.mem_range.1 ht) b hb).1
    rcases List.mem_cons.1 ha with rfl | ha
    · simp only
      omega
    · have := (lt_of_mem_gridAssign ha).2
      omega
  · intro a ha b hb
    have h2 := (le_of_mem_tokTable hb).1
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp only
        omega
      · have := (lt_of_mem_gridAssign ha).2
        omega
    · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
      have := (hstep t (List.mem_range.1 ht) a ha).2
      omega

/-- The targets of the assignments of the tokenizer are wires of the tokenizer. -/
theorem le_of_mem_tokAssign {L base : ℕ} {a : ℕ × List (List ℕ)} (ha : a ∈ tokAssign L base) :
    base ≤ a.1 ∧ a.1 < base + tokSize L := by
  have hP : tokStride L = (L + 2) * (L + 1) + 1 := rfl
  have hL : (L + 1) * tokStride L = L * tokStride L + tokStride L := Nat.succ_mul _ _
  have hsize : tokSize L = (L + 1) * tokStride L + (L + 1) * (L + 1) := rfl
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp only
        omega
      · have := lt_of_mem_gridAssign ha
        omega
    · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
      have h1 := le_of_mem_tokStep ha
      have h2 : (t + 1) * tokStride L ≤ L * tokStride L :=
        Nat.mul_le_mul_right _ (List.mem_range.1 ht)
      simp only [negWire] at h1
      omega
  · have := le_of_mem_tokTable ha
    omega

/-- A property of the assignments of a grid follows from the property for the assignments of the
columns `a + 1` and for those of the first wires of the next rows. -/
theorem forall_mem_gridAssign {L c : ℕ} {succ : ℕ → ℕ → List (List ℕ)}
    {reset : ℕ → List (List ℕ)} {Q : ℕ × List (List ℕ) → Prop}
    (hs : ∀ τ ≤ L, ∀ a < L, Q (c + τ * (L + 1) + (a + 1), succ τ a))
    (hr : ∀ τ ≤ L, Q (c + (τ + 1) * (L + 1), reset τ)) :
    ∀ x ∈ gridAssign L c succ reset, Q x := by
  intro x hx
  obtain ⟨τ, hτ, hx⟩ := List.mem_flatMap.1 hx
  have hτ' := Nat.lt_succ_iff.1 (List.mem_range.1 hτ)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hs τ hτ' i (List.mem_range.1 hi)
  · rw [List.mem_singleton] at hx
    rw [hx]
    exact hr τ hτ'

/-- The assignment of the column `a + 1` of the row `τ` belongs to the grid. -/
theorem mem_gridAssign_succ {L c : ℕ} (succ : ℕ → ℕ → List (List ℕ))
    (reset : ℕ → List (List ℕ)) {τ a : ℕ} (hτ : τ ≤ L) (ha : a < L) :
    (c + τ * (L + 1) + (a + 1), succ τ a) ∈ gridAssign L c succ reset :=
  List.mem_flatMap.2 ⟨τ, List.mem_range.2 (Nat.lt_succ_of_le hτ),
    List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)⟩

/-- The assignment of the first wire of the row `τ + 1` belongs to the grid. -/
theorem mem_gridAssign_reset {L c : ℕ} (succ : ℕ → ℕ → List (List ℕ))
    (reset : ℕ → List (List ℕ)) {τ : ℕ} (hτ : τ ≤ L) :
    (c + (τ + 1) * (L + 1), reset τ) ∈ gridAssign L c succ reset :=
  List.mem_flatMap.2 ⟨τ, List.mem_range.2 (Nat.lt_succ_of_le hτ),
    List.mem_append_right _ (List.mem_singleton.2 rfl)⟩

/-- Every term of every assignment of the tokenizer has at most two control wires, which are
distinct and less than the target, when the wires of the tokenizer come after the input. -/
theorem tokAssign_ctl {L base : ℕ} (hbase : L ≤ base) :
    ∀ a ∈ tokAssign L base, ∀ ctl ∈ a.2, ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1 := by
  have hP : tokStride L = (L + 2) * (L + 1) + 1 := rfl
  have hP' : (L + 2) * (L + 1) = L * (L + 1) + (L + 1) + (L + 1) := by ring
  have hrow : ∀ τ ≤ L, τ * (L + 1) ≤ L * (L + 1) := fun τ hτ => Nat.mul_le_mul_right _ hτ
  -- a pair made of the negated bit and a state wire of the same time
  have hpair : ∀ t τ a c, τ ≤ L → a ≤ L → base + (t + 1) * tokStride L ≤ c →
      [negWire L base t, stateWire L base t τ a].length ≤ 2 ∧
        [negWire L base t, stateWire L base t τ a].Nodup ∧
          ∀ i ∈ [negWire L base t, stateWire L base t τ a], i < c := by
    intro t τ a c hτ ha hc
    have hS : (t + 1) * tokStride L = t * tokStride L + tokStride L := Nat.succ_mul _ _
    have := hrow τ hτ
    refine ⟨le_rfl, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      simp only [negWire, stateWire]
      omega
    · intro i hi
      rcases List.mem_pair.1 hi with rfl | rfl
      · simp only [negWire]
        omega
      · simp only [stateWire]
        omega
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_cons.1 ha with rfl | ha
      · intro ctl hctl
        rw [List.mem_singleton] at hctl
        subst hctl
        simp
      · exact forall_mem_gridAssign (Q := fun a => ∀ ctl ∈ a.2,
          ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1)
          (fun τ _ a _ ctl hctl => absurd hctl List.not_mem_nil)
          (fun τ _ ctl hctl => absurd hctl List.not_mem_nil) a ha
    · obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
      have ht' := List.mem_range.1 ht
      have hS : (t + 1) * tokStride L = t * tokStride L + tokStride L := Nat.succ_mul _ _
      rcases List.mem_cons.1 ha with rfl | ha
      · intro ctl hctl
        rcases List.mem_pair.1 hctl with rfl | rfl
        · refine ⟨by simp, List.nodup_singleton _, fun i hi => ?_⟩
          rw [List.mem_singleton] at hi
          simp only [negWire]
          omega
        · simp
      rcases List.mem_cons.1 ha with rfl | ha
      · exact fun ctl hctl => absurd hctl List.not_mem_nil
      · refine forall_mem_gridAssign (Q := fun a => ∀ ctl ∈ a.2,
          ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1) ?_ ?_ a ha
        · intro τ hτ a ha ctl hctl
          rw [List.mem_singleton] at hctl
          subst hctl
          have := hrow τ hτ
          refine ⟨le_rfl, ?_, fun i hi => ?_⟩
          · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
            rw [List.mem_singleton]
            simp only [stateWire]
            omega
          · rcases List.mem_pair.1 hi with rfl | rfl
            · simp only
              omega
            · simp only [stateWire]
              omega
        · intro τ hτ ctl hctl
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hctl
          exact hpair t τ a' _ hτ (Nat.lt_succ_iff.1 (List.mem_range.1 ha')) (by omega)
  · obtain ⟨τ, hτ, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    intro ctl hctl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hctl
    have ht' := List.mem_range.1 ht
    have h1 : (t + 1) * tokStride L ≤ (L + 1) * tokStride L :=
      Nat.mul_le_mul_right _ (by omega)
    exact hpair t τ a' _ (Nat.lt_succ_iff.1 (List.mem_range.1 hτ))
      (Nat.lt_succ_iff.1 (List.mem_range.1 ha')) (by simp only [tokWire]; omega)

/-! ### The states of the tokenizer -/

/-- The state of the tokenizer after `t` bits of the input `s`: the number of bits `false` among
them, and the number of bits `true` after the last of these. -/
def tokState (s : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    if s t then ((tokState s t).1, (tokState s t).2 + 1) else ((tokState s t).1 + 1, 0)

/-- The state after a bit `true`. -/
theorem tokState_succ_of_true {s : ℕ → Bool} {t : ℕ} (h : s t = true) :
    tokState s (t + 1) = ((tokState s t).1, (tokState s t).2 + 1) := by
  rw [tokState, if_pos h]

/-- The state after a bit `false`. -/
theorem tokState_succ_of_false {s : ℕ → Bool} {t : ℕ} (h : s t = false) :
    tokState s (t + 1) = ((tokState s t).1 + 1, 0) := by
  rw [tokState, if_neg (by simp [h])]

/-- The second component of the state after `t` bits is at most `t`. -/
theorem tokState_snd_le (s : ℕ → Bool) (t : ℕ) : (tokState s t).2 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [tokState]
    split_ifs
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

/-- The first component of the state does not decrease. -/
theorem tokState_fst_mono (s : ℕ → Bool) {t t' : ℕ} (h : t ≤ t') :
    (tokState s t).1 ≤ (tokState s t').1 := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [tokState]
    split_ifs
    · exact ih
    · exact ih.trans (Nat.le_succ _)

/-- The first component of the state increases across a bit `false`. -/
theorem tokState_fst_lt {s : ℕ → Bool} {t t' : ℕ} (hs : s t = false) (h : t < t') :
    (tokState s t).1 < (tokState s t').1 := by
  have h1 := tokState_fst_mono s (Nat.succ_le_of_lt h)
  rw [tokState_succ_of_false hs] at h1
  exact h1

/-! ### The values of the wires -/

/-- The assignments of a step belong to the tokenizer. -/
theorem mem_tokAssign_of_mem_tokStep {L base t : ℕ} (ht : t < L) {a : ℕ × List (List ℕ)}
    (ha : a ∈ tokStep L base t) : a ∈ tokAssign L base :=
  List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, ha⟩))

/-- On values of the wires that solve the assignments of the tokenizer, the wire of the negated
bit `t` holds the negation of the bit `t`. -/
theorem negWire_of_solution {L base : ℕ} {s' : ℕ → Bool}
    (hval : ∀ a ∈ tokAssign L base, s' a.1 = termsVal a.2 s') {t : ℕ} (ht : t < L) :
    s' (negWire L base t) = !s' t := by
  have h := hval _ (mem_tokAssign_of_mem_tokStep ht List.mem_cons_self)
  simpa using h

/-- On values of the wires that solve the assignments of the tokenizer, the state wire
`(t, τ, a)` tells whether the state after `t` bits is `(τ, a)`. -/
theorem stateWire_of_solution {L base : ℕ} {s' : ℕ → Bool}
    (hval : ∀ a ∈ tokAssign L base, s' a.1 = termsVal a.2 s') {t : ℕ} (ht : t ≤ L) :
    ∀ τ ≤ L, ∀ a ≤ L, s' (stateWire L base t τ a) = decide (tokState s' t = (τ, a)) := by
  induction t with
  | zero =>
    have hgrid : ∀ a ∈ gridAssign L base (fun _ _ => []) fun _ => [], s' a.1 = termsVal a.2 s' :=
      fun a ha => hval a (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ ha)))
    intro τ hτ a ha
    rcases a with _ | a
    · rcases τ with _ | τ
      · have h0 := hval (base, [[]]) (List.mem_append_left _ (List.mem_append_left _
          List.mem_cons_self))
        simpa [stateWire, tokState] using h0
      · have h0 := hgrid _ (mem_gridAssign_reset (c := base) (fun _ _ => []) (fun _ => [])
          (τ := τ) (by omega))
        simpa [stateWire, tokState] using h0
    · have h0 := hgrid _ (mem_gridAssign_succ (c := base) (fun _ _ => []) (fun _ => [])
        (τ := τ) (a := a) hτ (by omega))
      simpa [stateWire, tokState] using h0
  | succ t ih =>
    have ht' : t < L := ht
    have ih := ih (Nat.le_of_lt ht')
    have hneg := negWire_of_solution hval ht'
    have hgrid : ∀ a ∈ gridAssign L (base + (t + 1) * tokStride L)
        (fun τ a => [[t, stateWire L base t τ a]])
        (fun τ => (List.range (L + 1)).map fun a => [negWire L base t, stateWire L base t τ a]),
        s' a.1 = termsVal a.2 s' :=
      fun a ha => hval a (mem_tokAssign_of_mem_tokStep ht'
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    intro τ hτ a ha
    rcases a with _ | a
    · rcases τ with _ | τ
      · -- the first wire of the grid is never set
        have h0 := hval _ (mem_tokAssign_of_mem_tokStep ht'
          (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [h0, termsVal_nil]
        symm
        rw [decide_eq_false_iff_not, tokState]
        split_ifs <;> simp
      · -- the first wire of a row: the state moves there on a bit `false`
        have h0 := hgrid _ (mem_gridAssign_reset _ _ (τ := τ) (by omega))
        have hwire : stateWire L base (t + 1) (τ + 1) 0 =
            base + (t + 1) * tokStride L + (τ + 1) * (L + 1) := rfl
        rw [hwire, h0, termsVal_map_range (L + 1) _ s'
          (fun a' => s' t = false ∧ tokState s' t = (τ, a'))]
        · rw [decide_eq_decide]
          cases hst : s' t
          · rw [tokState_succ_of_false hst]
            constructor
            · rintro ⟨a', -, -, h2⟩
              rw [h2]
            · intro h2
              have h3 : (tokState s' t).1 = τ := by
                have := congrArg Prod.fst h2
                simp only at this
                omega
              exact ⟨(tokState s' t).2, Nat.lt_succ_of_le ((tokState_snd_le s' t).trans
                (Nat.le_of_lt ht')), rfl, Prod.ext h3 rfl⟩
          · rw [tokState_succ_of_true hst]
            constructor
            · rintro ⟨a', -, h1, -⟩
              exact absurd h1 (by simp)
            · intro h2
              have := congrArg Prod.snd h2
              simp at this
        · intro a' ha'
          rw [List.all_cons, List.all_cons, List.all_nil, Bool.and_true, hneg,
            ih τ (by omega) a' (Nat.lt_succ_iff.1 ha')]
          cases s' t <;> simp
        · rintro i - j - ⟨-, hi⟩ ⟨-, hj⟩
          have := hi.symm.trans hj
          simpa using this
    · -- a later wire of a row: the state moves there on a bit `true`
      have h0 := hgrid _ (mem_gridAssign_succ _ _ (τ := τ) (a := a) hτ (by omega))
      have hwire : stateWire L base (t + 1) τ (a + 1) =
          base + (t + 1) * tokStride L + τ * (L + 1) + (a + 1) := rfl
      rw [hwire, h0, termsVal_cons, termsVal_nil, Bool.xor_false, List.all_cons, List.all_cons,
        List.all_nil, Bool.and_true, ih τ hτ a (by omega)]
      cases hst : s' t
      · rw [tokState_succ_of_false hst, Bool.false_and]
        symm
        rw [decide_eq_false_iff_not]
        intro h2
        have := congrArg Prod.snd h2
        simp at this
      · rw [tokState_succ_of_true hst, Bool.true_and, decide_eq_decide]
        constructor
        · intro h2
          rw [h2]
        · intro h2
          have h3 := congrArg Prod.fst h2
          have h4 := congrArg Prod.snd h2
          simp only at h3 h4
          exact Prod.ext h3 (by simp only; omega)

/-- On values of the wires that solve the assignments of the tokenizer, the wire `(τ, a)` of the
token table tells whether some bit `false` of the input is read in the state `(τ, a)`. -/
theorem tokWire_of_solution {L base : ℕ} {s' : ℕ → Bool}
    (hval : ∀ a ∈ tokAssign L base, s' a.1 = termsVal a.2 s') {τ a : ℕ} (hτ : τ ≤ L)
    (ha : a ≤ L) :
    s' (tokWire L base τ a) = decide (∃ t < L, s' t = false ∧ tokState s' t = (τ, a)) := by
  have hmem : (tokWire L base τ a,
      (List.range L).map fun t => [negWire L base t, stateWire L base t τ a]) ∈
        tokAssign L base :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨τ, List.mem_range.2 (Nat.lt_succ_of_le hτ),
      List.mem_map.2 ⟨a, List.mem_range.2 (Nat.lt_succ_of_le ha), rfl⟩⟩)
  rw [hval _ hmem, termsVal_map_range L _ s' (fun t => s' t = false ∧ tokState s' t = (τ, a))]
  · intro t ht
    rw [List.all_cons, List.all_cons, List.all_nil, Bool.and_true, negWire_of_solution hval ht,
      stateWire_of_solution hval (Nat.le_of_lt ht) τ hτ a ha]
    cases s' t <;> simp
  · rintro i - j - ⟨hi, hi'⟩ ⟨hj, hj'⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := tokState_fst_lt hi h
      rw [hi', hj'] at this
      exact absurd this (lt_irrefl _)
    · have := tokState_fst_lt hj h
      rw [hi', hj'] at this
      exact absurd this (lt_irrefl _)

/-! ### Unary codes -/

/-- The states of the tokenizer while it reads bits `true`. -/
theorem tokState_of_forall_true {s : ℕ → Bool} {k : ℕ} (h : ∀ i < k, s i = true) :
    ∀ t ≤ k, tokState s t = (0, t) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih => rw [tokState_succ_of_true (h t ht), ih (Nat.le_of_succ_le ht)]

/-- The states of the tokenizer after `k` bits `true` and a bit `false` are those for the rest
of the input, with one more complete number. -/
theorem tokState_add {s : ℕ → Bool} {k : ℕ} (h : ∀ i < k, s i = true) (hk : s k = false)
    (t : ℕ) :
    tokState s (k + 1 + t) =
      ((tokState (fun i => s (k + 1 + i)) t).1 + 1, (tokState (fun i => s (k + 1 + i)) t).2) := by
  induction t with
  | zero => rw [Nat.add_zero, tokState_succ_of_false hk, tokState_of_forall_true h k le_rfl]; rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    cases hst : s (k + 1 + t)
    · rw [tokState_succ_of_false hst, ih,
        tokState_succ_of_false (s := fun i => s (k + 1 + i)) hst]
    · rw [tokState_succ_of_true hst, ih,
        tokState_succ_of_true (s := fun i => s (k + 1 + i)) hst]

/-- **The states at the ends of the numbers of a unary code.** If the wires `s` hold the unary
code of a list `l` of natural numbers, then some bit `false` of the code is read in the state
`(τ, a)` exactly when the number of index `τ` of `l` is `a`. -/
theorem exists_tokState_iff (l : List ℕ) (s : ℕ → Bool)
    (hs : ∀ i < (wordCode.unaryCode l).length, s i = (wordCode.unaryCode l).getD i false)
    (τ a : ℕ) :
    (∃ t < (wordCode.unaryCode l).length, s t = false ∧ tokState s t = (τ, a)) ↔
      l[τ]? = some a := by
  induction l generalizing s τ with
  | nil => simp [wordCode.unaryCode]
  | cons k l ih =>
    have hcode : wordCode.unaryCode (k :: l) =
        List.replicate k true ++ false :: wordCode.unaryCode l := by
      simp [wordCode.unaryCode]
    have hlen : (wordCode.unaryCode (k :: l)).length = k + 1 + (wordCode.unaryCode l).length := by
      rw [hcode]
      simp
      omega
    have htrue : ∀ i < k, s i = true := by
      intro i hi
      rw [hs i (by omega), hcode, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hi)]
      simp [hi]
    have hfalse : s k = false := by
      rw [hs k (by omega), hcode, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    have hrest : ∀ i < (wordCode.unaryCode l).length,
        s (k + 1 + i) = (wordCode.unaryCode l).getD i false := by
      intro i hi
      rw [hs (k + 1 + i) (by omega), hcode, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      congr 1
      simp only [List.length_replicate]
      rw [show k + 1 + i - k = i + 1 by omega, List.getElem?_cons_succ]
    have ih' := ih (fun i => s (k + 1 + i)) hrest
    rw [hlen]
    constructor
    · rintro ⟨t, ht, hst, hstate⟩
      rcases Nat.lt_trichotomy t k with h | h | h
      · rw [htrue t h] at hst
        exact absurd hst (by simp)
      · subst h
        rw [tokState_of_forall_true htrue t le_rfl] at hstate
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstate
        rfl
      · obtain ⟨t', rfl⟩ : ∃ t', t = k + 1 + t' := ⟨t - (k + 1), by omega⟩
        rw [tokState_add htrue hfalse] at hstate
        obtain ⟨h1, h2⟩ := Prod.mk.inj hstate
        rcases τ with _ | τ
        · exact absurd h1 (Nat.succ_ne_zero _)
        · rw [List.getElem?_cons_succ]
          exact (ih' τ).1 ⟨t', by omega, hst, Prod.ext (by simpa using h1) h2⟩
    · intro h
      rcases τ with _ | τ
      · rw [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨k, by omega, hfalse, tokState_of_forall_true htrue k le_rfl⟩
      · rw [List.getElem?_cons_succ] at h
        obtain ⟨t', ht', hst, hstate⟩ := (ih' τ).2 h
        refine ⟨k + 1 + t', by omega, hst, ?_⟩
        rw [tokState_add htrue hfalse, hstate]

/-! ### The tokenizer -/

/-- The wires of the token table are wires of the tokenizer. -/
theorem tokWire_lt {L : ℕ} (base : ℕ) {τ a : ℕ} (hτ : τ ≤ L) (ha : a ≤ L) :
    base ≤ tokWire L base τ a ∧ tokWire L base τ a < base + tokSize L := by
  have h1 : τ * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ hτ
  have h2 : (L + 1) * (L + 1) = L * (L + 1) + (L + 1) := by ring
  simp only [tokWire, tokSize]
  omega

/-- The controlled negations of the tokenizer are nonempty lists of at most three distinct wires,
all among the first `n` wires when the wires of the tokenizer are. -/
theorem tokOps_valid {L base n : ℕ} (hbase : L ≤ base) (hn : base + tokSize L ≤ n) :
    ∀ op ∈ tokOps L base, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < n :=
  assignOps_valid (tokAssign_ctl hbase) fun _ ha => lt_of_lt_of_le (le_of_mem_tokAssign ha).2 hn

/-- The controlled negations of the tokenizer negate wires of the tokenizer only. -/
theorem tokOps_getLast {L base : ℕ} :
    ∀ op ∈ tokOps L base, ∀ c ∈ op.getLast?, base ≤ c ∧ c < base + tokSize L := by
  intro op hop c hc
  obtain ⟨a, ha, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨ctl, -, rfl⟩ := List.mem_map.1 hop
  rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
    Option.some.injEq] at hc
  rw [← hc]
  exact le_of_mem_tokAssign ha

/-- **The tokenizer.** Let the first `L` wires hold the unary code, of length `L`, of a list `l`
of natural numbers, and let the wires of the tokenizer, the `tokSize L` wires from `base ≥ L`
on, hold `false`. Then the program of the tokenizer changes no other wire, and it leaves on the
wire `(τ, a)` of the token table, for `τ, a ≤ L`, whether the number of index `τ` of `l` is
`a`. -/
theorem runOps_tokOps {l : List ℕ} {L base : ℕ} (hL : (wordCode.unaryCode l).length = L)
    (hbase : L ≤ base) {s : ℕ → Bool} (hs : ∀ i < L, s i = (wordCode.unaryCode l).getD i false)
    (h0 : ∀ i, base ≤ i → i < base + tokSize L → s i = false) :
    (∀ i, i < base ∨ base + tokSize L ≤ i → runOps (tokOps L base) s i = s i) ∧
      ∀ τ ≤ L, ∀ a ≤ L,
        runOps (tokOps L base) s (tokWire L base τ a) = decide (l[τ]? = some a) := by
  obtain ⟨h1, h2⟩ := runOps_flatMap_assignOps (tokAssign L base) s (pairwise_tokAssign L base)
    (fun a ha ctl hc => (tokAssign_ctl hbase a ha ctl hc).2.2)
    (fun a ha => h0 _ (le_of_mem_tokAssign ha).1 (le_of_mem_tokAssign ha).2)
  have hframe : ∀ i, i < base ∨ base + tokSize L ≤ i → runOps (tokOps L base) s i = s i :=
    fun i hi => h1 i fun a ha => by
      have := le_of_mem_tokAssign ha
      omega
  refine ⟨hframe, fun τ hτ a ha => ?_⟩
  have hs' : ∀ i < (wordCode.unaryCode l).length,
      runOps (tokOps L base) s i = (wordCode.unaryCode l).getD i false := fun i hi => by
    rw [hframe i (Or.inl (by omega)), hs i (by omega)]
  have key := tokWire_of_solution (s' := runOps (tokOps L base) s) h2 hτ ha
  have hiff := exists_tokState_iff l _ hs' τ a
  rw [hL] at hiff
  rw [key, decide_eq_decide]
  exact hiff

end JonesApproximation
