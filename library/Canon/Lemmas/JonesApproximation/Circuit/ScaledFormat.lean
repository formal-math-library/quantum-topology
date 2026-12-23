import Canon.Lemmas.Quantum.Wire.Lookup
import Canon.Lemmas.Quantum.Wire.OneHotCount

/-!
# The program that counts outcomes and writes a scaled answer

The circuit for the Jones polynomial of a plat closure measures `T` outcome bits for the real
part and `T` for the imaginary part of a number. This file gives the reversible program that
runs on the outcomes when the answer is not a fixed function of the two counts but is taken
from a table, whose row is chosen by a number `n` of the instance that the parser holds in
one-hot form (the wire `sa + a` tells whether `n = a`).

The program counts the outcomes `false` of each part in one-hot form
(`Quantum.Wire.countAssign`), looks up the two entries `tab n c₁` and `tab n c₂` of the table
(`Quantum.Wire.lookupAssign`), writes before them `E` bits `true` and one bit `false`, and
exchanges the `E + 1 + 2 * W` wires so filled with the first wires of the circuit.

## Main declarations

* `JonesApproximation.scaledAssign`, `JonesApproximation.scaledOps`,
  `JonesApproximation.scaledSize`: the assignments, the program and the number of its own wires.
* `JonesApproximation.runOps_scaledOps`: the first `E + 1 + 2 * W` wires after the program.
* `JonesApproximation.forall_mem_scaledOps`: the controlled negations of the program are valid
  members of a program on wires.
-/

namespace JonesApproximation

open Quantum.Wire

/-! ### Exchanging two rows of wires -/

/-- The program that exchanges the contents of the wires `i` and `stag + i`, for `i < m`: three
controlled negations for each pair. -/
def swapOps (m stag : ℕ) : List (List ℕ) :=
  (List.range m).flatMap fun i => [[stag + i, i], [i, stag + i], [stag + i, i]]

/-- Three controlled negations between two distinct wires exchange their contents. -/
theorem runOps_swap {a b : ℕ} (hab : a ≠ b) (s : ℕ → Bool) :
    runOps [[b, a], [a, b], [b, a]] s = Function.update (Function.update s a (s b)) b (s a) := by
  simp only [runOps_cons, runOps_nil, applyOp_pair]
  funext i
  by_cases hia : i = a
  · subst hia
    simp [Function.update_of_ne hab, Function.update_of_ne hab.symm]
  · by_cases hib : i = b
    · subst hib
      simp [Function.update_of_ne hab, Function.update_of_ne hab.symm]
      cases s a <;> cases s i <;> rfl
    · simp [Function.update_of_ne hia, Function.update_of_ne hib]

/-- The program `swapOps m stag`, for `m ≤ stag`, exchanges the contents of the wires `i` and
`stag + i` for `i < m` and changes no other wire. -/
theorem runOps_swapOps {m stag : ℕ} (h : m ≤ stag) (s : ℕ → Bool) :
    (∀ i < m, runOps (swapOps m stag) s i = s (stag + i)) ∧
      (∀ i < m, runOps (swapOps m stag) s (stag + i) = s i) ∧
      ∀ i, m ≤ i → i < stag ∨ stag + m ≤ i → runOps (swapOps m stag) s i = s i := by
  induction m with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi =>
      absurd hi (Nat.not_lt_zero i), fun i _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le h)
    have hstep : runOps (swapOps (m + 1) stag) s =
        Function.update (Function.update (runOps (swapOps m stag) s) m
          (runOps (swapOps m stag) s (stag + m))) (stag + m) (runOps (swapOps m stag) s m) := by
      rw [swapOps, List.range_succ, List.flatMap_append, List.flatMap_singleton, runOps_append,
        runOps_swap (by omega)]
      rfl
    rw [hstep]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (by omega), ih1 i hi]
      · rw [Function.update_self, ih3 (stag + i) (by omega) (Or.inr (by omega))]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ih2 i hi]
      · rw [Function.update_self, ih3 i le_rfl (Or.inl (by omega))]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        ih3 i (by omega) (by omega)]

/-- The controlled negations of the program `swapOps m stag`, for `m ≤ stag`, have two distinct
wires, less than `stag + m`. -/
theorem forall_mem_swapOps {m stag : ℕ} (h : m ≤ stag) :
    ∀ op ∈ swapOps m stag, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < stag + m := by
  intro op hop
  obtain ⟨i, hi, hop⟩ := List.mem_flatMap.1 hop
  have := List.mem_range.1 hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    exact ⟨by simp, by simp, by simp; omega, fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      omega⟩

/-! ### The program -/

/-- The number of wires of the program that writes a scaled answer: two counters of `T` bits
and the `E + 1 + 2 * W` wires on which the answer is put together. -/
def scaledSize (E W T : ℕ) : ℕ :=
  2 * countSize T + (E + 1 + 2 * W)

/-- The assignments of the program that writes a scaled answer, with its own wires from `base`
on: the counter of the outcomes `hbase + t * stride`, `t < T`, of the real part; the counter of
the outcomes `hbase + (T + t) * stride` of the imaginary part; `E` wires set to `true`, followed
by a wire left `false`; and the lookups, on the next `W` wires each, of the entries of the table
`tab` in the row held in one-hot form by the wires `sa + a`, `a < A`, at the two counts. -/
def scaledAssign (E W T A : ℕ) (tab : ℕ → ℕ → List Bool) (sa hbase stride base : ℕ) :
    List (ℕ × List (List ℕ)) :=
  countAssign T hbase stride base ++
    (countAssign T (hbase + T * stride) stride (base + countSize T) ++
      (((List.range E).map fun i => (base + 2 * countSize T + i, [[]])) ++
        (lookupAssign W A (T + 1) tab sa (countWire T base T 0)
            (base + 2 * countSize T + (E + 1)) ++
          lookupAssign W A (T + 1) tab sa (countWire T (base + countSize T) T 0)
            (base + 2 * countSize T + (E + 1) + W))))

/-- The program that writes a scaled answer: the controlled negations of its assignments, and
then the exchange of the `E + 1 + 2 * W` wires of the answer with the first wires. -/
def scaledOps (E W T A : ℕ) (tab : ℕ → ℕ → List Bool) (sa hbase stride base : ℕ) :
    List (List ℕ) :=
  (scaledAssign E W T A tab sa hbase stride base).flatMap assignOps ++
    swapOps (E + 1 + 2 * W) (base + 2 * countSize T)

/-- Two lists of assignments with increasing targets, those of the first in the interval from
`lo` to `mid` and those of the second in the interval from `mid` to `hi`, make a list with
increasing targets in the interval from `lo` to `hi` when put one after the other. -/
theorem pairwise_append_of_le {A B : List (ℕ × List (List ℕ))} {lo mid hi : ℕ} (hlm : lo ≤ mid)
    (hmh : mid ≤ hi)
    (hA : A.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ A, lo ≤ a.1 ∧ a.1 < mid)
    (hB : B.Pairwise (fun a b => a.1 < b.1) ∧ ∀ b ∈ B, mid ≤ b.1 ∧ b.1 < hi) :
    (A ++ B).Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ A ++ B, lo ≤ a.1 ∧ a.1 < hi := by
  refine ⟨List.pairwise_append.2 ⟨hA.1, hB.1, fun a ha b hb =>
    lt_of_lt_of_le (hA.2 a ha).2 (hB.2 b hb).1⟩, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨(hA.2 a ha).1, lt_of_lt_of_le (hA.2 a ha).2 hmh⟩
  · exact ⟨hlm.trans (hB.2 a ha).1, (hB.2 a ha).2⟩

/-- The targets of the assignments of the program that writes a scaled answer increase, and
they are wires of the program. -/
theorem pairwise_scaledAssign (E W T A : ℕ) (tab : ℕ → ℕ → List Bool) (sa hbase stride base : ℕ) :
    (scaledAssign E W T A tab sa hbase stride base).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ a ∈ scaledAssign E W T A tab sa hbase stride base,
        base ≤ a.1 ∧ a.1 < base + scaledSize E W T := by
  have hpre : ((List.range E).map fun i =>
        (base + 2 * countSize T + i, ([[]] : List (List ℕ)))).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ a ∈ (List.range E).map fun i => (base + 2 * countSize T + i, ([[]] : List (List ℕ))),
        base + 2 * countSize T ≤ a.1 ∧ a.1 < base + 2 * countSize T + (E + 1) := by
    refine ⟨?_, fun a ha => ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => by simpa using h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hi
      simp only
      omega
  unfold scaledAssign scaledSize
  refine pairwise_append_of_le (mid := base + countSize T) (by omega) (by omega)
    ⟨pairwise_countAssign _ _ _ _, fun a ha => le_of_mem_countAssign ha⟩
    (pairwise_append_of_le (mid := base + 2 * countSize T) (by omega) (by omega)
      ⟨pairwise_countAssign _ _ _ _, fun a ha => by
        have := le_of_mem_countAssign ha
        omega⟩
      (pairwise_append_of_le (mid := base + 2 * countSize T + (E + 1)) (by omega) (by omega) hpre
        (pairwise_append_of_le (mid := base + 2 * countSize T + (E + 1) + W) (by omega)
          (by omega) ⟨pairwise_lookupAssign _ _ _ _ _ _ _, fun a ha => le_of_mem_lookupAssign ha⟩
          ⟨pairwise_lookupAssign _ _ _ _ _ _ _, fun a ha => by
            have := le_of_mem_lookupAssign ha
            omega⟩)))

/-- The terms of the assignments of the program that writes a scaled answer have at most two
control wires, which are distinct and less than the target, when the wires of the selector and
the outcomes come before the wires of the program. -/
theorem scaledAssign_ctl {E W T A : ℕ} {tab : ℕ → ℕ → List Bool} {sa hbase stride base : ℕ}
    (hsa : sa + A ≤ base) (hh : ∀ t < 2 * T, hbase + t * stride < base)
    (a : ℕ × List (List ℕ)) (ha : a ∈ scaledAssign E W T A tab sa hbase stride base)
    (ctl : List ℕ) (hc : ctl ∈ a.2) : ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1 := by
  simp only [scaledAssign, List.mem_append] at ha
  rcases ha with ha | ha | ha | ha | ha
  · exact countAssign_ctl (fun t ht => hh t (by omega)) a ha ctl hc
  · refine countAssign_ctl (fun t ht => ?_) a ha ctl hc
    have := hh (T + t) (by omega)
    rw [Nat.add_mul] at this
    omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton] at hc
    subst hc
    simp
  · obtain ⟨h1, h2, h3⟩ := lookupAssign_ctl (by simp only [countWire]; omega)
      (by simp only [countWire, countSize, Nat.succ_mul]; omega) a ha ctl hc
    exact ⟨h1, h2, fun i hi => lt_of_lt_of_le (h3 i hi) (le_of_mem_lookupAssign ha).1⟩
  · obtain ⟨h1, h2, h3⟩ := lookupAssign_ctl (by simp only [countWire]; omega)
      (by simp only [countWire, countSize, Nat.succ_mul]; omega) a ha ctl hc
    exact ⟨h1, h2, fun i hi => lt_of_lt_of_le (h3 i hi) (le_of_mem_lookupAssign ha).1⟩

/-- The wire between the `E` bits `true` and the entries of the table is no target of the
assignments of the program that writes a scaled answer. -/
theorem ne_of_mem_scaledAssign {E W T A : ℕ} {tab : ℕ → ℕ → List Bool}
    {sa hbase stride base : ℕ} {a : ℕ × List (List ℕ)}
    (ha : a ∈ scaledAssign E W T A tab sa hbase stride base) :
    a.1 ≠ base + 2 * countSize T + E := by
  simp only [scaledAssign, List.mem_append] at ha
  rcases ha with ha | ha | ha | ha | ha
  · have := le_of_mem_countAssign ha
    omega
  · have := le_of_mem_countAssign ha
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    simp only
    omega
  · have := le_of_mem_lookupAssign ha
    omega
  · have := le_of_mem_lookupAssign ha
    omega

/-- The bits of a string made of `E` bits `true`, one bit `false` and two strings. -/
theorem getD_replicate_append_cons_append (E : ℕ) (u v : List Bool) (i : ℕ) :
    (List.replicate E true ++ false :: (u ++ v)).getD i false =
      if i < E then true else if i = E then false
        else if i < E + 1 + u.length then u.getD (i - (E + 1)) false
        else v.getD (i - (E + 1) - u.length) false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2 h3
  · rw [List.getElem?_append_left (by simpa using h1)]
    simp [h1]
  · subst h2
    rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    obtain ⟨k, hk⟩ : ∃ k, i - E = k + 1 := ⟨i - E - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ, List.getElem?_append_left (by omega),
      List.getD_eq_getElem?_getD]
    congr 2
    omega
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    obtain ⟨k, hk⟩ : ∃ k, i - E = k + 1 := ⟨i - E - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
      List.getD_eq_getElem?_getD]
    congr 2
    omega

/-- **The program that writes a scaled answer.** Let the wires `sa + a`, `a < A`, hold the
number `n < A` in one-hot form, let the entries of the table have `W` bits, let the wires of the
selector and of the outcomes come before the wires of the program, of which there are at least
`E + 1 + 2 * W` before, and let the wires of the program hold `false`. Then after the program
the first `E + 1 + 2 * W` wires hold `E` bits `true`, one bit `false`, the entry of the table in
the row `n` at the number of outcomes `false` among the first `T`, and its entry in the row `n`
at the number of outcomes `false` among the next `T`. -/
theorem runOps_scaledOps {E W T A : ℕ} {tab : ℕ → ℕ → List Bool} {sa hbase stride base n : ℕ}
    (htab : ∀ a c, (tab a c).length = W) (hm : E + 1 + 2 * W ≤ base) (hsa : sa + A ≤ base)
    (hh : ∀ t < 2 * T, hbase + t * stride < base) (hn : n < A) {s : ℕ → Bool}
    (hsel : ∀ a < A, s (sa + a) = decide (a = n))
    (h0 : ∀ i, base ≤ i → i < base + scaledSize E W T → s i = false) :
    ∀ i < E + 1 + 2 * W, runOps (scaledOps E W T A tab sa hbase stride base) s i =
      (List.replicate E true ++ false ::
        (tab n ((List.range T).countP fun t => !s (hbase + t * stride)) ++
          tab n ((List.range T).countP fun t => !s (hbase + (T + t) * stride)))).getD i
        false := by
  intro i hi
  obtain ⟨hsorted, hrange⟩ := pairwise_scaledAssign E W T A tab sa hbase stride base
  obtain ⟨h1, h2⟩ := runOps_flatMap_assignOps (scaledAssign E W T A tab sa hbase stride base) s
    hsorted (fun a ha ctl hc => (scaledAssign_ctl hsa hh a ha ctl hc).2.2)
    (fun a ha => h0 _ (hrange a ha).1 (hrange a ha).2)
  set s₁ := runOps ((scaledAssign E W T A tab sa hbase stride base).flatMap assignOps) s with hs₁
  have hlow : ∀ j, j < base → s₁ j = s j := fun j hj => h1 j fun a ha => by
    have := (hrange a ha).1
    omega
  rw [scaledOps, runOps_append, ← hs₁, (runOps_swapOps (by omega) s₁).1 i hi]
  -- the two counts
  have hc1 : ∀ c ≤ T, s₁ (countWire T base T c) =
      decide (c = (List.range T).countP fun t => !s (hbase + t * stride)) := by
    intro c hc
    rw [countWire_of_solution (fun a ha => h2 a (List.mem_append_left _ ha)) le_rfl hc]
    congr 2
    exact List.countP_congr fun t ht => by
      rw [hlow _ (hh t (by have := List.mem_range.1 ht; omega))]
  have hc2 : ∀ c ≤ T, s₁ (countWire T (base + countSize T) T c) =
      decide (c = (List.range T).countP fun t => !s (hbase + (T + t) * stride)) := by
    intro c hc
    rw [countWire_of_solution (fun a ha => h2 a (List.mem_append_right _
      (List.mem_append_left _ ha))) le_rfl hc]
    congr 2
    exact List.countP_congr fun t ht => by
      have hlt := hh (T + t) (by have := List.mem_range.1 ht; omega)
      rw [Nat.add_mul, ← Nat.add_assoc] at hlt ⊢
      rw [hlow _ hlt]
  have hle : ∀ p : ℕ → Bool, (List.range T).countP p < T + 1 := fun p =>
    Nat.lt_succ_of_le ((List.countP_le_length (p := p)).trans (List.length_range (n := T)).le)
  have hsel₁ : ∀ a < A, s₁ (sa + a) = decide (a = n) := fun a ha => by
    rw [hlow _ (by omega), hsel a ha]
  -- the two entries of the table
  have hl1 : ∀ j < W, s₁ (base + 2 * countSize T + (E + 1) + j) =
      (tab n ((List.range T).countP fun t => !s (hbase + t * stride))).getD j false :=
    fun j hj => lookup_of_solution (fun a ha => h2 a (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ha)))))
      hn (hle _) hsel₁ (fun c hc => hc1 c (Nat.le_of_lt_succ hc)) hj
  have hl2 : ∀ j < W, s₁ (base + 2 * countSize T + (E + 1) + W + j) =
      (tab n ((List.range T).countP fun t => !s (hbase + (T + t) * stride))).getD j false :=
    fun j hj => lookup_of_solution (fun a ha => h2 a (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ha)))))
      hn (hle _) hsel₁ (fun c hc => hc2 c (Nat.le_of_lt_succ hc)) hj
  rw [getD_replicate_append_cons_append, htab]
  split_ifs with h3 h4 h5
  · rw [h2 (base + 2 * countSize T + i, [[]]) (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨i, List.mem_range.2 h3, rfl⟩))))]
    rfl
  · subst h4
    rw [h1 _ fun a ha => ne_of_mem_scaledAssign ha]
    exact h0 _ (by omega) (by simp only [scaledSize]; omega)
  · have e : base + 2 * countSize T + i = base + 2 * countSize T + (E + 1) + (i - (E + 1)) := by
      omega
    rw [e, hl1 _ (by omega)]
  · have e : base + 2 * countSize T + i =
        base + 2 * countSize T + (E + 1) + W + (i - (E + 1) - W) := by omega
    rw [e, hl2 _ (by omega)]

/-- The controlled negations of the program that writes a scaled answer have at least one and
at most three wires, all distinct and among the first `N` wires when the wires of the program
are. -/
theorem forall_mem_scaledOps {E W T A : ℕ} {tab : ℕ → ℕ → List Bool}
    {sa hbase stride base N : ℕ} (hm : E + 1 + 2 * W ≤ base) (hsa : sa + A ≤ base)
    (hh : ∀ t < 2 * T, hbase + t * stride < base) (hN : base + scaledSize E W T ≤ N) :
    ∀ op ∈ scaledOps E W T A tab sa hbase stride base,
      op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < N := by
  intro op hop
  rcases List.mem_append.1 hop with hop | hop
  · exact assignOps_valid (fun a ha ctl hc => scaledAssign_ctl hsa hh a ha ctl hc)
      (fun a ha => lt_of_lt_of_le
        ((pairwise_scaledAssign E W T A tab sa hbase stride base).2 a ha).2 hN) op hop
  · obtain ⟨h1, h2, h3, h4⟩ := forall_mem_swapOps (by omega) op hop
    refine ⟨h1, h2, h3, fun i hi => lt_of_lt_of_le (h4 i hi) ?_⟩
    simp only [scaledSize] at hN
    omega

end JonesApproximation
