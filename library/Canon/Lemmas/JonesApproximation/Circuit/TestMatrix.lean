import Canon.Lemmas.JonesApproximation.Circuit.Layout
import Canon.Lemmas.JonesApproximation.Circuit.PathWord

/-!
# The matrix tested by the instructions of an instance

The Hadamard tests of the circuit that approximates the Jones polynomial at `e^{πi/r}` apply, on
a walk register, the instructions `pathInstrs` of the crossings and the instructions
`phaseInstrs` of the phase, each controlled by a flag read off the instance. This file computes
the matrix that they test when the flags are those of a braid word `w` on `2n` strands with an
orientation of its plat closure.

## Main statements

* `JonesApproximation.testMatrix_pathInstrs`: the instructions of the crossings test the
  product of the gates of the letters of `w`.
* `JonesApproximation.testMatrix_phaseInstrs`: the instructions of the phase test the scalar
  `(-1) ^ (n - 1) ∏_c e^{πi/(2r) · crossingExponent}`.
* `JonesApproximation.testMatrix_pathInstrs_append_phaseInstrs`: the entry of the tested matrix
  at the code of the sequence `1, 2, 1, 2, …` is the Jones polynomial of the plat closure with
  `e^{πi/r}` as the square root of the variable, divided by `d ^ (n - 1)`, `d = 2 cos(π/r)`.
* `JonesApproximation.testMatrix_pathInstrs_append_phaseInstrs_append_imagInstrs`: with the
  instructions of the imaginary part the entry is `-i` times this number.
* `JonesApproximation.testMatrix_instrs`: the same for the instructions `instrs r L A t` of the
  copy `t` of the circuit, under the flags of the parser.
-/

namespace Quantum.Wire

open Matrix Complexity.CircuitAcceptance

/-! ### The matrices of the instructions -/

section Instr

variable {ι : Type*}

/-- An instruction whose classical wire holds `false` does nothing. -/
theorem instrMatrix_of_eq_false (B : ι → Gate) (q : ℕ) {s : ℕ → Bool} {x : ι × ℕ × List ℕ}
    (h : s x.2.1 = false) : instrMatrix B q s x = 1 := by
  simp [instrMatrix, h]

/-- The matrix tested by a list of lists of instructions: the product of the matrices tested by
the lists, the first list being applied first. -/
theorem testMatrix_flatMap (B : ι → Gate) (q : ℕ) (s : ℕ → Bool) {α : Type*} (l : List α)
    (f : α → List (ι × ℕ × List ℕ)) :
    testMatrix B q s (l.flatMap f) = (l.map fun a => testMatrix B q s (f a)).reverse.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, testMatrix_append, ih, List.map_cons, List.reverse_cons,
      List.prod_append, List.prod_singleton]

/-- The matrix of an instruction whose classical wire holds `true` and whose wires are valid:
its gate on these wires. -/
theorem instrMatrix_of_eq (B : ι → Gate) (q : ℕ) {s : ℕ → Bool} {x : ι × ℕ × List ℕ} {k : ℕ}
    {U : Matrix.unitaryGroup (Fin k → Bool) ℂ} (hB : B x.1 = ⟨k, U⟩)
    (hv : IsValid k q x.2.2) (hs : s x.2.1 = true) :
    instrMatrix B q s x = opAt U.1 (toFun hv) := by
  have key : ∀ g : Gate, g = ⟨k, U⟩ →
      (if h : IsValid g.1 q x.2.2 then (if s x.2.1 then opAt g.2.1 (toFun h) else 1) else 1) =
        opAt U.1 (toFun hv) := by
    rintro g rfl
    rw [dif_pos hv, if_pos hs]
  exact key _ hB

end Instr

end Quantum.Wire

namespace JonesApproximation

open Matrix JonesRep Quantum Quantum.Wire Complexity.CircuitAcceptance

/-! ### Products of lists with at most one factor other than one -/

section Monoid

variable {α M : Type*} [Monoid M]

/-- A product of factors that are all one is one. -/
theorem prod_reverse_map_eq_one {l : List α} {f : α → M} (h : ∀ a ∈ l, f a = 1) :
    (l.map f).reverse.prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  exact h a ha

/-- A product along a list without repetition in which every factor but that of `a₀` is one is
the factor of `a₀`. -/
theorem prod_reverse_map_eq_of_forall_ne {l : List α} (hl : l.Nodup) {f : α → M} {a₀ : α}
    (ha₀ : a₀ ∈ l) (h : ∀ a ∈ l, a ≠ a₀ → f a = 1) : (l.map f).reverse.prod = f a₀ := by
  induction l with
  | nil => simp at ha₀
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    obtain ⟨hal, hl'⟩ := List.nodup_cons.1 hl
    by_cases haa : a = a₀
    · subst haa
      rw [prod_reverse_map_eq_one fun b hb => h b (List.mem_cons_of_mem _ hb)
        fun hba => hal (hba ▸ hb), one_mul]
    · rcases List.mem_cons.1 ha₀ with h1 | h1
      · exact absurd h1.symm haa
      · rw [ih hl' h1 fun b hb => h b (List.mem_cons_of_mem _ hb),
          h a List.mem_cons_self haa, mul_one]

/-- A product of factors indexed by the numbers below `m`, read off a longer range of numbers:
the numbers from `m` on contribute one. -/
theorem prod_reverse_map_range_dite {m : ℕ} (G : Fin m → M) {L : ℕ} (hL : m ≤ L) :
    ((List.range L).map fun j => if h : j < m then G ⟨j, h⟩ else 1).reverse.prod =
      ((List.finRange m).map G).reverse.prod := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.map_append, List.reverse_append, List.prod_append]
  have h1 : (((List.range k).map fun i => m + i).map fun j =>
      if h : j < m then G ⟨j, h⟩ else 1).reverse.prod = 1 := by
    refine prod_reverse_map_eq_one fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact dif_neg (by omega)
  have h2 : ((List.range m).map fun j => if h : j < m then G ⟨j, h⟩ else 1) =
      (List.finRange m).map G := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.length_map, List.length_range] at hi
    simp [hi]
  rw [h1, one_mul, h2]

end Monoid

/-! ### The scalar instructions -/

/-- The matrix of an instruction that applies the scalar `e^{πi/(2r)}` under the wire `c`. -/
theorem instrMatrix_innerGate_five (r q : ℕ) (s : ℕ → Bool) (c : ℕ) :
    instrMatrix (innerGate r) q s ((5 : Fin 8), c, []) =
      (if s c then Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) else 1) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  have h5 : innerGate r 5 = phaseScalarGate r := by
    unfold innerGate
    rw [if_neg (by decide), if_neg (by decide)]
  have hv : IsValid (innerGate r 5).1 q [] := by
    rw [h5]
    exact ⟨rfl, List.nodup_nil, fun a ha => absurd ha List.not_mem_nil⟩
  unfold instrMatrix
  rw [dif_pos hv]
  split_ifs
  · have e : ∀ (g : Gate) (hg : g = phaseScalarGate r) (v : Fin g.1 → Fin q),
        opAt g.2.1 v = Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) •
          (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
      rintro g rfl v
      exact (opAt_smul (Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I))
        (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) v).trans
          (congrArg (fun X : Matrix (Fin q → Bool) (Fin q → Bool) ℂ =>
            Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) • X) (opAt_one (k := 0) v))
    exact e _ h5 _
  · rw [one_smul]

/-- The matrix tested by a list of instructions that all apply the scalar `e^{πi/(2r)}`: the
product of the scalars of the instructions whose wires hold `true`. -/
theorem testMatrix_innerGate_five (r q : ℕ) (s : ℕ → Bool) (cs : List ℕ) :
    testMatrix (innerGate r) q s (cs.map fun c => ((5 : Fin 8), c, [])) =
      (cs.map fun c => if s c then Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I)
        else 1).prod • (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  induction cs with
  | nil => rw [List.map_nil, testMatrix_nil, List.map_nil, List.prod_nil, one_smul]
  | cons c cs ih =>
    rw [List.map_cons, testMatrix_cons, ih, instrMatrix_innerGate_five, List.map_cons,
      List.prod_cons, smul_mul_smul_comm, mul_one, mul_comm]

/-! ### The instructions of the crossings -/

section Path

variable {r N : ℕ}

/-- The wires of three consecutive vertices are valid wires of the walk register. -/
theorem isValid_tripleList {a : ℕ} (h : a + 2 ≤ N) :
    IsValid (3 * r) ((N + 1) * r) (tripleList r a) := by
  refine ⟨by simp [tripleList], ?_, fun x hx => ?_⟩
  · exact List.Nodup.map (fun i j hij => Nat.add_left_cancel hij) List.nodup_range
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    calc a * r + i < a * r + 3 * r := Nat.add_lt_add_left hi _
      _ = (a + 3) * r := by ring
      _ ≤ (N + 1) * r := Nat.mul_le_mul_right r (by omega)

/-- The map of the list of the wires of three consecutive vertices. -/
theorem toFun_isValid_tripleList {a : ℕ} (h : a + 2 ≤ N) :
    toFun (isValid_tripleList (r := r) h) = tripleWires r N a h := by
  funext m
  refine Fin.ext ?_
  rw [toFun_val]
  simp [tripleList, tripleWires]

/-- The matrix of the instruction of the crossing of a generator whose wire holds `true`: the
gate of the crossing on the wires of its three vertices. -/
theorem instrMatrix_innerGate_six {a : ℕ} (h : a + 2 ≤ N) {s : ℕ → Bool} {c : ℕ}
    (hs : s c = true) :
    instrMatrix (innerGate r) ((N + 1) * r) s ((6 : Fin 8), c, tripleList r a) =
      opAt (pathGate r true) (tripleWires r N a h) := by
  have hB : innerGate r 6 = ⟨3 * r, pathGate r true, pathGate_mem_unitaryGroup r true⟩ := by
    unfold innerGate
    rw [if_pos rfl]
  rw [instrMatrix_of_eq (innerGate r) _ (x := ((6 : Fin 8), c, tripleList r a)) hB
    (isValid_tripleList h) hs, toFun_isValid_tripleList]

/-- The matrix of the instruction of the crossing of an inverse generator whose wire holds
`true`: the gate of the crossing on the wires of its three vertices. -/
theorem instrMatrix_innerGate_seven {a : ℕ} (h : a + 2 ≤ N) {s : ℕ → Bool} {c : ℕ}
    (hs : s c = true) :
    instrMatrix (innerGate r) ((N + 1) * r) s ((7 : Fin 8), c, tripleList r a) =
      opAt (pathGate r false) (tripleWires r N a h) := by
  have hB : innerGate r 7 = ⟨3 * r, pathGate r false, pathGate_mem_unitaryGroup r false⟩ := by
    unfold innerGate
    rw [if_neg (by decide), if_pos rfl]
  rw [instrMatrix_of_eq (innerGate r) _ (x := ((7 : Fin 8), c, tripleList r a)) hB
    (isValid_tripleList h) hs, toFun_isValid_tripleList]

/-- **The instructions of the crossings.** When the flags `lf j a b` tell whether the letter
number `j` of a braid word `w` on `2n` strands is the generator `a` with the sign `b`, the
instructions of the crossings test the product of the gates of the letters of `w`, the first
letter applied first, each on the wires of the three vertices that its generator changes. -/
theorem testMatrix_pathInstrs {n L : ℕ} (hN : 2 * n ≤ N) (hnL : n ≤ L)
    (w : List (Fin (2 * n - 1) × Bool)) (hw : w.length ≤ L) (s : ℕ → Bool)
    (lf : ℕ → ℕ → Bool → ℕ)
    (hlf : ∀ j < L, ∀ a < 2 * L, ∀ b : Bool, s (lf j a b) =
      decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b)) :
    testMatrix (innerGate r) ((N + 1) * r) s (pathInstrs r L lf) =
      (w.map fun x => opAt (pathGate r x.2)
        (tripleWires r N x.1 (val_add_two_le_of_le hN x.1))).reverse.prod := by
  have hpair : ∀ (j a : ℕ), testMatrix (innerGate r) ((N + 1) * r) s
      [((6 : Fin 8), lf j a true, tripleList r a), ((7 : Fin 8), lf j a false, tripleList r a)] =
        instrMatrix (innerGate r) ((N + 1) * r) s ((7 : Fin 8), lf j a false, tripleList r a) *
          instrMatrix (innerGate r) ((N + 1) * r) s ((6 : Fin 8), lf j a true, tripleList r a) :=
    fun j a => by rw [testMatrix_cons, testMatrix_cons, testMatrix_nil, one_mul]
  have hj : ∀ j ∈ List.range L, testMatrix (innerGate r) ((N + 1) * r) s
      ((List.range (2 * L)).flatMap fun a =>
        [((6 : Fin 8), lf j a true, tripleList r a),
          ((7 : Fin 8), lf j a false, tripleList r a)]) =
      if h : j < w.length then opAt (pathGate r (w.get ⟨j, h⟩).2)
        (tripleWires r N (w.get ⟨j, h⟩).1 (val_add_two_le_of_le hN (w.get ⟨j, h⟩).1))
      else 1 := by
    intro j hjL
    rw [List.mem_range] at hjL
    rw [testMatrix_flatMap]
    by_cases h : j < w.length
    · rw [dif_pos h]
      have hlt : ((w.get ⟨j, h⟩).1 : ℕ) < 2 * L := by
        have := (w.get ⟨j, h⟩).1.2
        omega
      rw [prod_reverse_map_eq_of_forall_ne List.nodup_range (List.mem_range.2 hlt)]
      · rw [hpair]
        cases hb : (w.get ⟨j, h⟩).2
        · have h6 : s (lf j (w.get ⟨j, h⟩).1 true) = false := by
            rw [hlf j hjL _ hlt, decide_eq_false_iff_not]
            rintro ⟨_, _, h2⟩
            exact Bool.false_ne_true (hb.symm.trans h2)
          have h7 : s (lf j (w.get ⟨j, h⟩).1 false) = true := by
            rw [hlf j hjL _ hlt, decide_eq_true_iff]
            exact ⟨h, rfl, hb⟩
          rw [instrMatrix_of_eq_false (innerGate r) _
              (x := ((6 : Fin 8), lf j (w.get ⟨j, h⟩).1 true, tripleList r (w.get ⟨j, h⟩).1)) h6,
            mul_one, instrMatrix_innerGate_seven (val_add_two_le_of_le hN (w.get ⟨j, h⟩).1) h7]
        · have h6 : s (lf j (w.get ⟨j, h⟩).1 true) = true := by
            rw [hlf j hjL _ hlt, decide_eq_true_iff]
            exact ⟨h, rfl, hb⟩
          have h7 : s (lf j (w.get ⟨j, h⟩).1 false) = false := by
            rw [hlf j hjL _ hlt, decide_eq_false_iff_not]
            rintro ⟨_, _, h2⟩
            exact Bool.false_ne_true (h2.symm.trans hb)
          rw [instrMatrix_of_eq_false (innerGate r) _
              (x := ((7 : Fin 8), lf j (w.get ⟨j, h⟩).1 false, tripleList r (w.get ⟨j, h⟩).1)) h7,
            one_mul, instrMatrix_innerGate_six (val_add_two_le_of_le hN (w.get ⟨j, h⟩).1) h6]
      · intro a ha hne
        rw [List.mem_range] at ha
        have hoff : ∀ b : Bool, s (lf j a b) = false := by
          intro b
          rw [hlf j hjL a ha, decide_eq_false_iff_not]
          rintro ⟨_, h1, _⟩
          exact hne h1.symm
        rw [hpair, instrMatrix_of_eq_false (innerGate r) _
            (x := ((7 : Fin 8), lf j a false, tripleList r a)) (hoff false),
          instrMatrix_of_eq_false (innerGate r) _
            (x := ((6 : Fin 8), lf j a true, tripleList r a)) (hoff true), mul_one]
    · rw [dif_neg h]
      refine prod_reverse_map_eq_one fun a ha => ?_
      rw [List.mem_range] at ha
      have hoff : ∀ b : Bool, s (lf j a b) = false := by
        intro b
        rw [hlf j hjL a ha, decide_eq_false_iff_not]
        rintro ⟨h1, _⟩
        exact h h1
      rw [hpair, instrMatrix_of_eq_false (innerGate r) _
          (x := ((7 : Fin 8), lf j a false, tripleList r a)) (hoff false),
        instrMatrix_of_eq_false (innerGate r) _
          (x := ((6 : Fin 8), lf j a true, tripleList r a)) (hoff true), mul_one]
  unfold pathInstrs
  rw [testMatrix_flatMap, List.map_congr_left hj,
    prod_reverse_map_range_dite (fun i : Fin w.length => opAt (pathGate r (w.get i).2)
      (tripleWires r N (w.get i).1 (val_add_two_le_of_le hN (w.get i).1))) hw]
  congr 2
  conv_rhs => rw [← List.map_get_finRange w]
  rw [List.map_map]
  rfl

end Path

/-! ### The instructions of the phase -/

section Phase

variable (r q : ℕ) (s : ℕ → Bool)

/-- The matrix tested by `m` instructions that apply the scalar `e^{πi/(2r)}` under the wire
`c`. -/
theorem testMatrix_replicate_five (m c : ℕ) :
    testMatrix (innerGate r) q s (List.replicate m ((5 : Fin 8), c, [])) =
      (if s c then Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ m else 1) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  have h := testMatrix_innerGate_five r q s (List.replicate m c)
  rw [List.map_replicate, List.map_replicate, List.prod_replicate] at h
  rw [h]
  split_ifs
  · rfl
  · rw [one_pow]

/-- A product of scalar matrices is the scalar matrix of the product. -/
theorem prod_reverse_map_smul_one {α X : Type*} [Fintype X] [DecidableEq X] (l : List α)
    (F : α → ℂ) :
    (l.map fun a => F a • (1 : Matrix X X ℂ)).reverse.prod = (l.map F).prod • 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih, List.prod_singleton,
      smul_mul_smul_comm, mul_one, List.map_cons, List.prod_cons, mul_comm]

/-- The scalar instructions of the crossing `c`, under the flags of an oriented word, test the
scalar matrix of `e^{πi/(2r)}` to the exponent of the crossing. -/
theorem testMatrix_crossing_phase {n L : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (cf : ℕ → Bool → Bool → ℕ)
    (hcf : ∀ c < L, ∀ b q' : Bool, s (cf c b q') = decide (∃ h : c < w.length,
      (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q')) {c : ℕ} (hc : c < L) :
    testMatrix (innerGate r) q s ([true, false].flatMap fun b => [true, false].flatMap fun q' =>
        List.replicate (crossingExponent r b q') ((5 : Fin 8), cf c b q', [])) =
      if h : c < w.length then
        Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get ⟨c, h⟩).2 (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) •
            (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
      else 1 := by
  rw [testMatrix_flatMap]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_nil, mul_one, testMatrix_flatMap,
    testMatrix_replicate_five]
  by_cases h : c < w.length
  · rw [dif_pos h]
    have hf : ∀ b q' : Bool, s (cf c b q') = decide ((w.get ⟨c, h⟩).2 = b ∧
        (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q') := by
      intro b q'
      rw [hcf c hc]
      exact decide_eq_decide.2 ⟨fun ⟨_, h1⟩ => h1, fun h1 => ⟨h, h1⟩⟩
    generalize (w.get ⟨c, h⟩).2 = b₀ at hf ⊢
    generalize (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q₀ at hf ⊢
    rw [hf, hf, hf, hf]
    cases b₀ <;> cases q₀ <;> simp
  · rw [dif_neg h]
    have hf : ∀ b q' : Bool, s (cf c b q') = false := by
      intro b q'
      rw [hcf c hc, decide_eq_false_iff_not]
      rintro ⟨h1, _⟩
      exact h h1
    rw [hf, hf, hf, hf]
    simp

/-- The scalar `e^{πi/(2r)}` to the power `2r` is `-1`. -/
theorem exp_pi_div_two_mul_pow_two_mul {r : ℕ} (hr : r ≠ 0) :
    Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ (2 * r) = -1 := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp

/-- **The instructions of the phase.** When the flags `cf c b q'` tell whether the crossing
number `c` of a braid word `w` on `2n` strands, `n ≥ 1`, has the sign `b` and whether its
strands leave it at both or neither of its ends `0` and `1`, and the flag `pf` tells whether `n`
is even, the instructions of the phase test the scalar matrix of
`(-1) ^ (n - 1) ∏_c e^{πi/(2r) · crossingExponent}`. -/
theorem testMatrix_phaseInstrs {r : ℕ} (hr : r ≠ 0) {n L : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (hw : w.length ≤ L)
    (o : (Braid.platClosure n w).Orientation) (cf : ℕ → Bool → Bool → ℕ) (pf : ℕ)
    (hcf : ∀ c < L, ∀ b q' : Bool, s (cf c b q') = decide (∃ h : c < w.length,
      (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q'))
    (hpf : s pf = decide (n % 2 = 0)) :
    testMatrix (innerGate r) q s (phaseInstrs r L cf pf) =
      ((-1) ^ (n - 1) * ∏ c : Fin w.length,
        Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1))) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  have hsign : (if s pf then Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ (2 * r)
      else 1) = (-1) ^ (n - 1) := by
    rw [hpf, exp_pi_div_two_mul_pow_two_mul hr]
    by_cases hn2 : n % 2 = 0
    · rw [decide_eq_true hn2, if_pos rfl, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    · rw [decide_eq_false hn2, if_neg Bool.false_ne_true,
        Even.neg_one_pow (Nat.even_iff.2 (by omega))]
  have hprod : ((List.range L).map fun c => if h : c < w.length then
      Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get ⟨c, h⟩).2 (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
      else 1).reverse.prod =
      (∏ c : Fin w.length, Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1))) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :=
    (prod_reverse_map_range_dite (fun c : Fin w.length =>
      Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1)) •
        (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)) hw).trans
      ((prod_reverse_map_smul_one _ _).trans (by rw [Fin.prod_univ_def]))
  unfold phaseInstrs
  rw [testMatrix_append, testMatrix_replicate_five, hsign, testMatrix_flatMap,
    List.map_congr_left fun c hc =>
      testMatrix_crossing_phase r q s w o cf hcf (List.mem_range.1 hc),
    hprod, smul_mul_smul_comm, mul_one]

/-- The scalar `e^{πi/(2r)}` to the power `3r` is `-i`. -/
theorem exp_pi_div_two_mul_pow_three_mul {r : ℕ} (hr : r ≠ 0) :
    Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ (3 * r) = -Complex.I := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h : Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ r = Complex.I := by
    have e : (r : ℂ) * (((Real.pi / (2 * r) : ℝ) : ℂ) * Complex.I) =
        Real.pi / 2 * Complex.I := by
      push_cast
      field_simp
    rw [← Complex.exp_nat_mul, e, Complex.exp_pi_div_two_mul_I]
  have e : 3 * r = 2 * r + r := by ring
  rw [e, pow_add, exp_pi_div_two_mul_pow_two_mul hr, h, neg_one_mul]

/-- The instructions of the imaginary part, under a wire that holds `true`, test the scalar
matrix of `-i`. -/
theorem testMatrix_imagInstrs {r : ℕ} (hr : r ≠ 0) {one : ℕ} (hone : s one = true) :
    testMatrix (innerGate r) q s (imagInstrs r one) =
      (-Complex.I) • (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  unfold imagInstrs
  rw [testMatrix_replicate_five, hone, if_pos rfl, exp_pi_div_two_mul_pow_three_mul hr]

end Phase

/-! ### The tested entry -/

open Diagram LinkPoly LaurentPolynomial in
/-- **The entry tested by the instructions of an instance.** Let `r ≥ 3`, and let `w` be a
braid word on `2n` strands, `n ≥ 1`, with at most `L` letters, `n ≤ L`, and `o` an orientation
of its plat closure. On a walk register of `N + 1 ≥ 2n + 1` blocks of `r` wires, let the
classical wires hold the flags of the instance: `lf j a b` tells whether the letter number `j`
is the generator `a` with the sign `b`, `cf c b q'` whether the crossing number `c` has the
sign `b` and leaves at both or neither of its ends `0`, `1`, and `pf` whether `n` is even. Then
the entry at the code of the sequence `1, 2, 1, 2, …` of the matrix tested by the instructions
of the crossings followed by those of the phase is the Jones polynomial of the plat closure
with `e^{πi/r}` as the square root of the variable, divided by `d ^ (n - 1)`,
`d = 2 cos(π/r)`. -/
theorem testMatrix_pathInstrs_append_phaseInstrs {r : ℕ} (hr : 3 ≤ r) {n L N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * n ≤ N) (hnL : n ≤ L) (w : List (Fin (2 * n - 1) × Bool)) (hw : w.length ≤ L)
    (o : (Braid.platClosure n w).Orientation) (s : ℕ → Bool) (lf : ℕ → ℕ → Bool → ℕ)
    (cf : ℕ → Bool → Bool → ℕ) (pf : ℕ)
    (hlf : ∀ j < L, ∀ a < 2 * L, ∀ b : Bool, s (lf j a b) =
      decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b))
    (hcf : ∀ c < L, ∀ b q' : Bool, s (cf c b q') = decide (∃ h : c < w.length,
      (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q'))
    (hpf : s pf = decide (n % 2 = 0)) :
    testMatrix (innerGate r) ((N + 1) * r) s (pathInstrs r L lf ++ phaseInstrs r L cf pf)
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr))
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr)) =
      eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure n w) o) /
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) := by
  rw [testMatrix_append, testMatrix_phaseInstrs _ s (by omega) hn w hw o cf pf hcf hpf,
    testMatrix_pathInstrs hN hnL w hw s lf hlf, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, prod_reverse_opAt_pathGate_zigzag hr hN w,
    eval₂_jones_platClosure_exp r n hr hn w o, smul_eq_mul]

open Diagram LinkPoly LaurentPolynomial in
/-- **The entry tested for the imaginary part.** In the situation of
`testMatrix_pathInstrs_append_phaseInstrs`, the instructions of the crossings and of the phase
followed by those of the imaginary part, under a wire `one` that holds `true`, test at the code
of the sequence `1, 2, 1, 2, …` the number `-i` times the Jones polynomial of the plat closure
with `e^{πi/r}` as the square root of the variable, divided by `d ^ (n - 1)`. -/
theorem testMatrix_pathInstrs_append_phaseInstrs_append_imagInstrs {r : ℕ} (hr : 3 ≤ r)
    {n L N : ℕ} (hn : 1 ≤ n) (hN : 2 * n ≤ N) (hnL : n ≤ L)
    (w : List (Fin (2 * n - 1) × Bool)) (hw : w.length ≤ L)
    (o : (Braid.platClosure n w).Orientation) (s : ℕ → Bool) (lf : ℕ → ℕ → Bool → ℕ)
    (cf : ℕ → Bool → Bool → ℕ) (pf one : ℕ)
    (hlf : ∀ j < L, ∀ a < 2 * L, ∀ b : Bool, s (lf j a b) =
      decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b))
    (hcf : ∀ c < L, ∀ b q' : Bool, s (cf c b q') = decide (∃ h : c < w.length,
      (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q'))
    (hpf : s pf = decide (n % 2 = 0)) (hone : s one = true) :
    testMatrix (innerGate r) ((N + 1) * r) s
        (pathInstrs r L lf ++ phaseInstrs r L cf pf ++ imagInstrs r one)
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr))
        (vertexBits r (N + 1) (zigzagSeq r (N + 1) hr)) =
      -Complex.I * (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure n w) o) /
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)) := by
  rw [testMatrix_append, testMatrix_imagInstrs _ s (by omega) hone, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    testMatrix_pathInstrs_append_phaseInstrs hr hn hN hnL w hw o s lf cf pf hlf hcf hpf]

open Diagram LinkPoly LaurentPolynomial in
/-- **The entry tested by the copy `t` of the circuit.** Let `r ≥ 3`, and let `w` be a braid
word on `2n` strands, `n ≥ 1`, with at most `L` letters, `n ≤ L`, and `o` an orientation of its
plat closure. When the flags of the parser are those of the instance and the wire `oneWire`
holds `true`, the instructions of the copy `t` test, at the bit string `Z` that writes the
sequence `1, 2, 1, 2, …` on the walk register, the Jones polynomial of the plat closure with
`e^{πi/r}` as the square root of the variable, divided by `d ^ (n - 1)`, `d = 2 cos(π/r)`, for
the copies of the first half, and `-i` times this number for the copies of the second half. -/
theorem testMatrix_instrs {r : ℕ} (hr : 3 ≤ r) {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {o : (Braid.platClosure n w).Orientation} {L A : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L)
    (hwL : w.length ≤ L) {s : ℕ → Bool}
    (hlf : ∀ j < L, ∀ a < 2 * L, ∀ b : Bool,
      s (letterFlag L (parseBase L A + tokSize L) j a b) =
        decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b))
    (hcf : ∀ c < L, ∀ b q : Bool, s (crossFlag L (parseBase L A + tokSize L) c b q) =
      decide (∃ h : c < w.length,
        (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q))
    (hpf : s (parityFlag L (parseBase L A + tokSize L)) = decide (n % 2 = 0))
    (hone : s (oneWire L A) = true) {Z : Fin (walkSize r L) → Bool}
    (hZ : ∀ j, Z j = decide ((j : ℕ) % r = zigzagVertex ((j : ℕ) / r))) (t : ℕ) :
    testMatrix (innerGate r) (walkSize r L) s (instrs r L A t) Z Z =
      (if sampleCount L ≤ t then -Complex.I else 1) *
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)) := by
  have hZ' : Z = vertexBits r (2 * L + 1 + 1) (zigzagSeq r (2 * L + 1 + 1) hr) :=
    funext fun j => hZ j
  have hN : 2 * n ≤ 2 * L + 1 := by omega
  subst hZ'
  unfold instrs
  by_cases ht : sampleCount L ≤ t
  · rw [if_pos ht, if_pos ht]
    exact testMatrix_pathInstrs_append_phaseInstrs_append_imagInstrs hr hn hN hnL w hwL o s _ _
      _ _ hlf hcf hpf hone
  · rw [if_neg ht, if_neg ht, List.append_nil, one_mul]
    exact testMatrix_pathInstrs_append_phaseInstrs hr hn hN hnL w hwL o s _ _ _ hlf hcf hpf

end JonesApproximation
