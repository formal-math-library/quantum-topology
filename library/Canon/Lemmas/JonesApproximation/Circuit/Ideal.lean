import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.JonesApproximation.Circuit.Gates
import Canon.Lemmas.JonesApproximation.Circuit.PreState
import Canon.Lemmas.JonesApproximation.Circuit.TestMatrix
import Canon.Lemmas.JonesApproximation.Circuit.SampleCount
import Canon.Lemmas.JonesApproximation.Circuit.Uniform
import Canon.Lemmas.JonesApproximation.InstanceAnswer
import Canon.Lemmas.Quantum.Sampling.TwoParts
import Canon.Lemmas.Quantum.Wire.IdleRoute

/-!
# The circuits for the Jones polynomial solve the approximation problems

The circuit `idealCircuit r L A fs F` of `Canon.Lemmas.JonesApproximation.Circuit.Layout` ends
with a program `F` that turns the outcomes of the Hadamard tests into the answer. This file
proves that the circuits solve, with probability at least `7 / 8`, every problem on the codes of
instances (a braid word, an orientation of its plat closure, an accuracy) that such a program
answers from good samples.

* `le_measureProb_idealCircuit`: on the code of an instance, with probability at least `7 / 8`
  the frequencies of `false` among the control qubits of the two halves of the copies give the
  real and the imaginary part of the normalised value `V(e^{2πi/r}) / d ^ (n - 1)` to within
  `1 / (4 L)`, and then the first qubits hold what `F` makes of such frequencies. The proof
  removes the idle qubit and the routing (`Quantum.Wire.measureProb_route_idle`), reads the
  circuit as independent Hadamard tests (`Quantum.Wire.measureProb_samplingSteps`) of the entry
  of the path model at the walk `1, 2, 1, 2, …` (`testMatrix_instrs`), and applies Chebyshev's
  inequality to the two halves of the copies (`Quantum.sum_mul_prod_two_parts_ge`).
* `solvedWith_of_postProgram`: the resulting statement in the form of
  `Complexity.InBQP.SolvedWith`, over the eight gates `algGate r`, for a family of programs
  `F L` computed in polynomial time.
-/

namespace JonesApproximation

open Quantum Quantum.Wire Complexity LinkPoly LaurentPolynomial

/-- The number of the wires `base + t * stride` with `lo ≤ t < lo + K` that hold `false`, as the
number of elements of a set of indices. -/
theorem falseCount_eq_card (s : ℕ → Bool) (base stride : ℕ) {N lo K : ℕ} (h : lo + K ≤ N) :
    falseCount s (base + lo * stride) stride K =
      (Finset.univ.filter fun t : Fin N =>
        lo ≤ (t : ℕ) ∧ (t : ℕ) < lo + K ∧ s (base + t * stride) = false).card := by
  induction K with
  | zero =>
    rw [falseCount, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    omega
  | succ K ih =>
    rw [falseCount, ih (by omega)]
    have hlt : lo + K < N := by omega
    by_cases hs : s (base + lo * stride + K * stride) = true
    · rw [if_pos hs, add_zero]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show (t : ℕ) < (lo + K) + 1 by omega) with h4 | h4
        · exact h4
        · rw [h4, add_mul, ← add_assoc, hs] at h3
          exact absurd h3 (by simp)
    · rw [if_neg hs]
      have hs' : s (base + lo * stride + K * stride) = false := by simpa using hs
      have hnot : (⟨lo + K, hlt⟩ : Fin N) ∉ Finset.univ.filter fun t : Fin N =>
          lo ≤ (t : ℕ) ∧ (t : ℕ) < lo + K ∧ s (base + t * stride) = false := by
        simp
      rw [← Finset.card_insert_of_notMem hnot]
      congr 1
      ext t
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · refine ⟨by simp, by simp, ?_⟩
          rw [← hs']
          congr 1
          simp only []
          ring
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show (t : ℕ) < (lo + K) + 1 by omega) with h4 | h4
        · exact Or.inr ⟨h1, h4, h3⟩
        · exact Or.inl (Fin.ext h4)

/-- The first `A` outcomes of a register of at least `A` qubits. -/
theorem take_ofFn_eq_map_range {m A : ℕ} (hA : A ≤ m) (y : Fin m → Bool) :
    (List.ofFn y).take A = (List.range A).map fun i => extend y i := by
  apply List.ext_getElem
  · simp [hA]
  · intro i h1 h2
    have hi : i < A := by simpa using h2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range,
      extend_of_lt y (by omega)]

section Steps

variable {r L A fs : ℕ}

/-- The wires of the program that writes the answer come before the idle qubit. -/
theorem fmtBase_add_le_zeroWire (r L A fs : ℕ) : fmtBase r L A + fs ≤ zeroWire r L A fs := by
  have h0 : sampleCount L ≤ 1024 * (L * L) + 256 := by
    have h1 := sampleCount_add_one L
    have h2 := two_pow_sampleExp_le L
    omega
  have h1 : 2 * sampleCount L * (walkSize r L + 1) ≤
      2 * (1024 * (L * L) + 256) * (walkSize r L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [fmtBase, zeroWire]
  omega

/-- The idle qubit is a qubit of the circuit. -/
theorem zeroWire_lt_qubitCount (r L A fs : ℕ) : zeroWire r L A fs < qubitCount r L A fs := by
  simp only [qubitCount, benchBase]
  omega

/-- The number of qubits of the inner gates is at most `3 * r`. -/
theorem innerGate_fst_le (r : ℕ) (i : Fin 8) : (innerGate r i).1 ≤ 3 * r := by
  unfold innerGate
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact Nat.zero_le _

/-- The instructions of the Hadamard tests are steps of the doubly controlled inner gates on
valid wires of the walk register, controlled by wires before the copies. -/
theorem forall_mem_instrs_coreGate (hr : 3 ≤ r) :
    ∀ t < 2 * sampleCount L, ∀ x ∈ instrs r L A t,
      coreGate r x.1 = ctrlGate (ctrlGate (innerGate r x.1)) ∧
      IsValid (innerGate r x.1).1 (walkSize r L) x.2.2 ∧ x.2.1 < qubitCount r L A fs ∧
      (x.2.1 < copyBase L A ∨
        copyBase L A + 2 * sampleCount L * (walkSize r L + 1) ≤ x.2.1) := by
  intro t _ x hx
  obtain ⟨h1, h2, h3⟩ := forall_mem_instrs A hr t x hx
  have h5 : 5 ≤ x.1 := by
    rcases h1 with h | h | h <;> rw [h] <;> decide
  have h4 := fmtBase_add_le_zeroWire r L A fs
  refine ⟨coreGate_of_le r h5, h2, ?_, Or.inl h3⟩
  simp only [qubitCount, benchBase]
  simp only [fmtBase] at h4
  omega

/-- Every step of the circuit is a step of a gate of `coreGate r` on valid wires before the idle
qubit, its gate over `algGate r` is that gate with an idle qubit, and it fits on the bench. -/
theorem forall_mem_wireSteps (hr : 3 ≤ r) (hL : 2 ≤ L) {F : List (List ℕ)}
    (hF : ∀ op ∈ F, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < fmtBase r L A + fs) :
    ∀ s ∈ wireSteps r L A F, algGate r s.1 = idleGate (coreGate r s.1) ∧
      IsValid (coreGate r s.1).1 (qubitCount r L A fs) s.2 ∧
      (∀ a ∈ s.2, a < zeroWire r L A fs) ∧
      benchBase r L A fs + (coreGate r s.1).1 + 2 ≤ qubitCount r L A fs := by
  have hzw := fmtBase_add_le_zeroWire r L A fs
  have hzm := zeroWire_lt_qubitCount r L A fs
  have hfmt : fmtBase r L A = copyBase L A + 2 * sampleCount L * (walkSize r L + 1) := rfl
  have hop : ∀ op : List ℕ, op ≠ [] → op.length ≤ 3 → op.Nodup →
      (∀ i ∈ op, i < zeroWire r L A fs) →
      algGate r (opIndex op.length) = idleGate (coreGate r (opIndex op.length)) ∧
      IsValid (coreGate r (opIndex op.length)).1 (qubitCount r L A fs) op ∧
      (∀ a ∈ op, a < zeroWire r L A fs) ∧
      benchBase r L A fs + (coreGate r (opIndex op.length)).1 + 2 ≤ qubitCount r L A fs := by
    intro op h1 h2 h3 h4
    obtain ⟨k, hk⟩ : ∃ k, op.length = k + 1 :=
      ⟨op.length - 1, by have := List.length_pos_iff.2 h1; omega⟩
    have hk3 : k < 3 := by omega
    have hcore : coreGate r (opIndex (k + 1)) = mcxGate k := by
      interval_cases k <;> rfl
    have hne : opIndex (k + 1) ≠ 3 := by
      interval_cases k <;> decide
    rw [hk, hcore]
    refine ⟨by rw [algGate_of_ne r hne, hcore], ⟨hk, h3, fun a ha => (h4 a ha).trans hzm⟩, h4, ?_⟩
    show benchBase r L A fs + (k + 1) + 2 ≤ qubitCount r L A fs
    simp only [qubitCount]
    omega
  have hcb : ∀ t < 2 * sampleCount L,
      copyBase L A + t * (walkSize r L + 1) + (walkSize r L + 1) ≤ fmtBase r L A := by
    intro t ht
    have h1 : (t + 1) * (walkSize r L + 1) ≤ 2 * sampleCount L * (walkSize r L + 1) :=
      Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h1
    omega
  refine forall_mem_samplingSteps _ _ _ _ _ _ _ _ _ (fun op hop' => ?_) (fun op hop' => ?_)
    (fun t ht => ?_) (fun t ht x hx => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := forall_mem_preOps A hr hL op hop'
    exact hop op h1 h2 h3 fun i hi => by have := h4 i hi; omega
  · obtain ⟨h1, h2, h3, h4⟩ := hF op hop'
    exact hop op h1 h2 h3 fun i hi => by have := h4 i hi; omega
  · have h1 := hcb t ht
    refine ⟨algGate_of_ne r (show (4 : Fin 8) ≠ 3 by decide), ?_, ?_, ?_⟩
    · rw [coreGate_four]
      exact ⟨rfl, List.nodup_singleton _, fun a ha => by
        rw [List.mem_singleton] at ha
        omega⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      omega
    · rw [coreGate_four]
      show benchBase r L A fs + 1 + 2 ≤ qubitCount r L A fs
      simp only [qubitCount]
      omega
  · obtain ⟨h1, h2, h3⟩ := forall_mem_instrs A hr t x hx
    have h5 : 5 ≤ x.1 := by
      rcases h1 with h | h | h <;> rw [h] <;> decide
    have hne : x.1 ≠ 3 := by
      rcases h1 with h | h | h <;> rw [h] <;> decide
    have hcop : copyBase L A + 2 * sampleCount L * (walkSize r L + 1) ≤ qubitCount r L A fs := by
      omega
    have h6 := hcb t ht
    have hv := isValid_instrStep hcop ⟨t, ht⟩ h2 (c := x.2.1) (by omega) (Or.inl h3)
    have harity : (coreGate r x.1).1 = (innerGate r x.1).1 + 1 + 1 := by
      rw [coreGate_of_le r h5]
      rfl
    show algGate r x.1 = idleGate (coreGate r x.1) ∧
      IsValid (coreGate r x.1).1 (qubitCount r L A fs)
        (x.2.1 :: (copyBase L A + t * (walkSize r L + 1)) ::
          x.2.2.map fun j => copyBase L A + t * (walkSize r L + 1) + 1 + j) ∧
      (∀ a ∈ x.2.1 :: (copyBase L A + t * (walkSize r L + 1)) ::
          x.2.2.map fun j => copyBase L A + t * (walkSize r L + 1) + 1 + j,
        a < zeroWire r L A fs) ∧
      benchBase r L A fs + (coreGate r x.1).1 + 2 ≤ qubitCount r L A fs
    refine ⟨algGate_of_ne r hne, ?_, ?_, ?_⟩
    · rw [harity]
      exact hv
    · intro a ha
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | rfl | ⟨j, hj, rfl⟩
      · omega
      · omega
      · have := h2.2.2 j hj
        omega
    · rw [harity]
      have := innerGate_fst_le r x.1
      simp only [qubitCount]
      omega

end Steps

section Instance

variable {r : ℕ} {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
  {o : (Braid.platClosure n w).Orientation} {M L A fs : ℕ}

/-- **The circuit on an instance.** Let `r ≥ 3`, and let the input be the code, of length `L`,
of an instance made of a braid word `w` on `2n` strands, `n ≥ 1`, an orientation `o` of its plat
closure and a number `M`. Let `z` be the Jones polynomial of the plat closure with `e^{πi/r}` as
the square root of the variable, divided by `d ^ (n - 1)`, `d = 2 cos(π/r)`. Let `F` be a
program whose wires come before `fmtBase r L A + fs`, and `S` a set of strings of `A` bits such
that `F` leaves a string of `S` on the first `A` wires whenever it starts from a state that
agrees with the state after the first program outside the copies and in which the frequencies
of `false` among the control qubits of the two halves of the copies give the real and the
imaginary part of `z` to within `1 / (4 L)`. Then the first `A` outcomes of the circuit with
the program `F` form a string of `S` with probability at least `7 / 8`. -/
theorem le_measureProb_idealCircuit (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hx : (instanceCode n w o M).length = L) {m : ℕ} (hm : m = qubitCount r L A fs)
    (F : List (List ℕ))
    (hF : ∀ op ∈ F, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < fmtBase r L A + fs)
    (S : Set (List Bool))
    (hS : ∀ s : ℕ → Bool,
      (∀ i, i < copyBase L A ∨ fmtBase r L A ≤ i →
        s i = preState r L A (instanceCode n w o M) i) →
      |2 * (falseCount s (copyBase L A) (walkSize r L + 1) (sampleCount L) : ℝ) /
          sampleCount L - 1 -
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)).re| < 1 / (4 * L) →
      |2 * (falseCount s (copyBase L A + sampleCount L * (walkSize r L + 1)) (walkSize r L + 1)
            (sampleCount L) : ℝ) / sampleCount L - 1 -
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)).im| < 1 / (4 * L) →
      ((List.range A).map fun i => runOps F s i) ∈ S) :
    1 - 1 / 8 ≤ measureProb (circuitMatrix (algGate r) m (idealCircuit r L A fs F))
      (fun i => (instanceCode n w o M).getD i false) {y | (List.ofFn y).take A ∈ S} := by
  classical
  subst hm
  obtain ⟨hL, -, hnum⟩ := instanceNumbers_le hx
  have hnL : n ≤ L := hnum n (by simp [instanceNumbers])
  have hwL : w.length ≤ L := hnum w.length (by simp [instanceNumbers])
  -- sizes
  have hTge : 256 * L ^ 2 ≤ sampleCount L := mul_sq_le_sampleCount L
  have hfmt : fmtBase r L A = copyBase L A + 2 * sampleCount L * (walkSize r L + 1) := rfl
  have hzw : fmtBase r L A + fs ≤ zeroWire r L A fs := fmtBase_add_le_zeroWire r L A fs
  have hzm : zeroWire r L A fs < qubitCount r L A fs := zeroWire_lt_qubitCount r L A fs
  have hcop : copyBase L A + 2 * sampleCount L * (walkSize r L + 1) ≤ qubitCount r L A fs := by
    rw [← hfmt]
    omega
  have hLbase : L + A ≤ copyBase L A := by
    simp only [copyBase]
    omega
  set x := instanceCode n w o M with hxdef
  set T := sampleCount L with hT
  set q := walkSize r L with hq
  set base := copyBase L A with hbase
  set zv : ℂ := eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
      (jones (Braid.platClosure n w) o) / ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)
    with hzv
  set m := qubitCount r L A fs with hmdef
  -- the input
  set x₀ : Fin m → Bool := fun i => x.getD i false with hx₀
  have hLm : L ≤ m := by omega
  have hext : extend x₀ = fun i => x.getD i false := by
    funext i
    by_cases hi : i < m
    · rw [extend_of_lt _ hi]
    · rw [extend_of_le _ (by omega), List.getD_eq_default _ _ (by omega)]
  -- validity of the steps
  have hsteps := forall_mem_wireSteps (A := A) (fs := fs) hr hL hF
  have hI := forall_mem_instrs_coreGate (L := L) (A := A) (fs := fs) hr
  have hP : ∀ op ∈ preOps r L A, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < m := by
    intro op hop
    obtain ⟨h1, h2, h3, h4⟩ := forall_mem_preOps A hr hL op hop
    exact ⟨h1, h2, h3, fun a ha => by have := h4 a ha; omega⟩
  have hF' : ∀ op ∈ F, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < m := by
    intro op hop
    obtain ⟨h1, h2, h3, h4⟩ := hF op hop
    exact ⟨h1, h2, h3, fun a ha => by have := h4 a ha; omega⟩
  have hFnd : ∀ op ∈ F, op.Nodup ∧ ∀ a ∈ op, a < m := fun op hop =>
    ⟨(hF' op hop).2.2.1, (hF' op hop).2.2.2⟩
  -- the circuit over the gates without the idle qubit
  have hroute := measureProb_route_idle (algGate r) (coreGate r) (3 : Fin 8)
    (n := m) (z := zeroWire r L A fs) (B := benchBase r L A fs)
    (fun p hp => stepMatrix_algGate_three r (by omega)) hzm (Nat.lt_succ_self _)
    (wireSteps r L A F) hsteps x₀
    (List.getD_eq_default _ _ (by rw [hx]; show L ≤ zeroWire r L A fs; omega))
  rw [idealCircuit, hroute]
  -- the state after the first program
  have hs₁ : extend (opsFun m (preOps r L A) x₀) = preState r L A x := by
    rw [extend_opsFun (fun op hop => (hP op hop).2.2.2), hext]
    rfl
  have hs₁' : ∀ i : Fin m, opsFun m (preOps r L A) x₀ i = preState r L A x i := fun i => by
    rw [← hs₁, extend_val]
  -- the two events
  set ε : ℝ := 1 / (8 * L) with hε
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hεpos : 0 < ε := by positivity
  have h2ε : 2 * ε = 1 / (4 * L) := by
    rw [hε]
    field_simp
    ring
  set good : (Fin (2 * T) → Bool) → Prop := fun b =>
    |(2 * ((Finset.univ.filter fun t : Fin (2 * T) => (t : ℕ) < T ∧ b t = false).card : ℝ) / T
        - 1) - zv.re| < 2 * ε ∧
    |(2 * ((Finset.univ.filter fun t : Fin (2 * T) => T ≤ (t : ℕ) ∧ b t = false).card : ℝ) / T
        - 1) - zv.im| < 2 * ε with hgood
  set Fb : (Fin (2 * T) → Bool) → ℝ := fun b => if good b then 1 else 0 with hFbdef
  have hprob := measureProb_samplingSteps (coreGate r) (innerGate r) opIndex
    (fun k hk => by interval_cases k <;> rfl) (coreGate_four r) hcop (preOps r L A) F hP hF'
    (instrs r L A) hI x₀
    (fun t => by
      rw [hs₁', copyWire_val]
      exact preState_control A hr hx t.2)
    ({y | (List.ofFn y).take A ∈ S} ∩
      {y | good fun t => opsFun m F.reverse y (copyWire hcop t 0)}) Fb
    (by
      intro y hy
      have hrev : (fun t => opsFun m F.reverse (opsFun m F y) (copyWire hcop t 0)) =
          fun t => y (copyWire hcop t 0) := by
        rw [opsFun_reverse_opsFun hFnd]
      by_cases hg : good fun t => y (copyWire hcop t 0)
      · have hmem : y ∈ opsFun m F ⁻¹' ({y | (List.ofFn y).take A ∈ S} ∩
            {y | good fun t => opsFun m F.reverse y (copyWire hcop t 0)}) := by
          refine ⟨?_, ?_⟩
          · show (List.ofFn (opsFun m F y)).take A ∈ S
            have hAm : A ≤ m := by omega
            rw [take_ofFn_eq_map_range hAm, extend_opsFun (fun op hop => (hF' op hop).2.2.2)]
            have hag : ∀ i, i < copyBase L A ∨ fmtBase r L A ≤ i →
                extend y i = preState r L A x i := by
              intro i hi
              by_cases him : i < m
              · rw [extend_of_lt _ him, hy ⟨i, him⟩ (by simpa [hfmt] using hi), hs₁']
              · rw [extend_of_le _ (by omega),
                  preState_of_fmtBase_le A hr hx (by omega)]
            have hb : ∀ t : Fin (2 * T), y (copyWire hcop t 0) =
                extend y (base + t * (q + 1)) := fun t => by
              rw [extend_of_lt _
                (by have := (copyWire hcop t 0).2; simpa [copyWire_val] using this)]
              rfl
            have hg' := hg
            rw [hgood] at hg'
            refine hS (extend y) hag ?_ ?_
            · have h1 := falseCount_eq_card (extend y) base (q + 1) (N := 2 * T) (lo := 0)
                (K := T) (by omega)
              rw [zero_mul, add_zero] at h1
              have hc1 : (Finset.univ.filter fun t : Fin (2 * T) => 0 ≤ (t : ℕ) ∧
                  (t : ℕ) < 0 + T ∧ extend y (base + t * (q + 1)) = false) =
                  Finset.univ.filter fun t : Fin (2 * T) =>
                    (t : ℕ) < T ∧ y (copyWire hcop t 0) = false := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb, zero_add,
                  Nat.zero_le]
              rw [h1, hc1, ← h2ε]
              exact hg'.1
            · have h1 := falseCount_eq_card (extend y) base (q + 1) (N := 2 * T) (lo := T)
                (K := T) (by omega)
              have hc1 : (Finset.univ.filter fun t : Fin (2 * T) => T ≤ (t : ℕ) ∧
                  (t : ℕ) < T + T ∧ extend y (base + t * (q + 1)) = false) =
                  Finset.univ.filter fun t : Fin (2 * T) =>
                    T ≤ (t : ℕ) ∧ y (copyWire hcop t 0) = false := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb]
                have := t.2
                constructor
                · rintro ⟨h1, -, h3⟩
                  exact ⟨h1, h3⟩
                · rintro ⟨h1, h3⟩
                  exact ⟨h1, by omega, h3⟩
              rw [h1, hc1, ← h2ε]
              exact hg'.2
          · show good fun t => opsFun m F.reverse (opsFun m F y) (copyWire hcop t 0)
            rw [hrev]
            exact hg
        rw [Set.indicator_of_mem hmem, Pi.one_apply, hFbdef]
        simp only [if_pos hg]
      · have hmem : y ∉ opsFun m F ⁻¹' ({y | (List.ofFn y).take A ∈ S} ∩
            {y | good fun t => opsFun m F.reverse y (copyWire hcop t 0)}) := by
          rintro ⟨-, h2⟩
          apply hg
          have h3 : good fun t => opsFun m F.reverse (opsFun m F y) (copyWire hcop t 0) := h2
          rwa [hrev] at h3
        rw [Set.indicator_of_notMem hmem, hFbdef]
        simp only [if_neg hg])
  -- the entries tested by the copies
  have hentry : ∀ t : Fin (2 * T),
      testMatrix (innerGate r) q (extend (opsFun m (preOps r L A) x₀)) (instrs r L A t)
        (fun j => opsFun m (preOps r L A) x₀ (copyWire hcop t j.succ))
        (fun j => opsFun m (preOps r L A) x₀ (copyWire hcop t j.succ)) =
      (if T ≤ (t : ℕ) then -Complex.I else 1) * zv := by
    intro t
    rw [hs₁]
    refine testMatrix_instrs hr hn hnL hwL
      (fun j hj a ha b => preState_letterFlag A hr hx hj ha b)
      (fun c hc b q' => preState_crossFlag A hr hx hc b q')
      (preState_parityFlag A hr hx) (preState_oneWire A hr hx) (fun j => ?_) t
    rw [hs₁', copyWire_val, Fin.val_succ, Nat.add_comm (j : ℕ) 1, ← Nat.add_assoc]
    exact preState_walk A hr hx t.2 j.2
  have hre : ∀ t : Fin (2 * T),
      (testMatrix (innerGate r) q (extend (opsFun m (preOps r L A) x₀)) (instrs r L A t)
        (fun j => opsFun m (preOps r L A) x₀ (copyWire hcop t j.succ))
        (fun j => opsFun m (preOps r L A) x₀ (copyWire hcop t j.succ))).re =
      if (t : ℕ) < T then zv.re else zv.im := by
    intro t
    rw [hentry t]
    by_cases ht : (t : ℕ) < T
    · rw [if_neg (by omega), if_pos ht, one_mul]
    · rw [if_pos (by omega), if_neg ht]
      simp
  simp only [hre] at hprob
  -- the value has absolute value at most one
  have hTpos : 0 < T := by
    have : 0 < L ^ 2 := by positivity
    omega
  have hzv1 : ‖zv‖ ≤ 1 := by
    have h0 := hentry ⟨0, by omega⟩
    rw [if_neg (by simp; omega), one_mul] at h0
    rw [← h0]
    exact entry_norm_bound_of_unitary (testMatrix_mem_unitaryGroup _ _ _ _) _ _
  have hx₁ : |zv.re| ≤ 1 := (Complex.abs_re_le_norm zv).trans hzv1
  have hx₂ : |zv.im| ≤ 1 := (Complex.abs_im_le_norm zv).trans hzv1
  have hcheb := sum_mul_prod_two_parts_ge hTpos hx₁ hx₂ hεpos Fb
    (fun b => by rw [hFbdef]; simp only; split_ifs <;> norm_num)
    (fun b h1 h2 => by rw [hFbdef]; simp only; rw [if_pos ⟨h1, h2⟩])
  have hbound : (1 : ℝ) - 1 / 8 ≤ 1 - 1 / (2 * T * ε ^ 2) := by
    have hT' : (256 : ℝ) * L ^ 2 ≤ T := by exact_mod_cast hTge
    have hTp : (0 : ℝ) < T := by exact_mod_cast hTpos
    rw [hε]
    have h3 : (1 : ℝ) / (2 * T * (1 / (8 * L)) ^ 2) = 32 * L ^ 2 / T := by
      field_simp
      ring
    rw [h3]
    have h4 : (32 : ℝ) * L ^ 2 / T ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hTp (by norm_num)]
      linarith
    linarith
  calc (1 : ℝ) - 1 / 8 ≤ 1 - 1 / (2 * T * ε ^ 2) := hbound
    _ ≤ _ := hcheb
    _ = _ := hprob.symm
    _ ≤ _ := CircuitAcceptance.measureProb_mono _ _ Set.inter_subset_left

end Instance

/-- **The circuits for the Jones polynomial solve the problems that their last program
answers.** Let `r ≥ 3`, and let `F L` be, for every length `L` of the input, a program on the
`fsz L` wires from `fmtBase r L (alen L)` on, computed in polynomial time from `L` in unary,
where `alen` and `fsz` are polynomials. Suppose that on the code, of length `L`, of an instance
made of a braid word `w` on `2n` strands, `n ≥ 1`, an orientation `o` of its plat closure and a
number `M ≥ 1`, the program `F L` leaves on the first `alen L` wires a string with the property
`Q n w o M` whenever it starts from a state `s` of this kind: the first `L` wires hold the
input, the wires up to `oneWire` hold `false`, `oneWire` holds `true`, the wires of the parser
hold what the parser leaves, the wires from `fmtBase` on hold `false`, and the frequencies of
`false` among the control qubits of the first and of the second half of the copies give the
real and the imaginary part of `z` to within `1 / (4 L)`, where `z` is the Jones polynomial of
the plat closure with `e^{πi/r}` as the square root of the variable, divided by `d ^ (n - 1)`,
`d = 2 cos(π/r)`. Then the problem whose valid answers on the code of an instance are the
strings with the property `Q` is solved with probability at least `7 / 8` by a polynomial-time
uniform family of circuits over the gates `algGate r`. -/
theorem solvedWith_of_postProgram {r : ℕ} (hr : 3 ≤ r) (alen fsz : Polynomial ℕ)
    (F : ℕ → List (List ℕ)) (hFpoly : PolyTime fun u : List Unit => F u.length)
    (hFops : ∀ L, ∀ op ∈ F L, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧
      ∀ i ∈ op, i < fmtBase r L (alen.eval L) + fsz.eval L)
    (Q : (n : ℕ) → (w : List (Fin (2 * n - 1) × Bool)) →
      (Braid.platClosure n w).Orientation → ℕ → List Bool → Prop)
    (hFQ : ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
      (o : (Braid.platClosure n w).Orientation) (M : ℕ), 1 ≤ n → 1 ≤ M → ∀ L A : ℕ,
      (instanceCode n w o M).length = L → alen.eval L = A → ∀ s : ℕ → Bool,
      (∀ i < L, s i = (instanceCode n w o M).getD i false) →
      (∀ i, L ≤ i → i < oneWire L A → s i = false) → s (oneWire L A) = true →
      (∀ i, parseBase L A ≤ i → i < copyBase L A →
        s i = runOps (parseOps L (parseBase L A))
          (fun i => (instanceCode n w o M).getD i false) i) →
      (∀ i, fmtBase r L A ≤ i → s i = false) →
      |2 * (falseCount s (copyBase L A) (walkSize r L + 1) (sampleCount L) : ℝ) /
          sampleCount L - 1 -
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)).re| < 1 / (4 * L) →
      |2 * (falseCount s (copyBase L A + sampleCount L * (walkSize r L + 1)) (walkSize r L + 1)
            (sampleCount L) : ℝ) / sampleCount L - 1 -
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)).im| < 1 / (4 * L) →
      Q n w o M ((List.range A).map fun i => runOps (F L) s i)) :
    InBQP.SolvedWith (algGate r) (1 - 1 / 8) fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M → Q n w o M y := by
  set rest : Polynomial ℕ := 1 + (Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 + 19 * Polynomial.X + 5) +
    2 * (1024 * (Polynomial.X * Polynomial.X) + 256) *
      ((2 * Polynomial.X + 2) * Polynomial.C r + 1) + fsz + 1 + Polynomial.C (3 * r + 4)
    with hrest
  have hcount : ∀ L : ℕ, L + (alen + rest).eval L =
      qubitCount r L (alen.eval L) (fsz.eval L) := by
    intro L
    simp only [hrest, qubitCount, benchBase, zeroWire, copyBase, walkSize, parseSize_eq,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C]
    ring
  refine ⟨alen + rest, Polynomial.X + rest,
    fun L => idealCircuit r L (alen.eval L) (fsz.eval L) (F L), fun L => ?_, ?_, fun x => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  · exact inFP_idealCircuit r alen fsz F hFpoly fun L op hop => (hFops L op hop).2.1
  · have hA : x.length + (alen + rest).eval x.length - (Polynomial.X + rest).eval x.length =
        alen.eval x.length := by
      simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega
    rw [hA]
    by_cases hinst : ∃ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
        (o : (Braid.platClosure n w).Orientation) (M : ℕ), 1 ≤ n ∧ 1 ≤ M ∧
        x = instanceCode n w o M
    · obtain ⟨n, w, o, M, hn, hM, rfl⟩ := hinst
      have h := le_measureProb_idealCircuit (w := w) (o := o) (M := M) hr hn rfl (hcount _) (F _)
        (hFops _) {y : List Bool | ∀ (n' : ℕ) (w' : List (Fin (2 * n' - 1) × Bool))
          (o' : (Braid.platClosure n' w').Orientation) (M' : ℕ), 1 ≤ n' → 1 ≤ M' →
          instanceCode n w o M = instanceCode n' w' o' M' → Q n' w' o' M' y} ?_
      · exact h
      intro s hs h1 h2 n' w' o' M' hn' hM' heq
      obtain ⟨-, hnn, hj⟩ := instanceCode_eq_instanceCode heq
      have hz : eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n' w') o') /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n' - 1) =
          eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) := by
        rw [← hj, ← hnn]
      have key := hFQ n' w' o' M' hn' hM' (instanceCode n w o M).length
        (alen.eval (instanceCode n w o M).length) (by rw [← heq]) rfl s
      rw [← heq, hz] at key
      set L := (instanceCode n w o M).length with hL
      set A := alen.eval L with hAdef
      have hbase : L + A + 1 ≤ copyBase L A := by
        simp only [copyBase]
        omega
      refine key (fun i hi => ?_) (fun i hi hi' => ?_) ?_ (fun i hi hi' => ?_) (fun i hi => ?_)
        h1 h2
      · rw [hs i (Or.inl (by omega)), preState_of_lt A hr rfl hi]
      · rw [hs i (Or.inl (by simp only [oneWire] at hi'; omega)),
          preState_of_lt_oneWire A hr rfl hi hi']
      · rw [hs _ (Or.inl (by simp only [oneWire]; omega)), preState_oneWire A hr rfl]
      · rw [hs i (Or.inl hi'), preState_of_lt_copyBase A hr rfl hi hi']
      · rw [hs i (Or.inr hi), preState_of_fmtBase_le A hr rfl hi]
    · have huniv : {y : Fin (x.length + (alen + rest).eval x.length) → Bool |
          ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
            (o : (Braid.platClosure n w).Orientation) (M : ℕ), 1 ≤ n → 1 ≤ M →
            x = instanceCode n w o M →
            Q n w o M ((List.ofFn y).take (alen.eval x.length))} = Set.univ := by
        refine Set.eq_univ_of_forall fun y n w o M hn hM hx => ?_
        exact absurd ⟨n, w, o, M, hn, hM, hx⟩ hinst
      rw [huniv, CircuitAcceptance.measureProb_univ_eq_one
        (CircuitAcceptance.circuitMatrix_mem_unitaryGroup _ _)]
      norm_num

end JonesApproximation
