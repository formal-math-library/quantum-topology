import Canon.Complexity.BQP
import Canon.Lemmas.Complexity.CircuitAcceptance.Basics
import Canon.Lemmas.Complexity.KarpPost
import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.JonesApproximation.AnswerBound
import Canon.Lemmas.JonesApproximation.BlockWord
import Canon.Lemmas.JonesApproximation.EncodedPlat
import Canon.Lemmas.JonesApproximation.InputGates
import Canon.Lemmas.JonesApproximation.PlatFormula.Main
import Canon.Lemmas.JonesApproximation.PostProcess
import Canon.Lemmas.JonesApproximation.QueryAmplitude
import Canon.Lemmas.JonesApproximation.Reduction

/-!
# The reduction of a promise problem of BQP to the Jones polynomial of a plat closure

The pieces of the proof that every promise problem of bounded-error quantum polynomial time
reduces to the additive approximation of the Jones polynomial of a plat closure, around the
reduction function `JonesApproximation.reduction`.

* `JonesApproximation.exists_pos_and_le_measureProb`: an answer of one bit that is found with
  positive probability is the first bit of the register.
* `JonesApproximation.polyFun_reduction`: the reduction is computed in polynomial time.
* `JonesApproximation.exists_wordCode_eq_reduction`: the value of the reduction is the code of a
  braid word, whose letters are those of the word `P⁻¹ L P` of the encoded circuit.
* `JonesApproximation.postProcess_of_window`: every answer in the window of the query decides
  the circuit.
* `JonesApproximation.isBQPHard_window`: the additive approximation of the Jones polynomial of a
  plat closure, with a window of constant accuracy, is BQP-hard.
-/

namespace JonesApproximation

open Complexity Quantum JonesRep

/-! ### The promise -/

/-- If the first bits of a string of measured bits form a word of one letter, the register has a
first qubit and the letter is its bit. -/
theorem exists_pos_of_take_ofFn_eq_singleton {q m : ℕ} {y : Fin q → Bool} {b : Bool}
    (h : (List.ofFn y).take m = [b]) : ∃ hq : 0 < q, y ⟨0, hq⟩ = b := by
  cases q with
  | zero => simp at h
  | succ q =>
    refine ⟨Nat.succ_pos q, ?_⟩
    cases m with
    | zero => simp at h
    | succ m =>
      rw [List.ofFn_succ, List.take_succ_cons] at h
      exact (List.cons.inj h).1

/-- If a set of outcomes all of which have the first bit `b` has positive probability, then the
register has a first qubit and its bit is `b` with at least that probability. -/
theorem exists_pos_and_le_measureProb {q : ℕ} (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (x₀ : Fin q → Bool) {A : Set (Fin q → Bool)} {b : Bool} {θ : ℝ} (hθ : 0 < θ)
    (hA : ∀ y ∈ A, ∃ hq : 0 < q, y ⟨0, hq⟩ = b) (h : θ ≤ measureProb U x₀ A) :
    ∃ hq : 0 < q, θ ≤ measureProb U x₀ {y | y ⟨0, hq⟩ = b} := by
  by_cases hq : 0 < q
  · refine ⟨hq, h.trans (CircuitAcceptance.measureProb_mono U x₀ fun y hy => ?_)⟩
    obtain ⟨_, hb⟩ := hA y hy
    exact hb
  · have hempty : A = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hq (hA y hy).1
    rw [hempty] at h
    have h0 : measureProb U x₀ ∅ = 0 := by simp [measureProb]
    rw [h0] at h
    exact absurd h (not_le.2 hθ)

/-- The two probabilities of a promise problem decided with probability at least `2/3`: if the
outcomes whose first bits form the right answer have probability at least `2/3`, then the
register has a first qubit, which is found in the state `1` with probability at least `2/3` on a
yes-instance and at most `1/3` on a no-instance. -/
theorem measureProb_first_of_promise {N : ℕ} (G : Fin N → Gate) {q m : ℕ} (c : List (Fin N × ℕ))
    (x₀ : Fin q → Bool) {yes no : Prop}
    (h : 1 - 1 / 3 ≤ measureProb (circuitMatrix G q c) x₀
      {y | (yes → (List.ofFn y).take m = [true]) ∧ (no → (List.ofFn y).take m = [false])}) :
    (yes → ∃ hq : 0 < q, 2 / 3 ≤ measureProb (circuitMatrix G q c) x₀ {y | y ⟨0, hq⟩ = true}) ∧
      (no → ∃ hq : 0 < q,
        measureProb (circuitMatrix G q c) x₀ {y | y ⟨0, hq⟩ = true} ≤ 1 / 3) := by
  have hθ : (0 : ℝ) < 1 - 1 / 3 := by norm_num
  constructor
  · intro hyes
    obtain ⟨hq, hle⟩ := exists_pos_and_le_measureProb (circuitMatrix G q c) x₀ (b := true) hθ
      (fun y hy => exists_pos_of_take_ofFn_eq_singleton (hy.1 hyes)) h
    exact ⟨hq, by linarith⟩
  · intro hno
    obtain ⟨hq, hle⟩ := exists_pos_and_le_measureProb (circuitMatrix G q c) x₀ (b := false) hθ
      (fun y hy => exists_pos_of_take_ofFn_eq_singleton (hy.2 hno)) h
    refine ⟨hq, ?_⟩
    have hcompl : {y : Fin q → Bool | y ⟨0, hq⟩ = false} = {y | y ⟨0, hq⟩ = true}ᶜ := by
      ext y
      simp
    rw [hcompl, CircuitAcceptance.measureProb_compl
      (CircuitAcceptance.circuitMatrix_unitary G q c)] at hle
    linarith

/-! ### The reduction function -/

/-- The reduction is computed in polynomial time by a machine, when the circuits of the family
are written in polynomial time and the block words are computed in polynomial time from the
accuracy in unary. -/
theorem polyFun_reduction {K : ℕ} (k : ℕ) (G : Fin K → Gate) {δ : ℕ → List (Fin K × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) (a : Polynomial ℕ)
    {d : Fin (K + 1) → ℕ} (comp : ∀ i, ℕ → List (Fin (d i) × Bool))
    (hcomp : ∀ i, PolyTime fun l : List Unit => comp i l.length) {e : ℕ}
    (lw : ℕ → List (Fin e × Bool)) (hlw : PolyTime fun l : List Unit => lw l.length) :
    PolyFun (reduction k G δ a (fun i m => natWord (comp i m)) fun m => natWord (lw m)) := by
  have hval : ∀ n : ℕ, PolyTime fun w : List (Fin n × Bool) => unaryWord (natWord w) := by
    intro n
    have h₁ : PolyTime fun i : Fin n => List.replicate (i : ℕ) () := PolyTime.of_fin _
    have h₂ : PolyTime fun p : List (Fin n × Bool) × Fin n × Bool =>
        (List.replicate (p.2.1 : ℕ) (), p.2.2) :=
      (h₁.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk (PolyTime.snd'.comp PolyTime.snd')
    have h₃ : PolyTime fun w : List (Fin n × Bool) =>
        w.map fun a => (List.replicate (a.1 : ℕ) (), a.2) := PolyTime.map h₂ polyTime_id
    exact h₃.congr fun w => by simp [unaryWord, natWord]
  have h := polyTime_reductionU k (fun i => List.replicate (G i).1 ())
    (polyTime_circuit_of_inFP hδ) (polyTime_unary_eval a)
    (bwU := fun i u => unaryWord (natWord (comp i u.length)))
    (lwU := fun u => unaryWord (natWord (lw u.length)))
    (fun i => (hval _).comp (hcomp i)) ((hval _).comp hlw)
  exact (h.congr fun x => reductionU_eq k G δ a (fun i m => natWord (comp i m))
    (fun m => natWord (lw m)) x).polyFun

/-! ### The value of the reduction is the code of a braid word -/

/-- The gates of the reduction: the gates of the family `G` and, with the last index, the NOT
gate. -/
abbrev reductionGates {K : ℕ} (G : Fin K → Gate) : Fin (K + 1) → Gate :=
  Fin.snoc (α := fun _ => Gate) G notGate

/-- The blocks of the steps of the reduction fit into a register of three more qubits. -/
theorem add_le_of_mem_reductionSteps {K : ℕ} (G : Fin K → Gate) (q : ℕ) (c : List (Fin K × ℕ))
    (x : List Bool) (hx : x.length ≤ q) {s : Fin (K + 1) × ℕ}
    (hs : s ∈ reductionSteps G q c x) : s.2 + (reductionGates G s.1).1 + 2 ≤ q + 3 := by
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨h₁, -, h₃⟩ := le_and_lt_of_mem_inputStepsFrom (Fin.last K) h
    have h₄ : (reductionGates G s.1).1 = 1 := by
      rw [h₁, reductionGates, Fin.snoc_last]
      rfl
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    have h₁ : t.2 + (G t.1).1 ≤ q := by simpa using (List.mem_filter.1 ht).2
    have h₂ : (reductionGates G t.1.castSucc).1 = (G t.1).1 := by
      rw [reductionGates, Fin.snoc_castSucc]
    change t.2 + (reductionGates G t.1.castSucc).1 + 2 ≤ q + 3
    omega

/-- The indices of the letters of the word `P⁻¹ L P` of a circuit whose blocks fit into `Q`
qubits are those of generators of the braid group on `2 * (2 * Q)` strands. -/
theorem lt_of_mem_queryWordNat {ι : Type*} {Q : ℕ} (hQ : 3 ≤ Q) (ar : ι → ℕ)
    (bw : ι → List (ℕ × Bool)) (lw : List (ℕ × Bool)) (c : List (ι × ℕ))
    (hbw : ∀ i, ∀ a ∈ bw i, a.1 < 4 * (ar i + 2) - 1) (hlw : ∀ a ∈ lw, a.1 < 4 * (1 + 2) - 1)
    (hfit : ∀ s ∈ c, s.2 + ar s.1 + 2 ≤ Q) {a : ℕ × Bool} (ha : a ∈ queryWordNat bw lw c) :
    a.1 < 2 * (2 * Q) - 1 := by
  have hP : ∀ b ∈ stepsWordNat bw c, b.1 < 2 * (2 * Q) - 1 := by
    intro b hb
    obtain ⟨s, hs, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    have h₁ := hbw s.1 e he
    have h₂ := hfit s (List.mem_reverse.1 hs)
    change 4 * s.2 + e.1 < 2 * (2 * Q) - 1
    omega
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
    exact hP b hb
  · rcases List.mem_append.1 h with h | h
    · have := hlw a h
      omega
    · exact hP a h

/-- The value of the reduction on an input `x` is the code of a braid word on `2 * (2 * Q)`
strands, `Q = |x| + a(|x|) + 3`, whose letters are those of the word `P⁻¹ L P` of the steps of
the reduction, for block words on the strands of the blocks of the gates. -/
theorem exists_wordCode_eq_reduction {K : ℕ} (k : ℕ) (G : Fin K → Gate)
    (δ : ℕ → List (Fin K × ℕ)) (a : Polynomial ℕ)
    (comp : ∀ i, ℕ → List (Fin (4 * ((reductionGates G i).1 + 2) - 1) × Bool))
    (lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool)) (x : List Bool) :
    ∃ W : List (Fin (2 * (2 * (x.length + a.eval x.length + 3)) - 1) × Bool),
      natWord W = reductionWordNat k (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
          (reductionSteps G (x.length + a.eval x.length) (δ x.length) x) ∧
        reduction k G δ a (fun i m => natWord (comp i m)) (fun m => natWord (lw m)) x =
          wordCode (2 * (x.length + a.eval x.length + 3)) W := by
  have hval : ∀ {n : ℕ} (w : List (Fin n × Bool)), ∀ b ∈ natWord w, b.1 < n := by
    intro n w b hb
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
    exact e.1.isLt
  obtain ⟨W, hW⟩ := exists_natWord_eq (n := 2 * (2 * (x.length + a.eval x.length + 3)) - 1)
    (reductionWordNat k (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
      (reductionSteps G (x.length + a.eval x.length) (δ x.length) x))
    (fun b hb => lt_of_mem_queryWordNat (by omega) (fun i => (reductionGates G i).1) _ _ _
      (fun i => hval _) (hval _)
      (fun s hs => add_le_of_mem_reductionSteps G _ _ x (by omega) hs) hb)
  refine ⟨W, hW, ?_⟩
  rw [wordCode_eq_unaryCode_wordNumbersNat, hW]
  rfl

/-! ### An answer in the window decides the circuit -/

/-- Let `k ≥ 5`, let the constant `c₀` of the window satisfy `d / (c₀ sin(π/k)) ≤ 1 / (80 k)`
for `d = 2 cos(π/k)`, and let the block words `comp i m` of the gates of the reduction and
`lw m` of the gate `diag(1, ē)`, `e = marginPhase k`, have matrices whose squared Frobenius
distance to the matrices `Uhat` is at most `1 / m ^ 2`. Let `W` be the braid word on
`2 * (2 * (q + 3))` strands whose letters are those of the word `P⁻¹ L P` of the steps of the
reduction, for a circuit `cδ` on `q ≥ 1` qubits and an input `x` of length at most `q`. Then the
post-processing of every string that writes a number in the window of the Jones polynomial of
the plat closure of `W` is the bit `true` if the circuit, run on `x` padded with zeros, gives `1`
on the first qubit with probability at least `2/3`, and the bit `false` if that probability is
at most `1/3`. -/
theorem postProcess_of_window {k : ℕ} (h5 : 5 ≤ k) {c₀ : ℕ}
    (hc : 2 * Real.cos (Real.pi / k) / ((c₀ : ℝ) * Real.sin (Real.pi / k)) ≤ 1 / (80 * k))
    {K : ℕ} (G : Fin K → Gate)
    (comp : ∀ i, ℕ → List (Fin (4 * ((reductionGates G i).1 + 2) - 1) × Bool))
    (hcomp : ∀ i, ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
      ((wordMatrix k (4 * ((reductionGates G i).1 + 2)) 1 (comp i m) -
        Uhat (r := k) (by omega) (reductionGates G i).2.1) P P') ≤ 1 / (m : ℝ) ^ 2)
    (lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool))
    (hlw : ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
      ((wordMatrix k (4 * (1 + 2)) 1 (lw m) -
        Uhat (r := k) (by omega) (phaseGate (star (marginPhase k)))) P P') ≤ 1 / (m : ℝ) ^ 2)
    {q : ℕ} (hq : 0 < q) (cδ : List (Fin K × ℕ)) (x : List Bool) (hx : x.length ≤ q)
    (W : List (Fin (2 * (2 * (q + 3)) - 1) × Bool))
    (hW : natWord W = reductionWordNat k (fun i m => natWord (comp i m))
      (fun m => natWord (lw m)) (reductionSteps G q cδ x))
    (o : (Braid.platClosure (2 * (q + 3)) W).Orientation) (y : List Bool)
    (hy : ‖dyadicOfBits y - LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          ((Units.mk0 (JonesRep.kauffmanA k)
            (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
          (LinkPoly.jones (Braid.platClosure (2 * (q + 3)) W) o)‖ <
      1 / (c₀ : ℝ) * ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ ^
          (3 * (2 * (q + 3))) / JonesRep.normFactor k (2 * (2 * (q + 3)))) :
    (2 / 3 ≤ measureProb (circuitMatrix G q cδ) (fun i => x.getD i false)
        {y | y ⟨0, hq⟩ = true} → postProcess k y = [true]) ∧
      (measureProb (circuitMatrix G q cδ) (fun i => x.getD i false)
        {y | y ⟨0, hq⟩ = true} ≤ 1 / 3 → postProcess k y = [false]) := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = reductionSteps G q cδ x := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = reductionAccuracy k c.length := ⟨_, rfl⟩
  rw [← hcdef] at hW
  have hm1 : 1 ≤ m := by
    rw [hmdef, reductionAccuracy]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hε : ∀ t : ℝ, t ≤ 1 / (m : ℝ) ^ 2 → t ≤ (1 / (m : ℝ)) ^ 2 := fun t ht => by
    rwa [one_div_pow]
  -- the conjugate of the entry of the matrix of the query word at the zigzag walk
  have hfit : ∀ s ∈ c, s.2 + ((reductionGates G s.1).1 + 2) ≤ q + 3 := fun s hs => by
    have := add_le_of_mem_reductionSteps G q cδ x hx (hcdef ▸ hs)
    omega
  have hE3 := norm_star_wordMatrix_zigzag_sub_le (r := k) (by omega) (reductionGates G)
    (Q := q + 3) (by omega) c hfit (fun i => comp i m) (lw m) (star (marginPhase k))
    (ε := 1 / (m : ℝ)) (by positivity) (fun i => hε _ (hcomp i m hm1)) (hε _ (hlw m hm1)) W
    (by rw [hW, reductionWordNat, ← hmdef])
  -- the probability is that of the circuit on the input
  have hE4 := measureProb_reductionSteps G q 3 cδ x hx {y : Fin q → Bool | y ⟨0, hq⟩ = true}
  rw [← hcdef] at hE4
  have hset : {y : Fin (q + 3) → Bool | (fun i : Fin q => y (Fin.castAdd 3 i)) ∈
      {y : Fin q → Bool | y ⟨0, hq⟩ = true}} = {y | y ⟨0, by omega⟩ = true} := rfl
  rw [hset] at hE4
  rw [hE4] at hE3
  simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] at hE3
  -- the plat formula
  obtain ⟨ω, hω1, hω, hV⟩ :=
    exists_eval₂_jones_platClosure_eq k (2 * (q + 3)) (by omega) (by omega) W o
  rw [hV, norm_neg_kauffmanA_sq_sub_inv_sq (by omega)] at hy
  have hwin := norm_sub_le_of_norm_sub_lt_window_of_le (k := k) (by omega)
    (n := 2 * (q + 3)) (by omega) hc (T := c.length) (m := m) (by rw [hmdef, reductionAccuracy])
    hω1 hE3 hy
  have hP0 := CircuitAcceptance.measureProb_nonneg (circuitMatrix G q cδ)
    (fun i => x.getD i false) {y | y ⟨0, hq⟩ = true}
  have hP1 := CircuitAcceptance.measureProb_le_one
    (CircuitAcceptance.circuitMatrix_unitary G q cδ)
    (fun i => x.getD i false) {y | y ⟨0, hq⟩ = true}
  refine postProcess_of_norm_sub_le k (by omega) hP0 hP1
    (r := (2 * Real.cos (Real.pi / k)) ^ (2 * (q + 3) - 1))
    (pow_pos (two_mul_cos_pos (k := k) (by omega)) _) hω ?_
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  exact hwin

/-! ### Hardness -/

/-- **The approximation of the Jones polynomial of a plat closure is BQP-hard.** Let `k ≥ 5`,
`k ≠ 6`, and let `c₀ > 0` satisfy `d / (c₀ sin(π/k)) ≤ 1 / (80 k)` for `d = 2 cos(π/k)`. For
every orientation of the plat closures and every finite family of gates with efficiently
computable entries, every promise problem decided with probability `2/3` by a uniform family of
circuits over these gates is polynomial-time Turing reducible to the problem of finding, for a
braid word `w` on `2n` strands, a string that writes a number at distance less than
`(1 / c₀) |d| ^ (3n) / N` from the Jones polynomial of the plat closure of `w`. The reduction
asks one question: the word `P⁻¹ L P` of the circuit on the input, with block words computed in
polynomial time; the sign of the real part of the `4k`-th power of the answer is the answer of
the promise problem. -/
theorem isBQPHard_window {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {c₀ : ℕ} (hc₀ : 0 < c₀)
    (hc : 2 * Real.cos (Real.pi / k) / ((c₀ : ℝ) * Real.sin (Real.pi / k)) ≤ 1 / (80 * k))
    (orient : ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)),
      (Braid.platClosure n w).Orientation)
    {K : ℕ} (G : Fin K → Gate)
    (hE : ∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) :
    IsBQPHard G fun (x y : List Bool) =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)), 1 ≤ n → x = wordCode n w →
        ‖dyadicOfBits y -
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              ((Units.mk0 (JonesRep.kauffmanA k)
                (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
              (LinkPoly.jones (Braid.platClosure n w) (orient n w))‖ <
          1 / (c₀ : ℝ) * ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ ^ (3 * n) /
            JonesRep.normFactor k (2 * n) := by
  obtain ⟨B₀, hB₀⟩ := exists_polynomial_short_answer (k := k) (by omega) hc₀
  refine ⟨B₀, fun C Y No hprom => ?_⟩
  obtain ⟨a, g, δ, -, hδ, hprob⟩ := hprom
  -- the block words of the gates of the reduction and of the phase gate
  obtain ⟨comp, hcompPT, hcompAcc⟩ := exists_polyTime_blockWords h5 h6 (reductionGates G)
    (isApproxComputable_snoc_notGate G hE)
  obtain ⟨lw, hlwPT, hlwAcc⟩ := exists_polyTime_blockWord_phaseGate h5 h6
    (z := star (marginPhase k)) (by rw [norm_star, norm_marginPhase])
    (isApproxComputable_marginPhase k).star
  refine polyTimeTuringReducibleRel_shortAnswers_of_karp_post (D := Set.univ) (E := Set.univ)
    (F := reduction k G δ a (fun i m => natWord (comp i m)) fun m => natWord (lw m))
    (Post := postProcess k)
    ((polyFun_reduction k G hδ a comp hcompPT lw hlwPT).polyFunOn _)
    ((polyFun_postProcess k).polyFunOn _)
    (B₀ + C) (fun _ _ => trivial) ?_ (fun _ _ _ _ _ => trivial) ?_
  · -- every question has a short answer
    intro x _
    obtain ⟨W, -, hFx⟩ := exists_wordCode_eq_reduction k G δ a comp lw x
    obtain ⟨y, hylen, hy⟩ := hB₀ _ W (orient _ W) (by omega)
    refine ⟨y, fun n w hn hxw => ?_, ?_⟩
    · rw [hFx] at hxw
      obtain ⟨rfl, rfl⟩ := wordCode_eq_wordCode hxw
      exact hy
    · rw [hFx, Polynomial.eval_add]
      exact hylen.trans (Nat.le_add_right _ _)
  · -- every answer decides the promise problem
    intro x u _ hR _
    obtain ⟨W, hW, hFx⟩ := exists_wordCode_eq_reduction k G δ a comp lw x
    have hu := hR _ W (by omega) hFx
    have hpr := measureProb_first_of_promise G (δ x.length) (fun i => x.getD i false) (hprob x)
    constructor
    · intro hxY
      obtain ⟨hq, hP⟩ := hpr.1 hxY
      exact (postProcess_of_window h5 hc G comp hcompAcc lw hlwAcc hq (δ x.length) x (by omega)
        W hW _ _ hu).1 hP
    · intro hxN
      obtain ⟨hq, hP⟩ := hpr.2 hxN
      exact (postProcess_of_window h5 hc G comp hcompAcc lw hlwAcc hq (δ x.length) x (by omega)
        W hW _ _ hu).2 hP

end JonesApproximation
