import Canon.Lemmas.Complexity.GateSetTransfer.Universal
import Canon.Lemmas.Complexity.NaturalValued
import Canon.Lemmas.JonesApproximation.Circuit.Ideal
import Canon.Lemmas.JonesApproximation.Circuit.SampleCount
import Canon.Lemmas.JonesApproximation.Circuit.ScaledFormatPolyTime
import Canon.Lemmas.JonesApproximation.Circuit.Uniform
import Canon.Lemmas.JonesApproximation.ScaledAnswer
import Canon.Lemmas.JonesApproximation.ScaledTable

/-!
# The circuits that approximate the Jones polynomial of a plat closure, at every scale

The circuit of `Canon.Lemmas.JonesApproximation.Circuit.Layout` estimates the real and the
imaginary part of the normalised value `z = V / d ^ (n - 1)` of the Jones polynomial of an
oriented plat closure by Hadamard tests, `d = 2 cos(π / r)`, and
`JonesApproximation.solvedWith_of_postProgram` reduces its correctness to the program that
turns the outcomes into the answer. This file takes for that program
`JonesApproximation.scaledOps` with the table of a scale `κ`, a real algebraic number with
`1 ≤ κ ≤ 2`: the answer approximates `κ ^ (n - 1) * z`.

* `JonesApproximation.answerOps`: the program that writes the answer, for inputs of `L` bits;
  `JonesApproximation.forall_mem_answerOps`, `JonesApproximation.polyTime_answerOps`: its steps
  are valid and it is computed in polynomial time from `L` in unary.
* `JonesApproximation.norm_dyadicOfBits_answerOps_sub_lt`: its answer is within
  `(1 / M) * κ ^ (n - 1)` of `κ ^ (n - 1) * z` when the estimates are within `1 / (4 * L)` of
  the real and imaginary parts of `z`.
* `JonesApproximation.solvedWith_algGate_scaled`: the problem at the scale `κ` is solved with
  probability at least `7/8` by a uniform family of circuits over the eight gates `algGate r`.
* `JonesApproximation.inBQP_jones_normalized`, the scale `κ = 1`, and
  `JonesApproximation.inBQP_jones_scaled`, the scale `κ = d`: the approximation of `V / d ^ (n - 1)`
  within `1 / M` and the approximation of `V` within `(1 / M) * d ^ (n - 1)` are in BQP over
  every universal gate set with efficiently computable entries.
-/

namespace JonesApproximation

open Complexity Quantum Quantum.Wire LinkPoly LaurentPolynomial

/-- The parser leaves on the row `1` of the token table the half `n` of the number of strands
of the instance: the wire of the column `a ≤ L` holds `true` exactly when `a = n`. -/
theorem runOps_parseOps_tokWire_one {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {o : (Braid.platClosure n w).Orientation} {N L base : ℕ}
    (hx : (instanceCode n w o N).length = L) (hbase : L ≤ base) {s : ℕ → Bool}
    (hs : ∀ i < L, s i = (instanceCode n w o N).getD i false)
    (h0 : ∀ i, base ≤ i → i < base + parseSize L → s i = false) {a : ℕ} (ha : a ≤ L) :
    runOps (parseOps L base) s (tokWire L base 1 a) = decide (a = n) := by
  have hL : 2 ≤ L := (instanceNumbers_le hx).1
  have hx' : (wordCode.unaryCode (instanceNumbers n w o N)).length = L := by
    rw [← instanceCode_eq_unaryCode]
    exact hx
  have htok : ∀ τ ≤ L, ∀ a ≤ L, tokWire L base τ a < base + tokSize L :=
    fun τ hτ a ha => (tokWire_lt base hτ ha).2
  have hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L,
      tokWire L base τ a = tokWire L base τ' a' → τ = τ' :=
    fun τ _ a ha τ' _ a' ha' e => (tokWire_inj ha ha' e).1
  obtain ⟨-, htab⟩ := runOps_tokOps hx' hbase
    (fun i hi => by rw [hs i hi, instanceCode_eq_unaryCode])
    (fun i h1 h2 => h0 i h1 (by simp only [parseSize]; omega))
  simp only [parseOps, runOps_append]
  rw [runOps_flagOps_of_not_mem hL htok hne _ (Or.inl (htok 1 (by omega) a ha)),
    htab 1 (by omega) a ha, instanceNumbers_getElem?_one]
  simp only [Option.some.injEq]
  exact decide_eq_decide.2 eq_comm

/-- The length of the code of an instance exceeds the sum of its accuracy and of the half of its
number of strands by at least three. -/
theorem add_add_three_le_length_instanceCode (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) :
    N + n + 3 ≤ (instanceCode n w o N).length := by
  rw [instanceCode_eq_unaryCode, wordCode.length_unaryCode]
  simp only [instanceNumbers, List.sum_cons, List.length_cons]
  omega

/-- The program that writes the answer of the circuit for inputs of `L` bits: the program
`scaledOps` that counts the outcomes `false` of the two halves of the copies and looks the two
counts up in the row of the table `tab` given by the half of the number of strands, which it
reads off the row `1` of the token table of the parser. The answer has `E + 1 + 2 * W` bits. -/
def answerOps (r E W : ℕ) (tab : ℕ → ℕ → List Bool) (L : ℕ) : List (List ℕ) :=
  scaledOps E W (sampleCount L) (L + 1) tab (tokWire L (parseBase L (E + 1 + 2 * W)) 1 0)
    (copyBase L (E + 1 + 2 * W)) (walkSize r L + 1) (fmtBase r L (E + 1 + 2 * W))

/-- The wires of the row `1` of the token table lie before the first wire of the program that
writes the answer. -/
theorem tokWire_one_add_le_fmtBase (r L A : ℕ) :
    tokWire L (parseBase L A) 1 0 + (L + 1) ≤ fmtBase r L A := by
  have h : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by ring
  simp only [tokWire, fmtBase, copyBase, parseBase, parseSize, tokSize, flagSize, h]
  omega

/-- The control qubits of the copies lie before the first wire of the program that writes the
answer. -/
theorem copyBase_add_mul_lt_fmtBase (r L A : ℕ) {t : ℕ} (ht : t < 2 * sampleCount L) :
    copyBase L A + t * (walkSize r L + 1) < fmtBase r L A := by
  have h : t * (walkSize r L + 1) < 2 * sampleCount L * (walkSize r L + 1) :=
    Nat.mul_lt_mul_of_pos_right ht (Nat.succ_pos (walkSize r L))
  simp only [fmtBase]
  omega

/-- The controlled negations of the program that writes the answer have at least one and at most
three wires, all distinct and among the `2 * (1024 * L ^ 2 + 256) ^ 2 + (E + 1 + 2 * W)` wires
from the first wire of the program on, or before. -/
theorem forall_mem_answerOps (r E W : ℕ) (tab : ℕ → ℕ → List Bool) (L : ℕ) :
    ∀ op ∈ answerOps r E W tab L, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op,
      i < fmtBase r L (E + 1 + 2 * W) +
        (2 * (1024 * L ^ 2 + 256) ^ 2 + (E + 1 + 2 * W)) := by
  refine forall_mem_scaledOps ?_ (tokWire_one_add_le_fmtBase r L _)
    (fun t ht => copyBase_add_mul_lt_fmtBase r L _ ht) ?_
  · simp only [fmtBase, copyBase]
    omega
  · have h1 : sampleCount L + 1 ≤ 1024 * L ^ 2 + 256 := by
      rw [sampleCount_add_one, sq]
      exact two_pow_sampleExp_le L
    have h2 : Quantum.Wire.countSize (sampleCount L) ≤ (1024 * L ^ 2 + 256) ^ 2 := by
      rw [Quantum.Wire.countSize, sq]
      exact Nat.mul_le_mul h1 h1
    simp only [scaledSize]
    omega

/-- The program that writes the answer is computed in polynomial time from the length of the
input in unary, when the numbers `E` and `W` are polynomials in that length and the entries of
the table are computed in polynomial time from their four indices in unary. -/
theorem polyTime_answerOps (r : ℕ) (E W : Polynomial ℕ) {tab : ℕ → ℕ → ℕ → ℕ → List Bool}
    (htab : PolyTime fun p : List Unit × List Unit × List Unit × List Unit =>
      tab p.1.length p.2.1.length p.2.2.1.length p.2.2.2.length) :
    PolyTime fun u : List Unit =>
      answerOps r (E.eval u.length) (W.eval u.length) (tab u.length (sampleExp u.length))
        u.length := by
  have hLn : PolyTime fun l : List Unit => l.length := PolyTime.natLength polyTime_id
  have hA : PolyTime fun l : List Unit =>
      List.replicate (E.eval l.length + 1 + 2 * W.eval l.length) () :=
    (polyTime_unary_eval (E + 1 + 2 * W)).congr fun l => by simp
  have hAn : PolyTime fun l : List Unit => E.eval l.length + 1 + 2 * W.eval l.length :=
    PolyTime.of_unary hA
  have hexp : PolyTime fun l : List Unit => List.replicate (sampleExp l.length) () :=
    (((PolyTime.natSize hLn).append (PolyTime.natSize hLn)).append
      (polyTime_const (List.replicate 8 ()))).congr fun l => by
        rw [sampleExp, two_mul, List.replicate_add, List.replicate_add]
  have hwalk : PolyTime fun l : List Unit => walkSize r l.length + 1 :=
    ((((polyTime_const 2).mul hLn).add (polyTime_const 2)).mul (polyTime_const r)).add
      (polyTime_const 1)
  have hcount : PolyTime fun l : List Unit => sampleCount l.length :=
    PolyTime.of_unary polyTime_sampleCount
  have hcopy := polyTime_copyBase (A := fun L => E.eval L + 1 + 2 * W.eval L) hA
  refine polyTime_scaledOps (polyTime_unary_eval E) (polyTime_unary_eval W) polyTime_sampleCount
    ((PolyTime.cons (polyTime_const ()) polyTime_length).congr fun l => by
      rw [List.replicate_succ]) ?_ ?_ hcopy hwalk ?_
  · exact (htab.comp (PolyTime.fst'.prodMk ((hexp.comp PolyTime.fst').prodMk
      PolyTime.snd'))).congr fun p => by rw [List.length_replicate]
  · have h : PolyTime fun l : List Unit =>
        l.length + (E.eval l.length + 1 + 2 * W.eval l.length) + 1 +
          (l.length + 1) * ((l.length + 2) * (l.length + 1) + 1) + 1 * (l.length + 1) + 0 :=
      (((((hLn.add hAn).add (polyTime_const 1)).add
        ((hLn.add (polyTime_const 1)).mul
          (((hLn.add (polyTime_const 2)).mul (hLn.add (polyTime_const 1))).add
            (polyTime_const 1)))).add
        ((polyTime_const 1).mul (hLn.add (polyTime_const 1)))).add (polyTime_const 0))
    exact h
  · exact hcopy.add (((polyTime_const 2).mul hcount).mul hwalk)

/-- **The answer of the circuit.** Let the first wires hold the code, of length `L`, of an
instance on `2n` strands with the accuracy `M ≥ 1`, and let `z` be a complex number. Let `tab`
be a table whose row `n` approximates the estimates multiplied by `κ ^ (n - 1)`, with `κ ≥ 1`.
If a state of the wires agrees with the output of the parser on the wires of the parser, holds
`false` from the first wire of the program that writes the answer on, and its control qubits
give estimates of the real and of the imaginary part of `z` within `1 / (4 * L)`, then after the
program the first `E + 1 + 2 * W` wires write a number within `(1 / M) * κ ^ (n - 1)` of
`κ ^ (n - 1) * z`. -/
theorem norm_dyadicOfBits_answerOps_sub_lt {r : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) {E W : ℕ}
    {tab : ℕ → ℕ → List Bool} {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {o : (Braid.platClosure n w).Orientation} {M L : ℕ} (hM : 1 ≤ M)
    (hx : (instanceCode n w o M).length = L) (htab : ∀ a c, (tab a c).length = W)
    (hacc : ∀ c₁ c₂, c₁ ≤ 2 ^ sampleExp L - 1 → c₂ ≤ 2 ^ sampleExp L - 1 →
      |(dyadicOfBits (List.replicate E true ++ false :: (tab n c₁ ++ tab n c₂))).re -
          κ ^ (n - 1) * (2 * c₁ / (2 ^ sampleExp L - 1) - 1)| ≤
        2 / 2 ^ sampleExp L * κ ^ (n - 1) ∧
      |(dyadicOfBits (List.replicate E true ++ false :: (tab n c₁ ++ tab n c₂))).im -
          κ ^ (n - 1) * (2 * c₂ / (2 ^ sampleExp L - 1) - 1)| ≤
        2 / 2 ^ sampleExp L * κ ^ (n - 1))
    {s : ℕ → Bool}
    (hpar : ∀ i, parseBase L (E + 1 + 2 * W) ≤ i → i < copyBase L (E + 1 + 2 * W) →
      s i = runOps (parseOps L (parseBase L (E + 1 + 2 * W)))
        (fun i => (instanceCode n w o M).getD i false) i)
    (hzero : ∀ i, fmtBase r L (E + 1 + 2 * W) ≤ i → s i = false) {z : ℂ}
    (hre : |2 * (falseCount s (copyBase L (E + 1 + 2 * W)) (walkSize r L + 1)
        (sampleCount L) : ℝ) / sampleCount L - 1 - z.re| < 1 / (4 * L))
    (him : |2 * (falseCount s (copyBase L (E + 1 + 2 * W) + sampleCount L * (walkSize r L + 1))
        (walkSize r L + 1) (sampleCount L) : ℝ) / sampleCount L - 1 - z.im| < 1 / (4 * L)) :
    ‖dyadicOfBits ((List.range (E + 1 + 2 * W)).map fun i =>
        runOps (answerOps r E W tab L) s i) - ((κ ^ (n - 1) : ℝ) : ℂ) * z‖ <
      1 / (M : ℝ) * κ ^ (n - 1) := by
  have hlen := add_add_three_le_length_instanceCode n w o M
  rw [hx] at hlen
  -- the row `1` of the token table
  have hsel : ∀ a < L + 1,
      s (tokWire L (parseBase L (E + 1 + 2 * W)) 1 0 + a) = decide (a = n) := by
    intro a ha
    have e : tokWire L (parseBase L (E + 1 + 2 * W)) 1 0 + a =
        tokWire L (parseBase L (E + 1 + 2 * W)) 1 a := by
      simp only [tokWire]
      omega
    have hlt := tokWire_lt (parseBase L (E + 1 + 2 * W)) (τ := 1) (a := a) (L := L)
      (by omega) (by omega)
    rw [e, hpar _ hlt.1 (by simp only [copyBase, parseBase, parseSize] at hlt ⊢; omega)]
    exact runOps_parseOps_tokWire_one hx (by simp only [parseBase]; omega) (fun i _ => rfl)
      (fun i hi _ => List.getD_eq_default _ _ (by
        rw [hx]
        simp only [parseBase] at hi
        omega)) (by omega)
  have hans := runOps_scaledOps (E := E) htab
    (show E + 1 + 2 * W ≤ fmtBase r L (E + 1 + 2 * W) by
      simp only [fmtBase, copyBase]
      omega)
    (tokWire_one_add_le_fmtBase r L _)
    (fun t ht => copyBase_add_mul_lt_fmtBase r L _ ht) (show n < L + 1 by omega) hsel
    (fun i hi _ => hzero i hi)
  -- the two counts
  have e₂ : ((List.range (sampleCount L)).countP fun t =>
      !s (copyBase L (E + 1 + 2 * W) + (sampleCount L + t) * (walkSize r L + 1))) =
      falseCount s (copyBase L (E + 1 + 2 * W) + sampleCount L * (walkSize r L + 1))
        (walkSize r L + 1) (sampleCount L) := by
    rw [falseCount_eq_countP]
    refine congrArg (fun f : ℕ → Bool => (List.range (sampleCount L)).countP f) (funext fun t => ?_)
    rw [Nat.add_mul, ← Nat.add_assoc]
  rw [← falseCount_eq_countP, e₂] at hans
  have hlist : ((List.range (E + 1 + 2 * W)).map fun i =>
      runOps (answerOps r E W tab L) s i) =
      List.replicate E true ++ false ::
        (tab n (falseCount s (copyBase L (E + 1 + 2 * W)) (walkSize r L + 1) (sampleCount L)) ++
          tab n (falseCount s (copyBase L (E + 1 + 2 * W) + sampleCount L * (walkSize r L + 1))
            (walkSize r L + 1) (sampleCount L))) := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp only [List.length_map, List.length_range, List.length_append, List.length_replicate,
        List.length_cons, htab]
      omega
    · rw [List.getElem_map, List.getElem_range, answerOps,
        hans i (by simpa using h1), List.getD_eq_getElem _ _ h2]
  rw [hlist]
  have hT := sampleCount_add_one L
  have hT1 : (sampleCount L : ℝ) = 2 ^ sampleExp L - 1 := by
    have h' : ((sampleCount L + 1 : ℕ) : ℝ) = ((2 ^ sampleExp L : ℕ) : ℝ) := by rw [hT]
    push_cast at h'
    linarith
  have hT2 : sampleCount L = 2 ^ sampleExp L - 1 := rfl
  obtain ⟨h1, h2⟩ := hacc _ _ (hT2 ▸ falseCount_le s _ _ (sampleCount L))
    (hT2 ▸ falseCount_le s _ _ (sampleCount L))
  rw [hT1] at hre him
  have he : 256 * L ^ 2 ≤ 2 ^ sampleExp L := by
    have := mul_sq_le_sampleCount L
    omega
  exact norm_sub_ofReal_mul_lt_one_div (pow_pos (by linarith) _) he hM (by omega) h1 h2 hre him

/-- **The Jones polynomial of a plat closure is approximated by quantum circuits, at every
scale.** Let `r ≥ 3`, `d = 2 cos(π / r)`, and let `κ` be a real algebraic number with
`1 ≤ κ ≤ 2`. An instance is a braid word `w` on `2n` strands with `n ≥ 1`, an orientation `o` of
its plat closure and an integer `M ≥ 1` in unary; a valid answer is a string writing a complex
number at distance less than `(1 / M) * κ ^ (n - 1)` from `κ ^ (n - 1) * V / d ^ (n - 1)`, where
`V` is the Jones polynomial of the oriented plat closure, evaluated with `e^{πi/r}` as the
square root of the variable. This problem is solved with probability at least `7/8` by a
polynomial-time uniform family of circuits over the gates `algGate r`. For `κ = 1` the answer
approximates `V / d ^ (n - 1)` within `1 / M`, for `κ = d` it approximates `V` within
`(1 / M) * d ^ (n - 1)`. -/
theorem solvedWith_algGate_scaled (r : ℕ) (hr : 3 ≤ r) {κ : ℝ} (hκ : IsAlgebraic ℤ κ)
    (hκ1 : 1 ≤ κ) (hκ2 : κ ≤ 2) :
    InBQP.SolvedWith (algGate r) (1 - 1 / 8) fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y - ((κ ^ (n - 1) : ℝ) : ℂ) *
              (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
                (jones (Braid.platClosure n w) o) /
                  ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1))‖ <
            1 / (M : ℝ) * κ ^ (n - 1) := by
  obtain ⟨E, W, tab, htabP, htabL, hacc⟩ := exists_scaledTable_of_isAlgebraic hκ hκ1 hκ2
  have halen : ∀ L, (E + 1 + 2 * W : Polynomial ℕ).eval L = E.eval L + 1 + 2 * W.eval L :=
    fun L => by simp
  have hfsz : ∀ L, (2 * (1024 * Polynomial.X ^ 2 + 256) ^ 2 + (E + 1 + 2 * W) :
      Polynomial ℕ).eval L = 2 * (1024 * L ^ 2 + 256) ^ 2 + (E.eval L + 1 + 2 * W.eval L) :=
    fun L => by simp
  refine solvedWith_of_postProgram hr (E + 1 + 2 * W)
    (2 * (1024 * Polynomial.X ^ 2 + 256) ^ 2 + (E + 1 + 2 * W))
    (fun L => answerOps r (E.eval L) (W.eval L) (tab L (sampleExp L)) L)
    (polyTime_answerOps r E W htabP) (fun L => ?_)
    (fun n w o M y => ‖dyadicOfBits y - ((κ ^ (n - 1) : ℝ) : ℂ) *
      (eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
        (jones (Braid.platClosure n w) o) /
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1))‖ < 1 / (M : ℝ) * κ ^ (n - 1)) ?_
  · rw [halen, hfsz]
    exact forall_mem_answerOps r _ _ _ L
  · intro n w o M hn hM L A hx hA s _ _ _ hpar hzero hre him
    subst hA
    rw [halen] at hpar hzero hre him ⊢
    have hlen := add_add_three_le_length_instanceCode n w o M
    rw [hx] at hlen
    exact norm_dyadicOfBits_answerOps_sub_lt hκ1 hM hx (htabL L (sampleExp L))
      (fun c₁ c₂ h1 h2 => hacc L (sampleExp L) n c₁ c₂ hn (by omega) (sampleExp_le L) h1 h2)
      hpar hzero hre him

/-- **The normalised Jones polynomial of a plat closure is approximated in bounded-error
quantum polynomial time.** Let `r ≥ 3`, `d = 2 cos(π / r)`, and let `G` be a universal set of
gates with efficiently computable entries. The problem that asks, for an instance made of a
braid word on `2n` strands, an orientation of its plat closure and an accuracy `M ≥ 1` in unary,
for a number within `1 / M` of `V / d ^ (n - 1)`, where `V` is the Jones polynomial of the
oriented plat closure at `e^{πi/r}`, is solved with probability at least `3/4` by a
polynomial-time uniform family of circuits over `G`. -/
theorem inBQP_jones_normalized (r : ℕ) (hr : 3 ≤ r) {K : ℕ} {G : Fin K → Gate}
    (hU : IsUniversalGateSet G) (hE : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) :
    InBQP G fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y -
              eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
                  (jones (Braid.platClosure n w) o) /
                ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)‖ < 1 / (M : ℝ) := by
  have h := InBQP.SolvedWith.of_universal hU hE (algGate_mem_specialUnitaryGroup r)
    (isApproxComputable_algGate r) (show (1 : ℝ) - 1 / 4 < 1 - 1 / 8 by norm_num)
    (solvedWith_algGate_scaled r hr isAlgebraic_one le_rfl one_le_two)
  refine InBQP.SolvedWith.inBQP ?_
  simpa only [one_pow, Complex.ofReal_one, one_mul, mul_one] using h

/-- **The Jones polynomial of a plat closure is approximated within `(1 / M) d ^ (n - 1)` in
bounded-error quantum polynomial time.** Let `r ≥ 3`, `d = 2 cos(π / r)`, and let `G` be a
universal set of gates with efficiently computable entries. The problem that asks, for an
instance made of a braid word on `2n` strands, an orientation of its plat closure and an
accuracy `M ≥ 1` in unary, for a number within `(1 / M) * d ^ (n - 1)` of the Jones polynomial
of the oriented plat closure at `e^{πi/r}` is solved with probability at least `3/4` by a
polynomial-time uniform family of circuits over `G`. -/
theorem inBQP_jones_scaled (r : ℕ) (hr : 3 ≤ r) {K : ℕ} {G : Fin K → Gate}
    (hU : IsUniversalGateSet G) (hE : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) :
    InBQP G fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y -
              eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
                (jones (Braid.platClosure n w) o)‖ <
            1 / (M : ℝ) * (2 * Real.cos (Real.pi / r)) ^ (n - 1) := by
  have h := InBQP.SolvedWith.of_universal hU hE (algGate_mem_specialUnitaryGroup r)
    (isApproxComputable_algGate r) (show (1 : ℝ) - 1 / 4 < 1 - 1 / 8 by norm_num)
    (solvedWith_algGate_scaled r hr (isAlgebraic_two_mul_cos r) (one_le_two_mul_cos hr)
      (two_mul_cos_le_two r))
  have hd : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (two_mul_cos_pos hr).ne'
  have key : ∀ (n : ℕ) (V : ℂ), (((2 * Real.cos (Real.pi / r)) ^ (n - 1) : ℝ) : ℂ) *
      (V / ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)) = V := fun n V => by
    rw [Complex.ofReal_pow, mul_div_cancel₀ _ (pow_ne_zero _ hd)]
  refine InBQP.SolvedWith.inBQP ?_
  simpa only [key] using h

end JonesApproximation
