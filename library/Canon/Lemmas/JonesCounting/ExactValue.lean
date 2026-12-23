import Canon.Lemmas.JonesApproximation.EncodedPlat
import Canon.Lemmas.JonesApproximation.OrientationCode
import Canon.Lemmas.JonesApproximation.PlatFormula.Parity

/-!
# The exact value of the Jones polynomial of the query of a circuit

At `t ^ (1 / 2) = e^{πi/r}` the Jones polynomial of a plat closure is `d ^ (n - 1)` times a
phase times the conjugate of one entry of the matrix of the braid word in the path model
(`JonesApproximation.eval₂_jones_platClosure_exp`). For a word whose strands come back to their
positions, with the orientation `Braid.platOrientation`, the phase is `(-1) ^ (n - 1) ζ ^ E`,
`ζ = e^{πi/(2r)}`, with an exponent `E` that one pass over the letters of the word finds.

* `JonesCounting.phaseExponent`: the exponent `E`, by a pass over the letters.
* `JonesCounting.eval₂_jones_platClosure_platOrientation`: the value with its phase.
* `JonesCounting.norm_eval₂_jones_platClosure_sub_le`: for the query word of a circuit, with the
  phase gate `diag(1, -1)`, the value is within `d ^ N (2 T + 1) ε` of
  `d ^ N (-1) ^ N ζ ^ E (1 - 2 p)`, `p` the probability that the circuit accepts.
* `JonesCounting.polyTime_phaseExponent`: the exponent is computed in polynomial time.
-/

namespace JonesCounting

open JonesApproximation JonesRep Quantum LinkPoly LaurentPolynomial

/-- One letter of the pass that adds up the exponents of the phase: the state is the list of
the directions of the strands on the current line, `true` for down, with the sum so far. The
letter `(i, b)` adds `crossingExponent r b s`, where `s` tells whether the strand at the position
`i` points down exactly when the strand at the position `i + 1` points up, and exchanges the
two directions. -/
def phaseStep (r : ℕ) (st : List Bool × ℕ) (x : ℕ × Bool) : List Bool × ℕ :=
  (orientSwap st.1 x.1,
    st.2 + crossingExponent r x.2 (st.1.getD x.1 false == !st.1.getD (x.1 + 1) false))

/-- The exponent of the phase of the plat closure of a word on `2 * n` strands, with letters
written as numbers, in which the strands that start at the even positions point down: the sum
of the numbers `crossingExponent` of the letters, found by one pass over the word. -/
def phaseExponent (r n : ℕ) (W : List (ℕ × Bool)) : ℕ :=
  (W.foldl (phaseStep r) ((List.range n).flatMap fun _ => [true, false], 0)).2

/-- **The state of the pass.** After the letters of `W`, whose positions lie below `N`, the list
of directions is that of the strands on the line below the word, and the sum is that of the
numbers `crossingExponent` of the letters, each with the directions on the line above it. -/
theorem foldl_phaseStep (r N : ℕ) (W : List (ℕ × Bool)) (hW : ∀ x ∈ W, x.1 + 1 < N) :
    W.foldl (phaseStep r) ((List.range N).map fun p => decide (p % 2 = 0), 0) =
      ((List.range N).map (Braid.platDown (W.map Prod.fst) W.length),
        ∑ c ∈ Finset.range W.length, crossingExponent r (W.getD c (0, false)).2
          (Braid.platDown (W.map Prod.fst) c ((W.map Prod.fst).getD c 0) ==
            !Braid.platDown (W.map Prod.fst) c ((W.map Prod.fst).getD c 0 + 1))) := by
  induction W using List.reverseRecOn with
  | nil =>
    refine Prod.ext ?_ rfl
    exact List.map_congr_left fun p _ => (Braid.platDown_zero [] p).symm
  | append_singleton W x ih =>
    have hi : x.1 + 1 < N := hW x (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih fun y hy => hW y (List.mem_append_left _ hy)]
    have hget : (W.map Prod.fst ++ [x.1])[(W.map Prod.fst).length]? = some x.1 := by simp
    have hlen : (W.map Prod.fst).length = W.length := List.length_map _
    refine Prod.ext ?_ ?_
    · change orientSwap ((List.range N).map (Braid.platDown (W.map Prod.fst) W.length)) x.1 = _
      rw [orientSwap_map_range _ hi]
      refine List.map_congr_left fun p _ => ?_
      rw [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
        ← hlen, Braid.platDown_succ hget, platDown_append_of_le _ _ le_rfl]
    · change (∑ c ∈ Finset.range W.length, crossingExponent r (W.getD c (0, false)).2
          (Braid.platDown (W.map Prod.fst) c ((W.map Prod.fst).getD c 0) ==
            !Braid.platDown (W.map Prod.fst) c ((W.map Prod.fst).getD c 0 + 1))) +
          crossingExponent r x.2
            (((List.range N).map (Braid.platDown (W.map Prod.fst) W.length)).getD x.1 false ==
              !((List.range N).map (Braid.platDown (W.map Prod.fst) W.length)).getD
                (x.1 + 1) false) = _
      rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.map_append,
        List.map_singleton]
      congr 1
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hc' : c < W.length := Finset.mem_range.1 hc
        have hc'' : c < (W.map Prod.fst).length := by rw [hlen]; exact hc'
        rw [platDown_append_of_le _ _ hc''.le, platDown_append_of_le _ _ hc''.le,
          List.getD_append _ _ _ _ hc'', List.getD_append _ _ _ _ hc']
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range,
          ← hlen, platDown_append_of_le _ _ le_rfl, platDown_append_of_le _ _ le_rfl,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, hlen,
          List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        rfl

/-- **The pass gives the exponent of the phase.** For a braid word on `2 * n` strands whose
strands come back to their positions, the pass over its letters gives the sum over the crossings
of the numbers `crossingExponent` for the orientation `Braid.platOrientation` of the plat
closure. -/
theorem phaseExponent_natWord (r : ℕ) {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    phaseExponent r n (natWord w) = ∑ c : Fin w.length, crossingExponent r (w.get c).2
      ((Braid.platOrientation w h).out (c, 0) == (Braid.platOrientation w h).out (c, 1)) := by
  have hmap : (natWord w).map Prod.fst = w.map fun x => x.1.val := by
    simp [natWord, Function.comp_def]
  have hlen : (natWord w).length = w.length := by simp [natWord]
  have hW : ∀ x ∈ natWord w, x.1 + 1 < 2 * n := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    have := y.1.isLt
    change y.1.val + 1 < 2 * n
    omega
  unfold phaseExponent
  rw [flatMap_true_false, foldl_phaseStep r (2 * n) _ hW, hmap, hlen]
  dsimp only
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hget : (w.map fun x => x.1.val).getD c.val 0 = (w.get c).1.val := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact c.isLt), List.getElem_map]
    rfl
  have hget' : ((natWord w).getD c.val (0, false)).2 = (w.get c).2 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact c.isLt)]
    simp [natWord]
  rw [hget, hget', Braid.platOrientation_out_zero w h, Braid.platOrientation_out_one w h]

/-- **The Jones polynomial of an oriented plat closure at `e^{πi/r}`, with its phase.** Let
`r ≥ 3`, `d = 2 cos(π/r)` and `ζ = e^{πi/(2r)}`, and let `w` be a braid word on `2n` strands,
`n ≥ 1`, whose strands come back to their positions. The Jones polynomial of the plat closure
with the orientation `Braid.platOrientation`, with `e^{πi/r}` substituted for `t ^ (1 / 2)`, is
`d ^ (n - 1) (-1) ^ (n - 1) ζ ^ E` times the complex conjugate of the entry at the zigzag walk
of the matrix of `w` in the path model, where `E` is the exponent found by the pass over the
letters. -/
theorem eval₂_jones_platClosure_platOrientation (r n : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
        (jones (Braid.platClosure n w) (Braid.platOrientation w h)) =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) * (-1) ^ (n - 1) *
        Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ phaseExponent r n (natWord w) *
        star (wordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr)) := by
  have hd : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (two_mul_cos_pos hr).ne')
  have hf := eval₂_jones_platClosure_exp r n hr hn w (Braid.platOrientation w h)
  rw [div_eq_iff hd, Finset.prod_pow_eq_pow_sum, ← phaseExponent_natWord r w h] at hf
  rw [hf]
  ring

/-- **The Jones polynomial of the query of a circuit counts.** Let `r ≥ 4`, `d = 2 cos(π/r)`
and `ζ = e^{πi/(2r)}`. On `Q ≥ 3` qubits, let the block words `bw i` of the gates and the block
word `lw` of the gate `diag(1, -1)` be at Frobenius distance at most `ε` from the matrices
`Uhat`, let `c` be a circuit all of whose blocks fit, and let `W` be a word on `2 (2 Q)` strands
whose letters are those of `queryWordNat` and whose strands come back to their positions. Then
the Jones polynomial of the oriented plat closure of `W` at `e^{πi/r}` differs from
`d ^ N (-1) ^ N ζ ^ E (1 - 2 p)`, `N = 2 Q - 1`, by at most `d ^ N (2 T + 1) ε`, where `E` is the
exponent of the phase of `W`, `T` the number of steps and `p` the probability that a
measurement of the circuit applied to the basis state of `Q` zeros finds the first qubit in the
state `1`. -/
theorem norm_eval₂_jones_platClosure_sub_le {r Q : ℕ} (hr : 4 ≤ r) {ι : Type*}
    (G : ι → Quantum.Gate) (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate (-1))) a b) ≤ ε ^ 2)
    (W : List (Fin (2 * (2 * Q) - 1) × Bool))
    (hW : natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c)
    (h : Braid.platPerm (W.map fun x => x.1.val) = 1) :
    ‖eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure (2 * Q) W) (Braid.platOrientation W h)) -
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (2 * Q - 1) * (-1) ^ (2 * Q - 1) *
          Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
            phaseExponent r (2 * Q) (natWord W) *
          (1 - 2 * (Quantum.measureProb (Quantum.circuitMatrix G Q c) (fun _ => false)
            {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * Real.cos (Real.pi / r)) ^ (2 * Q - 1) * ((2 * c.length + 1) * ε) := by
  have hr3 : 3 ≤ r := by omega
  have hd0 : 0 < 2 * Real.cos (Real.pi / r) := two_mul_cos_pos hr3
  have hest := norm_star_wordMatrix_zigzag_sub_le hr G hQ c hfit bw lw (-1) hε hbw hlw W hW
  rw [eval₂_jones_platClosure_platOrientation r (2 * Q) hr3 (by omega) W h, ← mul_sub,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    mul_one, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hd0.le]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg norm ?_) hest)
    (pow_nonneg hd0.le _)
  rw [map_neg, map_one]
  ring

/-! ### The exponent of the phase is computed in polynomial time -/

/-- One letter of the pass for the exponent of the phase, the position of the letter and the sum
being in unary. -/
def phaseStepU (r : ℕ) (st : List Bool × List Unit) (x : List Unit × Bool) :
    List Bool × List Unit :=
  (orientSwap st.1 x.1.length,
    st.2 ++ List.replicate (crossingExponent r x.2
      (st.1.getD x.1.length false == !st.1.getD (x.1.length + 1) false)) ())

/-- The exponent of the phase of a word on numbers in unary, in unary: `q` is half the number
of strands. -/
def phaseExponentU (r : ℕ) (q : List Unit) (W : List (List Unit × Bool)) : List Unit :=
  (W.foldl (phaseStepU r) (q.flatMap fun _ => [true, false], [])).2

/-- The pass on numbers in unary is the pass, in unary. -/
theorem foldl_phaseStepU (r : ℕ) (W : List (ℕ × Bool)) (st : List Bool × ℕ) :
    (unaryWord W).foldl (phaseStepU r) (st.1, List.replicate st.2 ()) =
      ((W.foldl (phaseStep r) st).1, List.replicate (W.foldl (phaseStep r) st).2 ()) := by
  induction W generalizing st with
  | nil => rfl
  | cons x W ih =>
    have e : phaseStepU r (st.1, List.replicate st.2 ()) (List.replicate x.1 (), x.2) =
        ((phaseStep r st x).1, List.replicate (phaseStep r st x).2 ()) := by
      simp only [phaseStepU, phaseStep, List.length_replicate, ← List.replicate_add]
    rw [unaryWord, List.map_cons, List.foldl_cons, List.foldl_cons, e]
    exact ih _

/-- The exponent of the phase, on numbers in unary, is that exponent in unary. -/
theorem phaseExponentU_unaryWord (r n : ℕ) (W : List (ℕ × Bool)) :
    phaseExponentU r (List.replicate n ()) (unaryWord W) =
      List.replicate (phaseExponent r n W) () := by
  have hinit : ((List.replicate n ()).flatMap fun _ => [true, false]) =
      (List.range n).flatMap fun _ => [true, false] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ', List.flatMap_append, ih, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
  unfold phaseExponentU phaseExponent
  rw [hinit]
  exact congrArg Prod.snd
    (foldl_phaseStepU r W ((List.range n).flatMap fun _ => [true, false], 0))

/-- The numbers `crossingExponent` are at most `3 r + 3`. -/
theorem crossingExponent_le (r : ℕ) (b s : Bool) : crossingExponent r b s ≤ 3 * r + 3 := by
  unfold crossingExponent
  split_ifs <;> omega

section PolyTime

open Complexity

variable {γ : Type} [PCode γ]

/-- One letter of the pass for the exponent makes the state larger by at most `3 r + 7`. -/
theorem size_phaseStepU_le (r : ℕ) (st : List Bool × List Unit) (x : List Unit × Bool) :
    PCode.size (phaseStepU r st x) ≤ PCode.size st + (3 * r + 7) := by
  have h₁ := length_orientSwap_le st.1 x.1.length
  have h₂ := crossingExponent_le r x.2
    (st.1.getD x.1.length false == !st.1.getD (x.1.length + 1) false)
  rw [phaseStepU, size_prod, size_prod]
  dsimp only
  rw [size_list_bool, size_list_bool, size_append, size_replicate_unit]
  omega

/-- The exponent of the phase of the plat closure of a word, in unary, is computed in polynomial
time. -/
theorem polyTime_phaseExponentU (r : ℕ) {q : γ → List Unit} {W : γ → List (List Unit × Bool)}
    (hq : PolyTime q) (hW : PolyTime W) : PolyTime fun y => phaseExponentU r (q y) (W y) := by
  have hstep : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
      phaseStepU r p.2.1 p.2.2 := by
    have hst : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool => p.2.1.1 := by
      fun_prop
    have h₀ : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        List.replicate p.2.2.1.length () :=
      PolyTime.length (by fun_prop)
    have h₁ : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        List.replicate (p.2.2.1.length + 1) () :=
      PolyTime.length (f := fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        () :: p.2.2.1) (by fun_prop)
    have h₂ : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        List.replicate (p.2.2.1.length + 2) () :=
      PolyTime.length (f := fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        () :: () :: p.2.2.1) (by fun_prop)
    have hg₀ := PolyTime.listGetD hst h₀ (polyTime_const false)
    have hg₁ := PolyTime.listGetD hst h₁ (polyTime_const false)
    have hswap := (PolyTime.take h₀ hst).append (hg₁.cons (hg₀.cons (PolyTime.drop h₂ hst)))
    have hfl : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool => p.2.2.2 := by
      fun_prop
    have hc : ∀ k : ℕ, PolyTime fun _ : γ × (List Bool × List Unit) × List Unit × Bool =>
        List.replicate k () := fun k => polyTime_const _
    have hexp : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool =>
        List.replicate (crossingExponent r p.2.2.2
          (p.2.1.1.getD p.2.2.1.length false == !p.2.1.1.getD (p.2.2.1.length + 1) false)) () := by
      refine (PolyTime.bif hfl
        (PolyTime.bif hg₀ (PolyTime.bif hg₁ (hc (r + 3)) (hc (r - 3)))
          (PolyTime.bif hg₁ (hc (r - 3)) (hc (r + 3))))
        (PolyTime.bif hg₀ (PolyTime.bif hg₁ (hc (3 * r - 3)) (hc (3 * r + 3)))
          (PolyTime.bif hg₁ (hc (3 * r + 3)) (hc (3 * r - 3))))).congr fun p => ?_
      cases p.2.2.2 <;> cases p.2.1.1.getD p.2.2.1.length false <;>
        cases p.2.1.1.getD (p.2.2.1.length + 1) false <;> simp [crossingExponent]
    have hout : PolyTime fun p : γ × (List Bool × List Unit) × List Unit × Bool => p.2.1.2 := by
      fun_prop
    exact hswap.prodMk (hout.append hexp)
  have hfold : PolyTime fun y => (W y).foldl (phaseStepU r)
      ((q y).flatMap fun _ => [true, false], []) :=
    PolyTime.foldl_of_size_le_add (f := fun (_ : γ) st x => phaseStepU r st x) hstep
      (by fun_prop) hW (Polynomial.C (3 * r + 7)) fun c b a _ => by
        rw [Polynomial.eval_C]
        exact size_phaseStepU_le r b a
  unfold phaseExponentU
  fun_prop

/-- The exponent of the phase of the plat closure of a word is computed in unary in polynomial
time from half the number of strands and the word, in unary. -/
theorem polyTime_phaseExponent (r : ℕ) :
    PolyTime fun p : List Unit × List (List Unit × Bool) =>
      List.replicate (phaseExponent r p.1.length (p.2.map fun a => (a.1.length, a.2))) () := by
  have h : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      phaseExponentU r p.1 p.2 := polyTime_phaseExponentU r (by fun_prop) (by fun_prop)
  refine h.congr fun p => ?_
  have h₁ : p.1 = List.replicate p.1.length () := eq_replicate_length_unit p.1
  have h₂ : p.2 = unaryWord (p.2.map fun a => (a.1.length, a.2)) := by
    simp only [unaryWord, List.map_map, Function.comp_def, ← eq_replicate_length_unit]
    exact (List.map_id' _).symm
  conv_lhs => rw [h₁, h₂]
  exact phaseExponentU_unaryWord r _ _

end PolyTime

end JonesCounting
