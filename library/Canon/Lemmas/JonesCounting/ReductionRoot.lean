import Canon.Lemmas.Braid.PlatAlternating
import Canon.Lemmas.JonesCounting.AltWord
import Canon.Lemmas.JonesCounting.DecodeBasis
import Canon.Lemmas.JonesCounting.PlatComponents
import Canon.Lemmas.JonesCounting.PlatQuestion
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesCounting.Reduction
import Canon.Lemmas.JonesCounting.RootField
import Canon.Lemmas.JonesCounting.ValueTransfer

/-!
# Counting reduces to the Jones polynomial at every root of unity outside `1, 2, 3, 4, 6`

Let `ω` be a root of unity none of whose powers `2, 3, 4, 6` is one, `z` a square root of it and
`b` any basis of `ℚ(z)` over `ℚ`. Every function in #P is computed in polynomial time with one
question to an oracle that writes, in the basis `b`, the value at `t ^ (1 / 2) = z` of the Jones
polynomial of an alternating oriented link diagram, given by its record word followed by the
three rows of bits of `LinkPoly.jones_evaluation_dichotomy`.

The proof is that of `JonesCounting.polyTimeTuringReducible_jones_of_counting_circuit`, which
treats `z = e^{πi/r}` and the basis of the powers, with four changes.

* The field. With `r` the order of `ω`, the field `ℚ(z)` is isomorphic to `ℚ(e^{πi/r})` by a map
  `τ` that sends `z` to `σ e^{πi/r}`, `σ = ±1` (`JonesCounting.exists_algEquiv_adjoin_exp_pi`).
  The Jones polynomial of a link of `k` components has only terms of the parity of `k - 1`, so
  `τ` sends the value at `z` to `σ ^ (k - 1)` times the value at `e^{πi/r}`
  (`JonesCounting.map_eval₂_jones_of_map_eq`), and `k` modulo two is found by a pass over the
  braid word (`JonesCounting.numComponentsB_platClosure_mod_two`): the sign is a power of
  `e^{πi/(2r)}` that is added to the exponent of the phase.
* The basis. The coordinates of the value in the basis `b` are its coordinates in the images
  `τ (b i)`, numbers of `ℚ(e^{πi/r})`, and the decoder works with any such numbers
  (`JonesCounting.exists_polyTime_decode_of_mem_adjoin`).
* The diagram. Every letter of the query word whose sign is not that of the parity of its index
  is replaced by `4 r - 1` letters of the other sign (`JonesCounting.altWord`). The matrix of
  the word in the path model and the permutation of its strands do not change
  (`JonesCounting.wordMatrix_altWord`, `JonesCounting.platPerm_altWord`), and the plat closure
  is an alternating diagram (`Braid.isAlternating_platClosure`).
* The question. It is the record word of the plat closure followed by its rows of bits
  (`JonesApproximation.bitRows_platClosure_eq`), which determines the Jones polynomial
  (`JonesCounting.jones_eq_of_markedCode_eq`). The reduction is stated one step before the
  oracle machine, as a reduction by questions (`Complexity.QueryReducible`), so that it can be
  carried to other ways of writing the diagrams and the values.

## Main results

* `JonesCounting.queryReducible_jones_of_counting_circuit_of_root_of_unity`: the reduction from
  counting with circuits to any function problem whose instances include the plat closures of
  the braid words whose letters have the sign of the parity of their index, with input words
  computed in polynomial time, and whose answers give, through a program that runs in
  polynomial time, rational coordinates of the value of the Jones polynomial at `z` with
  respect to a fixed finite family of numbers of `ℚ(z)`.
* `JonesCounting.queryReducible_jones_of_root`: every function in #P is computed by one question
  about the value of the Jones polynomial at a unit `s` of any field with a finite basis over
  `ℚ` and a homomorphism `φ` to `ℂ`, `φ s ^ 2` being such a root of unity, for any family of
  oriented diagrams that contains those plat closures, the input word of
  `LinkPoly.jones_evaluation_dichotomy` and the values written in that basis: the coordinates
  are carried to the subfield `ℚ(φ s)` of `ℂ` by a `ℚ`-linear map
  (`JonesCounting.exists_linearMap_eq_of_map_eq`,
  `JonesCounting.map_eval₂_jones_eq_map_eval₂_jones`).
* `JonesCounting.queryReducible_jones_alternating_of_root`: its case of the alternating diagrams
  with a component and any basis of `ℚ(z)`; so the evaluation at `ω` on alternating diagrams
  is #P-hard (`Complexity.sharpPHard_of_queryReducible`).
-/

namespace JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

open Complexity JonesApproximation JonesRep Quantum Quantum.Wire Complexity.CircuitAcceptance
  UnitaryApprox IntermediateField LinkPoly

/-- **The Jones polynomial of a word with the matrix of the query of a circuit.** As
`JonesCounting.norm_eval₂_jones_platClosure_sub_le`, for the plat closure of any word `W'` on
the same strands whose strands come back to their positions and whose matrix in the path model
is that of the query word `W` of the circuit: the value at `e^{πi/r}` differs from
`d ^ N (-1) ^ N ζ ^ E (1 - 2 p)` by at most `d ^ N (2 T + 1) ε`, with `E` the exponent of the
phase of `W'`. -/
theorem norm_eval₂_jones_platClosure_sub_le_of_wordMatrix_eq {r Q : ℕ} (hr : 4 ≤ r)
    {ι : Type*} (G : ι → Quantum.Gate) (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate (-1))) a b) ≤ ε ^ 2)
    (W : List (Fin (2 * (2 * Q) - 1) × Bool))
    (hW : natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c)
    (W' : List (Fin (2 * (2 * Q) - 1) × Bool))
    (hW' : wordMatrix r (2 * (2 * Q)) 1 W' = wordMatrix r (2 * (2 * Q)) 1 W)
    (h : Braid.platPerm (W'.map fun x => x.1.val) = 1) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure (2 * Q) W') (Braid.platOrientation W' h)) -
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (2 * Q - 1) * (-1) ^ (2 * Q - 1) *
          Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
            phaseExponent r (2 * Q) (natWord W') *
          (1 - 2 * (Quantum.measureProb (Quantum.circuitMatrix G Q c) (fun _ => false)
            {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * Real.cos (Real.pi / r)) ^ (2 * Q - 1) * ((2 * c.length + 1) * ε) := by
  have hr3 : 3 ≤ r := by omega
  have hd0 : 0 < 2 * Real.cos (Real.pi / r) := two_mul_cos_pos hr3
  have hest := norm_star_wordMatrix_zigzag_sub_le hr G hQ c hfit bw lw (-1) hε hbw hlw W hW
  rw [eval₂_jones_platClosure_platOrientation r (2 * Q) hr3 (by omega) W' h, hW', ← mul_sub,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    mul_one, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hd0.le]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg norm ?_) hest)
    (pow_nonneg hd0.le _)
  rw [map_neg, map_one]
  ring

/-- The number `e^{πi/(2r)}` to the power `2 r j` is `(-1) ^ j`. -/
theorem exp_pi_div_two_mul_pow_two_mul_mul {r : ℕ} (hr : r ≠ 0) (j : ℕ) :
    Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ (2 * r * j) = (-1) ^ j := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have e : ((2 * r : ℕ) : ℂ) * (((Real.pi / (2 * r) : ℝ) : ℂ) * Complex.I) =
      Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [pow_mul, ← Complex.exp_nat_mul, e, Complex.exp_pi_mul_I]

/-- **The value at `z` through the isomorphism of the fields.** Let `τ` be an isomorphism of
`ℚ(z)` onto `ℚ(e^{πi/r})` that sends `z` to `σ e^{πi/r}`, `σ = ±1`, and `D` an oriented diagram
with `k ≥ 1` components. The image under `τ` of the value of the Jones polynomial of `D` at
`t ^ (1 / 2) = z` is, as a complex number, `σ ^ (k - 1)` times the value at
`t ^ (1 / 2) = e^{πi/r}`. -/
theorem coe_algEquiv_eval₂_jones {z : ℂ} {r : ℕ}
    (τ : ℚ⟮z⟯ ≃ₐ[ℚ] ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) (σ : ℤˣ)
    (hτ : ((τ (AdjoinSimple.gen ℚ z) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      ((σ : ℤ) : ℂ) * Complex.exp (Real.pi * Complex.I / r))
    (s : (ℚ⟮z⟯)ˣ) (hs : ((s : ℚ⟮z⟯) : ℂ) = z) (D : Diagram.PD) (o : D.Orientation)
    (hk : 0 < D.numComponentsB) :
    ((τ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones D o)) :
        ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      ((σ : ℤ) : ℂ) ^ (D.numComponentsB - 1) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones D o) := by
  have hgen : AdjoinSimple.gen ℚ (Complex.exp (Real.pi * Complex.I / r)) ≠ 0 := fun h0 =>
    Complex.exp_ne_zero (Real.pi * Complex.I / r) (by
      rw [← AdjoinSimple.coe_gen ℚ (Complex.exp (Real.pi * Complex.I / r)), h0]
      rfl)
  have hs' : (((Units.mk0 _ hgen : (ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)ˣ) :
      ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) = Complex.exp (Real.pi * Complex.I / r) :=
    AdjoinSimple.coe_gen ℚ _
  have hsgen : (s : ℚ⟮z⟯) = AdjoinSimple.gen ℚ z :=
    Subtype.ext (hs.trans (AdjoinSimple.coe_gen ℚ z).symm)
  have hφ : (τ : ℚ⟮z⟯ →+* ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) s =
      ((σ : ℤ) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) * (Units.mk0 _ hgen : (ℚ⟮_⟯)ˣ) := by
    apply Subtype.ext
    rw [hsgen]
    refine hτ.trans ?_
    rw [IntermediateField.coe_mul, hs']
    rfl
  have h := map_eval₂_jones_of_map_eq (τ : ℚ⟮z⟯ →+* ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)
    s (Units.mk0 _ hgen) σ hφ D o hk
  have h' := congrArg (fun v : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯ => (v : ℂ)) h
  refine h'.trans ?_
  change ((((σ : ℤ) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) ^ (D.numComponentsB - 1) *
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)
      (Units.mk0 _ hgen) (jones D o) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) = _
  rw [IntermediateField.coe_mul, IntermediateField.coe_pow, coe_eval₂_jones hs']
  rfl

/-- The sign `σ ^ (k - 1)` as a power of `e^{πi/(2r)}`: for `k ≥ 1` of the parity of
`2 Q + P / 6`, it is `e^{πi/(2r)}` to the power `2 r κ (P / 6 + 1)`, where `κ` is `0` for
`σ = 1` and `1` for `σ = -1`. -/
theorem intCast_units_pow_eq_exp_pow {r : ℕ} (hr : r ≠ 0) (σ : ℤˣ) {k Q P : ℕ} (hk : 0 < k)
    (hpar : k % 2 = (2 * Q + P / 6) % 2) :
    ((σ : ℤ) : ℂ) ^ (k - 1) =
      Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
        (2 * r * (if σ = 1 then 0 else 1) * (P / 6 + 1)) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [if_pos rfl, Nat.mul_zero, Nat.zero_mul, pow_zero, Units.val_one, Int.cast_one, one_pow]
  · rw [if_neg (by decide), Nat.mul_one, exp_pi_div_two_mul_pow_two_mul_mul hr, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_pow_eq_pow_mod_two,
      neg_one_pow_eq_pow_mod_two (P / 6 + 1)]
    congr 1
    omega

/-- **Counting with circuits reduces to the Jones polynomial at a root of unity.** Let `ω` be
a root of unity none of whose powers `2, 3, 4, 6` is one and `z` a square root of it. Let a
function problem, with instances written by `enc₂` and values by `out₂`, answer for the Jones
polynomial at `t ^ (1 / 2) = z` of alternating plat closures, in this sense. For every braid
word `w` on `2 m ≥ 2` strands whose strands come back to their positions and whose letters have
the sign of the parity of their index:

* some instance has the word of the numbers `nums m w` followed by the bits `bits m w`, which
  are computed in polynomial time from `m` and the letters in unary;
* for every instance `a` with that word, the program `read`, which runs in polynomial time,
  turns the word of the value of `a` into the numerators and denominators of rational numbers
  `c i` with `∑ i, c i • β i` the value of the Jones polynomial of the plat closure of `w`,
  oriented by `Braid.platOrientation`, for a fixed finite family `β` of numbers of `ℚ(z)`;
* the word of the value of `a` is no longer than `B` of the number of letters plus `m`.

Let the circuits `c x` over the five gates be written in polynomial time on `Q x ≥ 3` qubits,
`Q x` and `e x` being computed in unary, every gate with two idle qubits to its right, and let
the first qubit of `c x` applied to the zero state show `1` with probability `g x / 2 ^ e x`,
`g x ≤ 2 ^ e x`. Then `g` is computed by one question to the function problem. -/
theorem queryReducible_jones_of_counting_circuit_of_root_of_unity
    {ω z : ℂ} (hz : z ^ 2 = ω) (hroot : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1)
    (s : (ℚ⟮z⟯)ˣ) (hs : ((s : ℚ⟮z⟯) : ℂ) = z)
    {α₂ β₂ : Type} {enc₂ : α₂ → List Computability.Γ'} {out₂ : β₂ → List Computability.Γ'}
    {f₂ : α₂ → β₂} {nums : ℕ → List (ℕ × Bool) → List ℕ}
    {bits : ℕ → List (ℕ × Bool) → List Bool}
    (hnums : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      nums p.1.length (p.2.map fun a => (a.1.length, a.2)))
    (hbits : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      bits p.1.length (p.2.map fun a => (a.1.length, a.2)))
    (hinst : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool)),
      Braid.platPerm (w.map fun x => x.1.val) = 1 → 1 ≤ m →
      (∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0)) →
      ∃ a, enc₂ a = natListCode (nums m (natWord w)) ++
        (bits m (natWord w)).map Computability.Γ'.bit)
    {read : List Computability.Γ' → List (ℕ × Bool)} (hread : PolyTime read)
    {nb : ℕ} (β : Fin nb → ℚ⟮z⟯)
    (hval : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun x => x.1.val) = 1), 1 ≤ m →
      (∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0)) →
      ∀ a, enc₂ a = natListCode (nums m (natWord w)) ++
          (bits m (natWord w)).map Computability.Γ'.bit →
        ∃ c : Fin nb → ℚ,
          read (out₂ (f₂ a)) = (List.finRange nb).flatMap (fun i =>
            [((c i).num.natAbs, decide ((c i).num < 0)), ((c i).den, false)]) ∧
          ∑ i, c i • β i = LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s
            (jones (Braid.platClosure m w) (Braid.platOrientation w h)))
    (B : Polynomial ℕ)
    (hlen : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool)),
      Braid.platPerm (w.map fun x => x.1.val) = 1 → 1 ≤ m →
      (∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0)) →
      ∀ a, enc₂ a = natListCode (nums m (natWord w)) ++
          (bits m (natWord w)).map Computability.Γ'.bit →
        (out₂ (f₂ a)).length ≤ B.eval (w.length + m))
    {g : List Bool → ℕ} {c : List Bool → List (Fin 5 × ℕ)} {Q e : List Bool → ℕ}
    (hc : PolyTime c) (hQ : PolyTime fun x => List.replicate (Q x) ())
    (he : PolyTime fun x => List.replicate (e x) ())
    (hspec : ∀ x, 3 ≤ Q x ∧ (∀ t ∈ c x, t.2 + ((countGate t.1).1 + 2) ≤ Q x) ∧ g x ≤ 2 ^ e x ∧
      ∀ hQ : 0 < Q x, measureProb (circuitMatrix countGate (Q x) (c x)) (fun _ => false)
        {y | y ⟨0, hQ⟩ = true} = (g x : ℝ) / 2 ^ e x) :
    QueryReducible g enc₂ out₂ f₂ := by
  obtain ⟨r, σ, τ, h5, h6, hτ⟩ := exists_algEquiv_adjoin_exp_pi hz hroot hnot
  have hr4 : 4 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  obtain ⟨comp, hcomp, hcompε⟩ :=
    exists_polyTime_blockWords_exp h5 h6 countGate isApproxComputable_countGate
  obtain ⟨lw, hlw, hlwε, hpure⟩ := exists_polyTime_blockWord_phaseGate_pure_exp h5 h6
    (z := -1) (by rw [norm_neg, norm_one]) isAlgebraic_one.neg
  obtain ⟨dec, hdec, hdecspec⟩ := exists_polyTime_decode_of_mem_adjoin (r := r) (by omega)
    (fun i : Fin nb => ((τ (β i) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ))
    (fun i => (τ (β i)).2)
  -- the accuracy, the alternating query word and the exponent kept for the post-processing
  obtain ⟨M, hMdef⟩ : ∃ M : List Bool → ℕ, ∀ x, M x = e x + (c x).length + 6 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Wn, hWn⟩ : ∃ Wn : List Bool → List (ℕ × Bool), ∀ x, Wn x = altWordNat r
      (queryWordNat (fun i => natWord (comp i (M x))) (natWord (lw (M x))) (c x)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = if σ = 1 then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨Ex, hEx⟩ : ∃ Ex : List Bool → ℕ, ∀ x, Ex x = phaseExponent r (2 * Q x) (Wn x) +
      2 * r * κ * (phaseExponent 3 (2 * Q x) (Wn x) / 6 + 1) := ⟨_, fun _ => rfl⟩
  have hM : PolyTime fun x => List.replicate (M x) () :=
    ((he.append hc.length).append (polyTime_const (List.replicate 6 ()))).congr fun x => by
      rw [hMdef, List.replicate_append_replicate, List.replicate_append_replicate]
  have hle : ∀ x, ∀ t ∈ c x, t.2 ≤ Q x := fun x t ht => by
    have := (hspec x).2.1 t ht
    omega
  have hW : PolyTime fun x => unaryWord (Wn x) :=
    (polyTime_unaryWord_altWordNat r
      (polyTime_unaryWord_queryWordNat comp hcomp lw hlw hc hQ hle hM)).congr fun x => by
      rw [hWn]
  have h2Q : PolyTime fun x => List.replicate (2 * Q x) () :=
    (hQ.append hQ).congr fun x => by rw [List.replicate_append_replicate, two_mul]
  have hunary : ∀ W : List (ℕ × Bool), ((unaryWord W).map fun a => (a.1.length, a.2)) = W :=
    fun W => by simp [unaryWord, Function.comp_def]
  have hnum : PolyTime fun x => nums (2 * Q x) (Wn x) :=
    (hnums.comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hbit : PolyTime fun x => bits (2 * Q x) (Wn x) :=
    (hbits.comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hword : PolyTime fun p : List Bool × List ℕ × List Bool =>
      (p.2.1.flatMap fun n =>
        (if n = 0 then [Computability.Γ'.bit false]
          else (n.bits.map Computability.Γ'.bit).reverse) ++ [Computability.Γ'.comma]) ++
        p.2.2.map Computability.Γ'.bit := by
    have hb : PolyTime Computability.Γ'.bit := PolyTime.of_bool _
    fun_prop
  have hqs : PolyTime fun x => [natListCode (nums (2 * Q x) (Wn x)) ++
      (bits (2 * Q x) (Wn x)).map Computability.Γ'.bit] :=
    (PolyTime.map (g := fun (_ : List Bool) (q : List ℕ × List Bool) =>
        natListCode q.1 ++ q.2.map Computability.Γ'.bit) hword
      ((hnum.prodMk hbit).cons (polyTime_const []))).congr fun _ => rfl
  have hE : PolyTime fun x => List.replicate (phaseExponent r (2 * Q x) (Wn x)) () :=
    ((polyTime_phaseExponent r).comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hP3 : PolyTime fun x => List.replicate (phaseExponent 3 (2 * Q x) (Wn x)) () :=
    ((polyTime_phaseExponent 3).comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hP6 : PolyTime fun x => List.replicate (phaseExponent 3 (2 * Q x) (Wn x) / 6) () :=
    PolyTime.unary_of_le ((PolyTime.of_unary hP3).natDiv (polyTime_const 6)) hP3
      fun x => Nat.div_le_self _ _
  have hP6' : PolyTime fun x =>
      List.replicate (phaseExponent 3 (2 * Q x) (Wn x) / 6 + 1) () :=
    (hP6.append (polyTime_const [()])).congr fun x => List.replicate_succ'.symm
  have hExu : PolyTime fun x => List.replicate (Ex x) () :=
    (hE.append (PolyTime.unaryMul (polyTime_const (List.replicate (2 * r * κ) ())) hP6')).congr
      fun x => by rw [hEx, List.replicate_append_replicate]
  have hN : PolyTime fun x => List.replicate (2 * Q x - 1) () :=
    (PolyTime.drop (polyTime_const (List.replicate 1 ())) h2Q).congr fun x => by
      rw [List.drop_replicate]
  have hpost : PolyTime fun p : List Bool × List (List Computability.Γ') =>
      dec (read (p.2.getD 0 [])) (2 * Q p.1 - 1) (Ex p.1) (e p.1) :=
    (hdec.comp ((hread.comp (PolyTime.listGetD PolyTime.snd'
      (polyTime_const (List.replicate 0 ())) (polyTime_const []))).prodMk
        ((hN.comp PolyTime.fst').prodMk
          ((hExu.comp PolyTime.fst').prodMk (he.comp PolyTime.fst'))))).congr fun p => by
      simp only [List.length_replicate]
  -- the size of the diagram of the question
  obtain ⟨qs, hqsize⟩ := (hW.prodMk h2Q).size_le
  have hsize : ∀ x, (Wn x).length + 2 * Q x ≤
      (qs.comp (Polynomial.C 2 * Polynomial.X)).eval x.length := fun x => by
    have h₁ := hqsize x
    rw [size_prod] at h₁
    dsimp only at h₁
    rw [size_replicate_unit, size_list_bool] at h₁
    have h₂ := length_le_size (unaryWord (Wn x))
    have h₃ : (unaryWord (Wn x)).length = (Wn x).length := by simp [unaryWord]
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  -- the query word as a braid word whose strands come back to their positions
  have hword : ∀ x, ∃ W : List (Fin (2 * (2 * Q x) - 1) × Bool), natWord W = Wn x ∧
      Braid.platPerm (W.map fun y => y.1.val) = 1 ∧
      (∀ y ∈ W, y.2 = decide (y.1.val % 2 = 0)) ∧
      ∃ W₀ : List (Fin (2 * (2 * Q x) - 1) × Bool),
        natWord W₀ =
          queryWordNat (fun i => natWord (comp i (M x))) (natWord (lw (M x))) (c x) ∧
        wordMatrix r (2 * (2 * Q x)) 1 W = wordMatrix r (2 * (2 * Q x)) 1 W₀ := fun x => by
    obtain ⟨W₀, hW₀, hp₀⟩ := exists_natWord_eq_queryWordNat countGate (hspec x).1
      (fun i => comp i (M x)) (lw (M x)) (c x) (hspec x).2.1 (hpure (M x))
    exact ⟨altWord r W₀, by rw [natWord_altWord, hW₀, hWn],
      (platPerm_altWord (by omega) W₀).trans hp₀, snd_eq_of_mem_altWord r W₀, W₀, hW₀,
      wordMatrix_altWord (by omega) W₀⟩
  have h1Q : ∀ x, 1 ≤ 2 * Q x := fun x => by
    have := (hspec x).1
    omega
  refine ⟨_, _, B.comp (qs.comp (Polynomial.C 2 * Polynomial.X)), hqs, hpost,
    fun x q hq => ?_, fun x a ha => ?_, fun x l hl => ?_⟩
  · -- the question is the word of an instance
    obtain ⟨W, hW', hp, hsign, -⟩ := hword x
    obtain ⟨a, ha⟩ := hinst W hp (h1Q x) hsign
    rw [List.mem_singleton.1 hq, ← hW']
    exact ⟨a, ha⟩
  · -- the answers are short
    obtain ⟨W, hW', hp, hsign, -⟩ := hword x
    rw [List.mem_singleton, ← hW'] at ha
    refine (hlen W hp (h1Q x) hsign a ha).trans (Polynomial.eval_le_eval_comp_nat B _ ?_)
    have h₁ : W.length = (Wn x).length := by
      rw [← hW']
      simp [natWord]
    rw [h₁]
    exact hsize x
  · -- the answer gives the number
    obtain ⟨W, hW', hp, hsign, W₀, hW₀, hmat⟩ := hword x
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      rcases l with _ | ⟨a, _ | ⟨a', l⟩⟩
      · exact absurd hl (by simp)
      · exact ⟨a, rfl⟩
      · exact absurd hl (by simp)
    have ha : enc₂ a = natListCode (nums (2 * Q x) (natWord W)) ++
        (bits (2 * Q x) (natWord W)).map Computability.Γ'.bit := by
      rw [hW']
      exact List.singleton_inj.1 hl
    obtain ⟨cf, hcf, hcfsum⟩ := hval W hp (h1Q x) hsign a ha
    change dec (read (([a].map fun a => out₂ (f₂ a)).getD 0 [])) (2 * Q x - 1) (Ex x) (e x) = g x
    rw [List.map_cons, List.map_nil, List.getD_cons_zero, hcf]
    refine hdecspec _ _ _ _ _ (hspec x).2.2.1 ?_
    have hk := numComponentsB_platClosure_pos (n := 2 * Q x) (h1Q x) W
    have hpar := numComponentsB_platClosure_mod_two W hp
    rw [hW'] at hpar
    have hsum : (∑ i : Fin nb, ((cf i : ℚ) : ℂ) *
        ((τ (β i) : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ)) =
        ((τ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s
          (jones (Braid.platClosure (2 * Q x) W) (Braid.platOrientation W hp))) :
          ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) := by
      rw [← hcfsum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_rat_smul, IntermediateField.coe_smul, Rat.smul_def]
    rw [hsum, coe_algEquiv_eval₂_jones τ σ hτ s hs _ _ hk,
      intCast_units_pow_eq_exp_pow hr0 σ hk hpar, hEx, pow_add, ← hκ]
    have hQ3 : 0 + (1 + 2) ≤ Q x := by
      have := (hspec x).1
      omega
    have hest := norm_eval₂_jones_platClosure_sub_le_of_wordMatrix_eq hr4 countGate hQ3 (c x)
      (hspec x).2.1 (fun i => comp i (M x)) (lw (M x)) (ε := 1 / 2 ^ M x) (by positivity)
      (fun i => hcompε i (M x)) (hlwε (M x)) W₀ hW₀ W hmat hp
    rw [hW', (hspec x).2.2.2 (by omega)] at hest
    have hd0 : 0 < 2 * Real.cos (Real.pi / r) := two_mul_cos_pos (by omega)
    have hfac : Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          (2 * r * κ * (phaseExponent 3 (2 * Q x) (Wn x) / 6 + 1)) *
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Circle.toUnits (Circle.exp (Real.pi / r)))
            (jones (Braid.platClosure (2 * Q x) W) (Braid.platOrientation W hp)) -
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (2 * Q x - 1) * (-1) ^ (2 * Q x - 1) *
            (Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
                phaseExponent r (2 * Q x) (Wn x) *
              Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
                (2 * r * κ * (phaseExponent 3 (2 * Q x) (Wn x) / 6 + 1))) *
          (1 - 2 * ((g x : ℂ) / 2 ^ e x)) =
        Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
            (2 * r * κ * (phaseExponent 3 (2 * Q x) (Wn x) / 6 + 1)) *
          (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Circle.toUnits (Circle.exp (Real.pi / r)))
              (jones (Braid.platClosure (2 * Q x) W) (Braid.platOrientation W hp)) -
            ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (2 * Q x - 1) * (-1) ^ (2 * Q x - 1) *
              Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
                phaseExponent r (2 * Q x) (Wn x) *
              (1 - 2 * (((g x : ℝ) / 2 ^ e x : ℝ) : ℂ))) := by
      push_cast
      ring
    rw [hfac, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    refine hest.trans ?_
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd0.le _)).trans_eq (mul_one_div _ _)
    rw [hMdef]
    exact_mod_cast two_mul_add_one_mul_le (e x) (c x).length

/-- Two ring homomorphisms into one ring that agree on two units carry the values of the Jones
polynomial of an oriented diagram at these units to one element. -/
theorem map_eval₂_jones_eq_map_eval₂_jones {K₁ K₂ R : Type*} [CommRing K₁] [CommRing K₂]
    [CommRing R] (φ₁ : K₁ →+* R) (φ₂ : K₂ →+* R) (s₁ : K₁ˣ) (s₂ : K₂ˣ) (h : φ₁ s₁ = φ₂ s₂)
    (D : Diagram.PD) (o : D.Orientation) :
    φ₁ (LaurentPolynomial.eval₂ (Int.castRingHom K₁) s₁ (jones D o)) =
      φ₂ (LaurentPolynomial.eval₂ (Int.castRingHom K₂) s₂ (jones D o)) := by
  rw [eval₂_jones_eq_jonesAt, eval₂_jones_eq_jonesAt, map_jonesAt, map_jonesAt]
  congr 1
  exact Units.ext h

/-- For a homomorphism `φ` of a field `L` into `ℂ` and a subfield `F` of `ℂ` there is a
`ℚ`-linear map from `L` to `F` that sends every element whose image under `φ` lies in `F` to
that image. -/
theorem exists_linearMap_eq_of_map_eq {L : Type*} [Field L] [Algebra ℚ L] (φ : L →+* ℂ)
    (F : IntermediateField ℚ ℂ) :
    ∃ π : L →ₗ[ℚ] F, ∀ (y : L) (y' : F), φ y = (y' : ℂ) → π y = y' := by
  let W : Submodule ℚ L :=
    { carrier := {y | φ y ∈ F}
      add_mem' := fun {x y} hx hy => by
        change φ (x + y) ∈ F
        rw [map_add]
        exact F.add_mem hx hy
      zero_mem' := by
        change φ 0 ∈ F
        rw [map_zero]
        exact F.zero_mem
      smul_mem' := fun c {x} hx => by
        change φ (c • x) ∈ F
        rw [map_rat_smul]
        exact F.smul_mem hx }
  let f : W →ₗ[ℚ] F :=
    { toFun := fun y => ⟨φ y, y.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ (x : L) (y : L))
      map_smul' := fun c x => Subtype.ext (map_rat_smul φ c (x : L)) }
  obtain ⟨π, hπ⟩ := f.exists_extend
  refine ⟨π, fun y y' h => ?_⟩
  have hy : y ∈ W := by
    change φ y ∈ F
    rw [h]
    exact y'.2
  have e : π y = f ⟨y, hy⟩ := by
    rw [← hπ]
    rfl
  rw [e]
  exact Subtype.ext h

/-- **Counting reduces by one question to the Jones polynomial at a root of unity outside
`1, 2, 3, 4, 6`.** Let `s` be a unit of a field `K` with a finite basis `b` over `ℚ` and
`φ : K →+* ℂ`, such that `φ s ^ 2` is a root of unity none of whose powers `2, 3, 4, 6` is one.
Let the instances `a : α₂` be oriented diagrams `ι a`, among them the plat closure, with the
orientation `Braid.platOrientation`, of every braid word on `2 m ≥ 2` strands whose strands come
back to their positions and whose letters have the sign of the parity of their index. Then
every function in #P is computed by one question to the problem of writing, in the basis `b`,
the value at `t ^ (1 / 2) = s` of the Jones polynomial of the diagram of an instance, given by
its record word followed by its three rows of bits. The coordinates in `b` are carried to the
subfield `ℚ(φ s)` of `ℂ` by a `ℚ`-linear map. -/
theorem queryReducible_jones_of_root {K : Type} [Field K] [Algebra ℚ K] (φ : K →+* ℂ) (s : Kˣ)
    (hroot : ∃ m : ℕ, 0 < m ∧ (φ s ^ 2) ^ m = 1)
    (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), (φ s ^ 2) ^ k = 1) {n : ℕ}
    (b : Module.Basis (Fin n) ℚ K)
    {α₂ : Type} (ι : α₂ → Σ D : Diagram.PD, D.Orientation)
    (hι : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun x => x.1.val) = 1), 1 ≤ m →
      (∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0)) →
      ∃ a, ι a = ⟨Braid.platClosure m w, Braid.platOrientation w h⟩)
    {g : List Bool → ℕ} (hg : Complexity.SharpP g) :
    Complexity.QueryReducible g
      (fun a : α₂ => (ι a).1.recordCode (ι a).2 ++
        ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          List.ofFn (ι a).2.loopDir).map Computability.Γ'.bit)
      (Complexity.coordinateCode b)
      (fun a : α₂ =>
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones (ι a).1 (ι a).2)) := by
  obtain ⟨c, Q, e, hc, hQ, he, hspec⟩ := exists_counting_circuit hg
  obtain ⟨Bq, hBq⟩ := exists_polynomial_length_coordinateCode_eval₂_jones_le b s
  have hbits : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      platBits p.1.length (p.2.map fun a => (a.1.length, a.2)) :=
    polyTime_platBits_of (by fun_prop) (by fun_prop)
  -- the unit of `ℚ(φ s)` with the value `φ s`
  have hgen : AdjoinSimple.gen ℚ (φ s) ≠ 0 := fun h0 => (s.isUnit.map φ).ne_zero (by
    rw [← AdjoinSimple.coe_gen ℚ (φ s), h0]
    rfl)
  have hs₀ : (((Units.mk0 _ hgen : (ℚ⟮φ s⟯)ˣ) : ℚ⟮φ s⟯) : ℂ) = φ s := AdjoinSimple.coe_gen ℚ _
  obtain ⟨π, hπ⟩ := exists_linearMap_eq_of_map_eq φ ℚ⟮φ s⟯
  -- the word of the plat closure of a braid word
  have henc : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun y => y.1.val) = 1),
      (Braid.platClosure m w).recordCode (Braid.platOrientation w h) ++
          ((List.ofFn fun c => (Braid.platClosure m w).isOver
              ((c, 0) : Fin (Braid.platClosure m w).numCrossings × ZMod 4)) ++
            (List.ofFn fun c => (Braid.platOrientation w h).out
              ((c, 0) : Fin (Braid.platClosure m w).numCrossings × ZMod 4)) ++
            List.ofFn (Braid.platOrientation w h).loopDir).map Computability.Γ'.bit =
        natListCode (platRecordNumbers m (natWord w)) ++
          (platBits m (natWord w)).map Computability.Γ'.bit := fun w h =>
    congrArg₂ (· ++ ·) (recordCode_platClosure_eq w h)
      (congrArg (List.map Computability.Γ'.bit) (bitRows_platClosure_eq w h))
  -- an instance with the input word of a plat closure has its Jones polynomial
  have hjones : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun x => x.1.val) = 1) (a : α₂),
      (ι a).1.recordCode (ι a).2 ++
          ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
            List.ofFn (ι a).2.loopDir).map Computability.Γ'.bit =
        natListCode (platRecordNumbers m (natWord w)) ++
          (platBits m (natWord w)).map Computability.Γ'.bit →
      jones (ι a).1 (ι a).2 = jones (Braid.platClosure m w) (Braid.platOrientation w h) :=
    fun w h a ha => jones_eq_of_markedCode_eq (ha.trans (henc w h).symm)
  refine queryReducible_jones_of_counting_circuit_of_root_of_unity rfl hroot hnot
    (Units.mk0 _ hgen) hs₀ polyTime_platRecordNumbers hbits (fun w h hm hw => ?_)
    polyTime_intPairs (fun i => π (b i)) (fun w h _ _ a ha => ?_) Bq
    (fun {m} w h _ _ a ha => ?_) hc hQ he hspec
  · obtain ⟨a, ha⟩ := hι w h hm hw
    refine ⟨a, ?_⟩
    rw [← henc w h, ha]
  · refine ⟨fun i => b.repr (LaurentPolynomial.eval₂ (Int.castRingHom K) s
      (jones (ι a).1 (ι a).2)) i, ?_, ?_⟩
    · show intPairs (coordinateCode b _) = _
      rw [coordinateCode, intPairs_intListCode, map_coordinateList]
    · have e₁ : ∑ i, b.repr (LaurentPolynomial.eval₂ (Int.castRingHom K) s
          (jones (ι a).1 (ι a).2)) i • π (b i) =
          π (LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones (ι a).1 (ι a).2)) := by
        conv_rhs => rw [← b.sum_repr (LaurentPolynomial.eval₂ (Int.castRingHom K) s
          (jones (ι a).1 (ι a).2))]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul π _ _).symm
      rw [e₁, hjones w h a ha]
      exact hπ _ _ (map_eval₂_jones_eq_map_eval₂_jones φ (algebraMap ℚ⟮φ s⟯ ℂ) s
        (Units.mk0 _ hgen) hs₀.symm _ _)
  · show (coordinateCode b (LaurentPolynomial.eval₂ (Int.castRingHom K) s
      (jones (ι a).1 (ι a).2))).length ≤ _
    rw [hjones w h a ha]
    refine (hBq _ _).trans (Polynomial.eval_mono_nat Bq ?_)
    have h₂ : (Braid.platClosure m w).loops ≤ m := by
      rw [loops_platClosure_eq_loopCountNat]
      unfold loopCountNat
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    exact Nat.add_le_add_left h₂ _

/-- **Counting reduces by one question to the Jones polynomial at a root of unity outside
`1, 2, 3, 4, 6`, on alternating diagrams.** Let `ω` be a root of unity none of whose powers
`2, 3, 4, 6` is one, `z` a square root of it and `b` a basis of `ℚ(z)` over `ℚ`. Every function
in #P is computed by one question to the problem of writing in the basis `b` the value at
`t ^ (1 / 2) = z` of the Jones polynomial of an alternating oriented diagram with at least one
component, given by its record word followed by its three rows of bits. -/
theorem queryReducible_jones_alternating_of_root {ω z : ℂ} (hz : z ^ 2 = ω)
    (hroot : ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) (s : (ℚ⟮z⟯)ˣ)
    (hs : ((s : ℚ⟮z⟯) : ℂ) = z) {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮z⟯)
    {g : List Bool → ℕ} (hg : Complexity.SharpP g) :
    Complexity.QueryReducible g
      (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
          x.1.1.IsAlternating} =>
        x.1.1.1.recordCode x.1.1.2 ++
          ((List.ofFn fun c => x.1.1.1.isOver ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => x.1.1.2.out ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
            List.ofFn x.1.1.2.loopDir).map Computability.Γ'.bit)
      (Complexity.coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1.1 x.1.1.2)) := by
  have hω : algebraMap ℚ⟮z⟯ ℂ s ^ 2 = ω := by
    rw [← hz]
    exact congrArg (· ^ 2) hs
  exact queryReducible_jones_of_root (algebraMap ℚ⟮z⟯ ℂ) s (hω ▸ hroot) (hω ▸ hnot) b
    (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
      x.1.1.IsAlternating} => x.1.1)
    (fun w h hm hw => ⟨⟨⟨⟨Braid.platClosure _ w, Braid.platOrientation w h⟩,
      numComponentsB_platClosure_pos hm w⟩, Braid.isAlternating_platClosure w hw⟩, rfl⟩) hg

end JonesCounting
