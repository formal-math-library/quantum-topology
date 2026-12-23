import Canon.Complexity.Counting
import Canon.Lemmas.Complexity.QueryPostKept
import Canon.Lemmas.JonesApproximation.BlockWordExp
import Canon.Lemmas.JonesApproximation.Circuit.Gates
import Canon.Lemmas.JonesCounting.Circuit
import Canon.Lemmas.JonesCounting.Coordinates
import Canon.Lemmas.JonesCounting.Decode
import Canon.Lemmas.JonesCounting.ExactValue
import Canon.Lemmas.JonesCounting.NatListCode
import Canon.Lemmas.JonesCounting.Post
import Canon.Lemmas.JonesCounting.Query
import Canon.Lemmas.JonesCounting.RecordCodeJones
import Canon.Lemmas.LinkPoly.JonesCoordinateLength

/-!
# Counting with circuits reduces to the Jones polynomial at a root of unity

Let `r ≥ 5`, `r ≠ 6`, and let `g x / 2 ^ e x` be the probability that circuits `c x` over the
five gates of `JonesCounting.countGate`, written in polynomial time, show `1` on their first
qubit. Then the function `g` is polynomial-time Turing reducible to the evaluation of the Jones
polynomial of an oriented link diagram at `t ^ (1 / 2) = e^{πi/r}`, the value being written in
the basis of the powers of `e^{πi/r}`.

The reduction asks one question: the plat closure of the braid word `P⁻¹ L P` of the circuit
`c x`, with block words of accuracy `2 ^ (-(e x + T + 6))`, `T` the number of steps, and with
the phase gate `diag(1, -1)`. Its Jones polynomial is within `d ^ N / 2 ^ (e x + 2)` of
`d ^ N (-1) ^ N ζ ^ E (1 - 2 g x / 2 ^ e x)` (`JonesCounting.norm_eval₂_jones_platClosure_sub_le`),
so the exact value, read in the basis of the powers, gives `g x`
(`JonesCounting.exists_polyTime_decode`).

* `JonesCounting.isApproxComputable_countGate`: the entries of the five gates.
* `JonesCounting.polyTimeTuringReducible_jones_of_counting_circuit`: the reduction.
-/

namespace JonesCounting

open Complexity JonesApproximation Quantum Quantum.Wire Complexity.CircuitAcceptance
  UnitaryApprox IntermediateField LinkPoly

/-- The entries of the five gates of the counting circuits are approximated in polynomial
time. -/
theorem isApproxComputable_countGate (i : Fin 5) (x y : Fin (countGate i).1 → Bool) :
    IsApproxComputable ((countGate i).2.1 x y) := by
  revert x y
  fin_cases i
  · exact isApproxComputable_permMatrix (mcxPerm 0)
  · exact isApproxComputable_permMatrix (mcxPerm 1)
  · exact isApproxComputable_permMatrix (mcxPerm 2)
  · exact isApproxComputable_permMatrix swapPerm
  · exact isApproxComputable_hadamard

/-- **Counting with circuits reduces to the Jones polynomial at `e^{πi/r}`.** Let `r ≥ 5`,
`r ≠ 6`. Let `rn` compute in polynomial time, from half the number of strands and the letters in
unary, numbers that write the record word of the oriented plat closure of every braid word whose
strands come back to their positions. Let the circuits `c x` over the five gates be written in
polynomial time on `Q x ≥ 3` qubits, `Q x` and `e x` being computed in unary, every gate with
two idle qubits to its right, and let the first qubit of `c x` applied to the zero state show
`1` with probability `g x / 2 ^ e x`, `g x ≤ 2 ^ e x`. Then the problem of computing `g` is
polynomial-time Turing reducible to the problem of writing, in the basis of the powers of
`e^{πi/r}`, the value at `t ^ (1 / 2) = e^{πi/r}` of the Jones polynomial of an oriented link
diagram given by its record word. -/
theorem polyTimeTuringReducible_jones_of_counting_circuit {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6)
    (s : (ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)ˣ)
    (hs : ((s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) : ℂ) =
      Complex.exp (Real.pi * Complex.I / r))
    {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯)
    (hb : ∀ i, b i = (s : ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) ^ (i : ℕ))
    {rn : ℕ → List (ℕ × Bool) → List ℕ}
    (hrn : PolyTime fun p : List Unit × List (List Unit × Bool) =>
      rn p.1.length (p.2.map fun a => (a.1.length, a.2)))
    (hrec : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun x => x.1.val) = 1),
      (Braid.platClosure m w).recordCode (Braid.platOrientation w h) =
        Complexity.natListCode (rn m (natWord w)))
    {g : List Bool → ℕ} {c : List Bool → List (Fin 5 × ℕ)} {Q e : List Bool → ℕ}
    (hc : PolyTime c) (hQ : PolyTime fun x => List.replicate (Q x) ())
    (he : PolyTime fun x => List.replicate (e x) ())
    (hspec : ∀ x, 3 ≤ Q x ∧ (∀ t ∈ c x, t.2 + ((countGate t.1).1 + 2) ≤ Q x) ∧ g x ≤ 2 ^ e x ∧
      ∀ hQ : 0 < Q x, measureProb (circuitMatrix countGate (Q x) (c x)) (fun _ => false)
        {y | y ⟨0, hQ⟩ = true} = (g x : ℝ) / 2 ^ e x) :
    PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g
      (fun x : Σ D : Diagram.PD, D.Orientation => x.1.recordCode x.2)
      (Complexity.coordinateCode b)
      (fun x : Σ D : Diagram.PD, D.Orientation =>
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) s
          (jones x.1 x.2)) := by
  have hr4 : 4 ≤ r := by omega
  obtain ⟨comp, hcomp, hcompε⟩ :=
    exists_polyTime_blockWords_exp h5 h6 countGate isApproxComputable_countGate
  obtain ⟨lw, hlw, hlwε, hpure⟩ := exists_polyTime_blockWord_phaseGate_pure_exp h5 h6
    (z := -1) (by rw [norm_neg, norm_one]) isAlgebraic_one.neg
  obtain ⟨Bq, hBq⟩ := exists_polynomial_length_coordinateCode_eval₂_jones_le b s
  obtain ⟨dec, hdec, hdecspec⟩ := exists_polyTime_decode (r := r) (by omega) n
  obtain ⟨Post, hPost, hPostspec⟩ := exists_polyFun_post hdec
  -- the accuracy, the query word and the numbers kept for the post-processing
  obtain ⟨M, hMdef⟩ : ∃ M : List Bool → ℕ, ∀ x, M x = e x + (c x).length + 6 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Wn, hWn⟩ : ∃ Wn : List Bool → List (ℕ × Bool), ∀ x, Wn x =
      queryWordNat (fun i => natWord (comp i (M x))) (natWord (lw (M x))) (c x) :=
    ⟨_, fun _ => rfl⟩
  have hM : PolyTime fun x => List.replicate (M x) () :=
    ((he.append hc.length).append (polyTime_const (List.replicate 6 ()))).congr fun x => by
      rw [hMdef, List.replicate_append_replicate, List.replicate_append_replicate]
  have hle : ∀ x, ∀ t ∈ c x, t.2 ≤ Q x := fun x t ht => by
    have := (hspec x).2.1 t ht
    omega
  have hW : PolyTime fun x => unaryWord (Wn x) :=
    (polyTime_unaryWord_queryWordNat comp hcomp lw hlw hc hQ hle hM).congr fun x => by
      rw [hWn]
  have h2Q : PolyTime fun x => List.replicate (2 * Q x) () :=
    (hQ.append hQ).congr fun x => by rw [List.replicate_append_replicate, two_mul]
  have hunary : ∀ W : List (ℕ × Bool), ((unaryWord W).map fun a => (a.1.length, a.2)) = W :=
    fun W => by simp [unaryWord, Function.comp_def]
  have hnum : PolyTime fun x => rn (2 * Q x) (Wn x) :=
    (hrn.comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hE : PolyTime fun x => List.replicate (phaseExponent r (2 * Q x) (Wn x)) () :=
    ((polyTime_phaseExponent r).comp (h2Q.prodMk hW)).congr fun x => by
      simp only [List.length_replicate, hunary]
  have hN : PolyTime fun x => List.replicate (2 * Q x - 1) () :=
    (PolyTime.drop (polyTime_const (List.replicate 1 ())) h2Q).congr fun x => by
      rw [List.drop_replicate]
  have hA : PolyTime fun x => unaryCodeU [List.replicate (2 * Q x - 1) (),
      List.replicate (phaseExponent r (2 * Q x) (Wn x)) (), List.replicate (e x) ()] :=
    polyTime_unaryCodeU (hN.cons (hE.cons (he.cons (polyTime_const []))))
  -- the size of the diagram of the question
  obtain ⟨qs, hqs⟩ := (hW.prodMk h2Q).size_le
  have hsize : ∀ x, (Wn x).length + 2 * Q x ≤
      (qs.comp (Polynomial.C 2 * Polynomial.X)).eval x.length := fun x => by
    have h₁ := hqs x
    rw [size_prod] at h₁
    dsimp only at h₁
    rw [size_replicate_unit, size_list_bool] at h₁
    have h₂ := length_le_size (unaryWord (Wn x))
    have h₃ : (unaryWord (Wn x)).length = (Wn x).length := by simp [unaryWord]
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  -- the query word as a braid word whose strands come back to their positions
  have hword : ∀ x, ∃ W : List (Fin (2 * (2 * Q x) - 1) × Bool), natWord W = Wn x ∧
      Braid.platPerm (W.map fun y => y.1.val) = 1 := fun x => by
    rw [hWn]
    exact exists_natWord_eq_queryWordNat countGate (hspec x).1 (fun i => comp i (M x))
      (lw (M x)) (c x) (hspec x).2.1 (hpure (M x))
  have hjones : ∀ x (W : List (Fin (2 * (2 * Q x) - 1) × Bool)), natWord W = Wn x →
      ∀ hp : Braid.platPerm (W.map fun y => y.1.val) = 1,
      ∀ a : Σ D : Diagram.PD, D.Orientation,
        a.1.recordCode a.2 = Complexity.natListCode (rn (2 * Q x) (Wn x)) →
        jones a.1 a.2 =
          jones (Braid.platClosure (2 * Q x) W) (Braid.platOrientation W hp) :=
    fun x W hW' hp a ha => jones_eq_of_recordCode_eq (ha.trans (by rw [← hW', hrec W hp]))
  refine polyTimeTuringReducible_of_query_kept_post
    (Q := fun x => Complexity.natListCode (rn (2 * Q x) (Wn x)))
    (A := fun x => unaryCodeU [List.replicate (2 * Q x - 1) (),
      List.replicate (phaseExponent r (2 * Q x) (Wn x)) (), List.replicate (e x) ()])
    (Post := Post) (polyFun_natListCode hnum) hA.polyFun hPost
    (Bq.comp (qs.comp (Polynomial.C 2 * Polynomial.X))) (fun x => ?_) (fun x a ha => ?_)
    fun x a ha => ?_
  · -- the question is the record word of a diagram
    obtain ⟨W, hW', hp⟩ := hword x
    exact ⟨⟨Braid.platClosure (2 * Q x) W, Braid.platOrientation W hp⟩, by
      rw [← hW']
      exact hrec W hp⟩
  · -- the answers are short
    obtain ⟨W, hW', hp⟩ := hword x
    rw [hjones x W hW' hp a ha]
    refine (hBq _ _).trans (Polynomial.eval_le_eval_comp_nat Bq _ ?_)
    have h₁ : (Braid.platClosure (2 * Q x) W).numCrossings = (Wn x).length := by
      rw [← hW']
      simp [natWord]
      rfl
    have h₂ : (Braid.platClosure (2 * Q x) W).loops ≤ 2 * Q x := by
      rw [loops_platClosure_eq_loopCountNat]
      unfold loopCountNat
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    exact (by omega : _ ≤ (Wn x).length + 2 * Q x).trans (hsize x)
  · -- the answer gives the number
    obtain ⟨W, hW', hp⟩ := hword x
    rw [hjones x W hW' hp a ha, coordinateCode, hPostspec, map_coordinateList]
    refine congrArg Computability.encodeNat (hdecspec _ _ _ _ _ (hspec x).2.2.1 ?_)
    rw [← coe_eq_sum_repr hs hb, coe_eval₂_jones hs]
    have hQ3 : 0 + (1 + 2) ≤ Q x := by
      have := (hspec x).1
      omega
    have hest := norm_eval₂_jones_platClosure_sub_le hr4 countGate hQ3 (c x) (hspec x).2.1
      (fun i => comp i (M x)) (lw (M x)) (ε := 1 / 2 ^ M x) (by positivity)
      (fun i => hcompε i (M x)) (hlwε (M x)) W (by rw [hW', hWn]) hp
    rw [hW', (hspec x).2.2.2 (by omega)] at hest
    refine le_of_eq_of_le (congrArg norm ?_) (hest.trans ?_)
    · push_cast
      ring
    · have hd0 : 0 < 2 * Real.cos (Real.pi / r) := two_mul_cos_pos (by omega)
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd0.le _)).trans_eq (mul_one_div _ _)
      rw [hMdef]
      exact_mod_cast two_mul_add_one_mul_le (e x) (c x).length

end JonesCounting
