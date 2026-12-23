import Canon.Lemmas.JonesApproximation.HardnessScaled
import Canon.Lemmas.JonesApproximation.InstanceAnswer
import Canon.Lemmas.JonesApproximation.OrientationCode
import Canon.Lemmas.JonesApproximation.PurePhaseWord
import Canon.Lemmas.JonesApproximation.ReductionScaled

/-!
# Hardness of the approximation of the Jones polynomial with the window `(1 / M) d ^ (n - 1)`

The last step of the proof that every promise problem of bounded-error quantum polynomial time
reduces to the approximation of the Jones polynomial of an oriented plat closure at `e^{πi/k}`
within `(1 / M) d ^ (n - 1)`, `d = 2 cos(π/k)`, for instances that carry the orientation and the
accuracy `M`.

* `JonesApproximation.polyTimeTuringReducibleRel_instance_of_reduction`: a function computed in
  polynomial time whose value on an input is the instance made of the word `P⁻¹ L P` of the
  circuit on that input, an orientation of its plat closure and the accuracy `80 k`, reduces the
  promise problem of the circuits to the approximation problem.
* `JonesApproximation.isBQPHard_instance`: for `k ≥ 5`, `k ≠ 6`, and gates with efficiently
  computable entries, the approximation problem is hard for bounded-error quantum polynomial
  time.
-/

namespace JonesApproximation

open Complexity Quantum JonesRep LinkPoly LaurentPolynomial

/-- **One question to the approximation problem decides a promise problem.** Let `k ≥ 5`, and let
the block words `comp i m` of the gates of the reduction and `lw m` of the gate `diag(1, ē)`,
`e = marginPhase k`, have matrices whose squared Frobenius distance to the matrices `Uhat` is at
most `1 / m ^ 2`. Let the circuits `δ n` on `n + a(n)` qubits give `1` on the first qubit with
probability at least `2/3` on the inputs of `Y` and at most `1/3` on the inputs of `No`. Let `F`
be computed in polynomial time and send every input `x` to the code of an instance: the braid
word on `2 * (2 * (q + 3))` strands, `q = |x| + a(|x|)`, whose letters are those of the word
`P⁻¹ L P` of the steps of the reduction, an orientation of its plat closure and the accuracy
`80 k`. If every string has an answer of length at most `B₀` of its length for the problem of
approximating, for an instance with a word on `2n` strands and the accuracy `M`, the Jones
polynomial of the oriented plat closure at `e^{πi/k}` within `(1 / M) d ^ (n - 1)`, then the
promise problem `(Y, No)` is polynomial-time Turing reducible to that problem restricted to
answers of length at most `B₀ + C`. -/
theorem polyTimeTuringReducibleRel_instance_of_reduction {k : ℕ} (h5 : 5 ≤ k) {K : ℕ}
    (G : Fin K → Gate)
    (comp : ∀ i, ℕ → List (Fin (4 * ((reductionGates G i).1 + 2) - 1) × Bool))
    (hcomp : ∀ i, ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
      ((wordMatrix k (4 * ((reductionGates G i).1 + 2)) 1 (comp i m) -
        Uhat (r := k) (by omega) (reductionGates G i).2.1) P P') ≤ 1 / (m : ℝ) ^ 2)
    (lw : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool))
    (hlw : ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
      ((wordMatrix k (4 * (1 + 2)) 1 (lw m) -
        Uhat (r := k) (by omega) (phaseGate (star (marginPhase k)))) P P') ≤ 1 / (m : ℝ) ^ 2)
    {Y No : Set (List Bool)} (a : Polynomial ℕ) (δ : ℕ → List (Fin K × ℕ))
    (hpr : ∀ x : List Bool,
      (x ∈ Y → ∃ hq : 0 < x.length + a.eval x.length,
        2 / 3 ≤ measureProb (circuitMatrix G (x.length + a.eval x.length) (δ x.length))
          (fun i => x.getD i false) {y | y ⟨0, hq⟩ = true}) ∧
      (x ∈ No → ∃ hq : 0 < x.length + a.eval x.length,
        measureProb (circuitMatrix G (x.length + a.eval x.length) (δ x.length))
          (fun i => x.getD i false) {y | y ⟨0, hq⟩ = true} ≤ 1 / 3))
    {F : List Bool → List Bool} (hF : PolyFun F)
    (hval : ∀ x : List Bool,
      ∃ (W : List (Fin (2 * (2 * (x.length + a.eval x.length + 3)) - 1) × Bool))
        (o : (Braid.platClosure (2 * (x.length + a.eval x.length + 3)) W).Orientation),
        natWord W = reductionWordNat k (fun i m => natWord (comp i m)) (fun m => natWord (lw m))
            (reductionSteps G (x.length + a.eval x.length) (δ x.length) x) ∧
          F x = instanceCode (2 * (x.length + a.eval x.length + 3)) W o (80 * k))
    (B₀ C : Polynomial ℕ)
    (hB₀ : ∀ x : List Bool, ∃ y : List Bool, y.length ≤ B₀.eval x.length ∧
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y - eval₂ (Int.castRingHom ℂ)
              (Circle.toUnits (Circle.exp (Real.pi / k)))
              (jones (Braid.platClosure n w) o)‖ <
            1 / (M : ℝ) * (2 * Real.cos (Real.pi / k)) ^ (n - 1)) :
    PolyTimeTuringReducibleRel
      (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
      (IsBQPHard.shortAnswers (B₀ + C) fun (x y : List Bool) =>
        ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
          (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
            ‖dyadicOfBits y - eval₂ (Int.castRingHom ℂ)
                (Circle.toUnits (Circle.exp (Real.pi / k)))
                (jones (Braid.platClosure n w) o)‖ <
              1 / (M : ℝ) * (2 * Real.cos (Real.pi / k)) ^ (n - 1)) := by
  refine polyTimeTuringReducibleRel_shortAnswers_of_karp_post (D := Set.univ) (E := Set.univ)
    (F := F) (Post := postProcess k) (hF.polyFunOn _) ((polyFun_postProcess k).polyFunOn _)
    (B₀ + C) (fun _ _ => trivial) ?_ (fun _ _ _ _ _ => trivial) ?_
  · -- every question has a short answer
    intro x _
    obtain ⟨y, hylen, hy⟩ := hB₀ (F x)
    refine ⟨y, hy, ?_⟩
    rw [Polynomial.eval_add]
    exact hylen.trans (Nat.le_add_right _ _)
  · -- every answer decides the promise problem
    intro x u _ hR _
    obtain ⟨W, o, hW, hFx⟩ := hval x
    have hk0 : 1 ≤ 80 * k := by omega
    have hu := hR _ W o (80 * k) (by omega) hk0 hFx
    constructor
    · intro hxY
      obtain ⟨hq, hP⟩ := (hpr x).1 hxY
      exact (postProcess_of_window_exp h5 (M := 80 * k) le_rfl G comp hcomp lw hlw hq
        (δ x.length) x (by omega) W hW o u hu).1 hP
    · intro hxN
      obtain ⟨hq, hP⟩ := (hpr x).2 hxN
      exact (postProcess_of_window_exp h5 (M := 80 * k) le_rfl G comp hcomp lw hlw hq
        (δ x.length) x (by omega) W hW o u hu).2 hP

/-- The phase `marginPhase k` is an algebraic number: its real and imaginary parts are
rational. -/
theorem isAlgebraic_marginPhase (k : ℕ) : IsAlgebraic ℤ (marginPhase k) := by
  rw [marginPhase_eq_ratCast]
  have hrat : ∀ q : ℚ, IsAlgebraic ℤ (q : ℂ) := fun q =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraic_ratCast ℚ q)
  exact (hrat _).add ((hrat _).mul Complex.isIntegral_int_I.isAlgebraic)

/-- **The approximation of the Jones polynomial of an oriented plat closure within
`(1 / M) d ^ (n - 1)` is hard for bounded-error quantum polynomial time.** Let `k ≥ 5`, `k ≠ 6`,
and let the gates of `G` have efficiently computable entries. The problem that asks, for an
instance made of a braid word on `2n` strands, an orientation of its plat closure and an
accuracy `M ≥ 1`, for a dyadic number within `(1 / M) d ^ (n - 1)`, `d = 2 cos(π/k)`, of the
Jones polynomial of the oriented plat closure at `e^{πi/k}` is hard for the promise problems
that the circuits over `G` solve with bounded error: the reduction sends an input to the word
`P⁻¹ L P` of the circuit on that input, with the block word of the gate `diag(1, ē)` chosen so
that its strands come back to their positions, the orientation of the plat closure in which the
strands that start at the even positions point down, and the accuracy `80 k`. -/
theorem isBQPHard_instance {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {K : ℕ} (G : Fin K → Gate)
    (hE : ∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) :
    IsBQPHard G fun (x y : List Bool) =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y - eval₂ (Int.castRingHom ℂ)
              (Circle.toUnits (Circle.exp (Real.pi / k)))
              (jones (Braid.platClosure n w) o)‖ <
            1 / (M : ℝ) * (2 * Real.cos (Real.pi / k)) ^ (n - 1) := by
  obtain ⟨B₀, hB₀⟩ := exists_polynomial_short_answer_instance (r := k) (by omega)
  refine ⟨B₀, fun C Y No hprom => ?_⟩
  obtain ⟨a, g, δ, -, hδ, hprob⟩ := hprom
  obtain ⟨comp, hcompPT, hcompAcc⟩ := exists_polyTime_blockWords h5 h6 (reductionGates G)
    (isApproxComputable_snoc_notGate G hE)
  obtain ⟨lw, hlwPT, hlwAcc, hlwPure⟩ := exists_polyTime_blockWord_phaseGate_pure h5 h6
    (z := star (marginPhase k)) (by rw [norm_star, norm_marginPhase])
    (Complex.isAlgebraic_conj_of_isAlgebraic (isAlgebraic_marginPhase k))
  have hmap : ∀ {N : ℕ} (W : List (Fin N × Bool)),
      (natWord W).map Prod.fst = W.map fun x => x.1.val := fun W => by
    simp [natWord, Function.comp_def]
  refine polyTimeTuringReducibleRel_instance_of_reduction h5 G comp hcompAcc lw hlwAcc a δ
    (fun x => measureProb_first_of_promise G (δ x.length) (fun i => x.getD i false) (hprob x))
    (polyFun_reductionScaled k G hδ a comp hcompPT lw hlwPT orientNumbersNat
      polyTime_orientNumbersNat (80 * k)) (fun x => ?_) B₀ C hB₀
  obtain ⟨W, hW, hcode⟩ := exists_instanceCode_eq_reductionScaled k G δ a comp lw
    orientNumbersNat (80 * k) x
  have hp : Braid.platPerm (W.map fun x => x.1.val) = 1 := by
    rw [← hmap, hW]
    exact platPerm_reductionWordNat k _ (fun m => by rw [hmap]; exact hlwPure m) _
  exact ⟨W, Braid.platOrientation W hp, hW,
    hcode _ (orientationNumbers_platOrientation W hp)⟩

end JonesApproximation
