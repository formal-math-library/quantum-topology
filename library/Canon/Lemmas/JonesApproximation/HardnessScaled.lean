import Canon.Lemmas.JonesApproximation.Hardness
import Canon.Lemmas.JonesApproximation.PlatFormula.Parity

/-!
# The reduction to the Jones polynomial at `e^{πi/k}` with a window scaled by `d ^ (n - 1)`

The reduction of a promise problem of bounded-error quantum polynomial time to the additive
approximation of the Jones polynomial of a plat closure, for the problem in which the square root
of the variable is `e^{πi/k}` and the window of an instance on `2n` strands with accuracy `M` has
the radius `(1 / M) d ^ (n - 1)`, `d = 2 cos(π/k)`. The reduction function and the
post-processing are those of the problem with the window of Aharonov, Jones and Landau; this file
gives the step in which the answer is used.

* `JonesApproximation.exists_eval₂_jones_platClosure_exp_eq`: the Jones polynomial of a plat
  closure at `e^{πi/k}` is `ω d ^ (n - 1)` times the conjugate of the entry of the matrix of the
  word at the zigzag walk, with `ω ^ (4k) = 1`.
* `JonesApproximation.norm_sub_le_of_norm_sub_lt_scaled`,
  `JonesApproximation.norm_sub_le_of_norm_sub_lt_scaled_of_le`: the arithmetic of the scaled
  window.
* `JonesApproximation.postProcess_of_window_exp`: every answer in the scaled window of the query
  with an accuracy `M ≥ 80 k` decides the circuit.
-/

namespace JonesApproximation

open Complexity Quantum JonesRep LinkPoly LaurentPolynomial

/-- **The plat formula at `e^{πi/k}`, with its phase packaged.** The Jones polynomial of the
plat closure of a braid word on `2n` strands, evaluated with `e^{πi/k}` as the square root of the
variable, is `ω * d ^ (n - 1)` times the complex conjugate of the entry of the matrix of the word
at the walk `1, 2, 1, …, 2, 1`, for a complex number `ω` of absolute value one with
`ω ^ (4k) = 1`; here `d = 2 cos(π/k)`. -/
theorem exists_eval₂_jones_platClosure_exp_eq (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ (4 * k) = 1 ∧
      eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / k)))
          (jones (Braid.platClosure n w) o) =
        ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) *
          star (wordMatrix k (2 * n) 1 w (zigzag k n hk) (zigzag k n hk)) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.exp ((Real.pi / (2 * k) : ℝ) * Complex.I) := ⟨_, rfl⟩
  have hz1 : ‖z‖ = 1 := by rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hz4 : z ^ (4 * k) = 1 := by
    have e : ((4 * k : ℕ) : ℂ) * (((Real.pi / (2 * k) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      field_simp
      ring
    rw [hz, ← Complex.exp_nat_mul, e, Complex.exp_two_pi_mul_I]
  have hd : ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (two_mul_cos_pos hk).ne')
  have h := eval₂_jones_platClosure_exp k n hk hn w o
  rw [← hz] at h
  refine ⟨(-1) ^ (n - 1) * ∏ c : Fin w.length,
    z ^ crossingExponent k (w.get c).2 (o.out (c, 0) == o.out (c, 1)), ?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    exact Finset.prod_eq_one fun c _ => by rw [norm_pow, hz1, one_pow]
  · rw [mul_pow, ← pow_mul, ← Finset.prod_pow]
    have e1 : (-1 : ℂ) ^ ((n - 1) * (4 * k)) = 1 := by
      rw [mul_comm, mul_assoc, pow_mul]
      norm_num
    rw [e1, one_mul]
    exact Finset.prod_eq_one fun c _ => by rw [← pow_mul, mul_comm, pow_mul, hz4, one_pow]
  · rw [div_eq_iff hd] at h
    rw [h]
    ring

/-- The scaled window of the answer. Let `k ≥ 3`, `d = 2 cos(π/k)`, and let `ω` have absolute
value one. If `a` is within `η` of `ζ`, the number `u` lies in the window of radius
`ρ d ^ (n - 1)` around `ω d ^ (n - 1) a`, and `ρ + η ≤ 1 / (40 k)`, then `u` is within
`d ^ (n - 1) / (40 k)` of `ω d ^ (n - 1) ζ`. -/
theorem norm_sub_le_of_norm_sub_lt_scaled {k : ℕ} (hk : 3 ≤ k) {n : ℕ} {ρ η : ℝ}
    {ω a ζ u : ℂ} (hω : ‖ω‖ = 1) (ha : ‖a - ζ‖ ≤ η) (hc : ρ + η ≤ 1 / (40 * k))
    (hu : ‖u - ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) * a‖ <
      ρ * (2 * Real.cos (Real.pi / k)) ^ (n - 1)) :
    ‖u - ω * (((2 * Real.cos (Real.pi / k)) ^ (n - 1) : ℝ) : ℂ) * ζ‖ ≤
      (2 * Real.cos (Real.pi / k)) ^ (n - 1) / (40 * k) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * Real.cos (Real.pi / k) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ two_mul_cos_pos hk
  rw [← hd] at hu ⊢
  have hpow : 0 < d ^ (n - 1) := pow_pos hd0 _
  have h1 : u - ω * ((d ^ (n - 1) : ℝ) : ℂ) * ζ =
      (u - ω * (d : ℂ) ^ (n - 1) * a) + ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ) := by
    push_cast
    ring
  have h2 : ‖ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ)‖ ≤ d ^ (n - 1) * η := by
    rw [norm_mul, norm_mul, hω, one_mul, Complex.norm_real, Real.norm_of_nonneg hpow.le]
    exact mul_le_mul_of_nonneg_left ha hpow.le
  calc ‖u - ω * ((d ^ (n - 1) : ℝ) : ℂ) * ζ‖
      ≤ ‖u - ω * (d : ℂ) ^ (n - 1) * a‖ + ‖ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ)‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ ≤ ρ * d ^ (n - 1) + d ^ (n - 1) * η := add_le_add hu.le h2
    _ = d ^ (n - 1) * (ρ + η) := by ring
    _ ≤ d ^ (n - 1) * (1 / (40 * k)) := mul_le_mul_of_nonneg_left hc hpow.le
    _ = d ^ (n - 1) / (40 * k) := by ring

/-- The scaled window of the answer for an amplitude known to precision `(2 T + 1) / m`. Let
`k ≥ 3`, `d = 2 cos(π/k)`, let `ω` have absolute value one, let `M ≥ 80 k`, and let `a` be within
`(2 T + 1) / m` of `ζ`, where `m ≥ 80 k (2 T + 1)`. Then every number `u` in the window of radius
`(1 / M) d ^ (n - 1)` around `ω d ^ (n - 1) a` is within `d ^ (n - 1) / (40 k)` of
`ω d ^ (n - 1) ζ`. -/
theorem norm_sub_le_of_norm_sub_lt_scaled_of_le {k : ℕ} (hk : 3 ≤ k) {n M : ℕ}
    (hM : 80 * k ≤ M) {T m : ℕ} (hm : 80 * k * (2 * T + 1) ≤ m) {ω a ζ u : ℂ} (hω : ‖ω‖ = 1)
    (ha : ‖a - ζ‖ ≤ (2 * T + 1) * (1 / (m : ℝ)))
    (hu : ‖u - ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) * a‖ <
      1 / (M : ℝ) * (2 * Real.cos (Real.pi / k)) ^ (n - 1)) :
    ‖u - ω * (((2 * Real.cos (Real.pi / k)) ^ (n - 1) : ℝ) : ℂ) * ζ‖ ≤
      (2 * Real.cos (Real.pi / k)) ^ (n - 1) / (40 * k) := by
  have hk0 : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hM' : (80 : ℝ) * k ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM'
  have hm' : (80 : ℝ) * k * (2 * T + 1) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm'
  have h1 : (1 : ℝ) / M ≤ 1 / (80 * k) := by
    rw [div_le_div_iff₀ hM0 (by positivity)]
    linarith
  have h2 : (2 * (T : ℝ) + 1) * (1 / m) ≤ 1 / (80 * k) := by
    rw [mul_one_div, div_le_div_iff₀ hm0 (by positivity)]
    linarith
  have h3 : (1 : ℝ) / M + (2 * (T : ℝ) + 1) * (1 / m) ≤ 1 / (40 * k) := by
    have e : (1 : ℝ) / (40 * k) = 1 / (80 * k) + 1 / (80 * k) := by
      field_simp
      norm_num
    rw [e]
    exact add_le_add h1 h2
  exact norm_sub_le_of_norm_sub_lt_scaled hk hω ha h3 hu

/-- **An answer in the scaled window decides the circuit.** Let `k ≥ 5`, `d = 2 cos(π/k)`, let
`M ≥ 80 k`, and let the block words `comp i m` of the gates of the reduction and `lw m` of the
gate `diag(1, ē)`, `e = marginPhase k`, have matrices whose squared Frobenius distance to the
matrices `Uhat` is at most `1 / m ^ 2`. Let `W` be the braid word on `2 * (2 * (q + 3))` strands
whose letters are those of the word `P⁻¹ L P` of the steps of the reduction, for a circuit `cδ`
on `q ≥ 1` qubits and an input `x` of length at most `q`, and let `o` be an orientation of the
plat closure of `W`. Then the post-processing of every string that writes a number at distance
less than `(1 / M) d ^ (n - 1)`, `n = 2 * (q + 3)`, from the Jones polynomial of the oriented
plat closure, evaluated with `e^{πi/k}` as the square root of the variable, is the bit `true` if
the circuit, run on `x` padded with zeros, gives `1` on the first qubit with probability at
least `2/3`, and the bit `false` if that probability is at most `1/3`. -/
theorem postProcess_of_window_exp {k : ℕ} (h5 : 5 ≤ k) {M : ℕ} (hM : 80 * k ≤ M)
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
    (hy : ‖dyadicOfBits y - eval₂ (Int.castRingHom ℂ)
          (Circle.toUnits (Circle.exp (Real.pi / k)))
          (jones (Braid.platClosure (2 * (q + 3)) W) o)‖ <
      1 / (M : ℝ) * (2 * Real.cos (Real.pi / k)) ^ (2 * (q + 3) - 1)) :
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
  -- the plat formula at the root of the statement
  obtain ⟨ω, hω1, hω, hV⟩ :=
    exists_eval₂_jones_platClosure_exp_eq k (2 * (q + 3)) (by omega) (by omega) W o
  rw [hV] at hy
  have hwin := norm_sub_le_of_norm_sub_lt_scaled_of_le (k := k) (by omega)
    (n := 2 * (q + 3)) hM (T := c.length) (m := m) (by rw [hmdef, reductionAccuracy])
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

end JonesApproximation
