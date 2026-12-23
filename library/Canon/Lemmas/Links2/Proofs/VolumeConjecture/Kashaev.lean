/-
The expansion of Kashaev's invariant of the proofs, and the official one.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.KnotResurgence.Asymptotics
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly

/-!
# The asymptotic expansion of Kashaev's invariant

`VolumeConjecture.Expansion.HasKashaevExpansion K oU` says that the values of the coloured Jones
polynomials of the knot `K` at `exp (-2π i / N)` have an expansion to all orders whose rate is the
complex volume of the oriented complement. The official `Kashaev.HasAsymptoticSeries K V f` says
that Kashaev's invariant of `K`, which is the value at `exp (2π i / N)`, has the asymptotic series
`f` with the exponent `V`. So the first says that the second holds for the exponent `i (Vol - i c)`,
with a Chern–Simons invariant `c` of the complement, and some series.

## Main statements

* `Published2.Links.VolumeConjecture.kashaevValue_eq_conj`: the values are conjugate.
* `Published2.Links.VolumeConjecture.hasKashaevExpansion_iff_hasAsymptoticSeries`: the expansions
  agree.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Filter Asymptotics VolumeConjecture.Expansion

namespace Published2.Links.VolumeConjecture

/-- The values in the proofs are the conjugates of the official invariant. -/
theorem kashaevValue_eq_conj
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {N : ℕ} (hN : N ≠ 0) :
    kashaevValue K N = conj (Kashaev.ofLink K N) := by
  rw [kashaevValue, ← map_conj_variable, ColoredJones.eval₂_conj,
    ← Kashaev.ofLink_eq_eval₂_ofLink K hN]

/-- The leading factor of the official expansion is the conjugate of that of the proofs. -/
theorem exp_mul_eq_conj {ς V : ℂ} (h : V = 2 * π * Complex.I * conj ς) (N : ℕ) :
    (N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N * V / (2 * π * Complex.I)) =
      conj (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ)) := by
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
    Complex.ofReal_cpow (Nat.cast_nonneg N), mul_comm, h]
  congr 2
  · field_simp
  · push_cast
    ring

/-- An expansion in powers of `2 π i / N` with leading factor `w` is an expansion of the conjugates
in powers of `1 / N`, with the coefficients `f k = conj (w * κ k * (2 π i) ^ k)`. -/
theorem isBigO_div_sub_iff {x : ℕ → ℂ} {w : ℂ} {κ f : ℕ → ℂ} (hw : w ≠ 0) (h0 : f 0 = conj w)
    (hf : ∀ k, 1 ≤ k → f k = conj (w * κ k * (2 * π * Complex.I) ^ k)) (d : ℕ) :
    ((fun N : ℕ => x N / w - (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) ↔
      (fun N : ℕ => conj (x N) - ∑ k ∈ Finset.range (d + 1), f k * ((N : ℂ)⁻¹) ^ k)
        =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ (d + 1) := by
  have key : ∀ N : ℕ, conj (x N) - ∑ k ∈ Finset.range (d + 1), f k * ((N : ℂ)⁻¹) ^ k =
      conj (w * (x N / w - (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))) := by
    intro N
    rw [mul_sub, mul_div_cancel₀ _ hw, map_sub, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d), h0, mul_add, map_add, mul_one, pow_zero,
      mul_one, Finset.mul_sum, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hf k (by simp at hk; omega)]
    simp only [map_mul, map_pow, map_div₀, Complex.conj_natCast, div_pow]
    simp only [inv_pow]
    ring
  rw [funext key, ← isBigO_norm_left (f' := fun N : ℕ => conj _)]
  simp only [RCLike.norm_conj, norm_mul, inv_pow]
  rw [isBigO_const_mul_left_iff (norm_ne_zero_iff.2 hw), isBigO_norm_left]

/-- An expansion in powers of `1 / N` holds up to every lower order. -/
theorem isBigO_sub_sum_of_le {x f : ℕ → ℂ} {m n : ℕ} (hmn : m ≤ n)
    (h : (fun N : ℕ => x N - ∑ k ∈ Finset.range n, f k * ((N : ℂ)⁻¹) ^ k)
      =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ n) :
    (fun N : ℕ => x N - ∑ k ∈ Finset.range m, f k * ((N : ℂ)⁻¹) ^ k)
      =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ m := by
  have hpow : ∀ {i j : ℕ}, i ≤ j →
      (fun N : ℕ => ((N : ℝ)⁻¹) ^ j) =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ i := fun {i j} hij => by
    refine IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_of_le_one (norm_nonneg _) ?_ hij
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hsum : (fun N : ℕ => ∑ k ∈ Finset.Ico m n, f k * ((N : ℂ)⁻¹) ^ k)
      =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ m := by
    refine IsBigO.fun_sum fun k hk => ?_
    refine (IsBigO.const_mul_left ?_ (f k)).trans (hpow (Finset.mem_Ico.1 hk).1)
    exact IsBigO.of_bound 1 (Eventually.of_forall fun N => by simp)
  refine ((h.trans (hpow hmn)).add hsum).congr_left fun N => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hmn]
  ring

/-- **The expansions agree.** The values of a knot have the expansion of the proofs exactly if the
official Kashaev invariant has an asymptotic series with the exponent `i Vol + c`, for the volume
`Vol` and a Chern–Simons invariant `c` of the oriented complement. -/
theorem hasKashaevExpansion_iff_hasAsymptoticSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement) :
    HasKashaevExpansion K oU ↔ ∃ (c : ℝ) (f : PowerSeries ℂ),
      Hyperbolic.IsChernSimonsInvariant oU c ∧
        Kashaev.HasAsymptoticSeries K
          (Complex.I * (Hyperbolic.volume ↥K.complement).toReal + c) f := by
  set v := (Hyperbolic.volume ↥K.complement).toReal
  have hI := Complex.I_ne_zero
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  -- the quotients of the two expansions are conjugate
  have key : ∀ {ς : ℂ} {c : ℝ}, 2 * π * ς = v + Complex.I * c → ∀ {w : ℂ} {κ f : ℕ → ℂ}, w ≠ 0 →
      f 0 = conj w → (∀ k, 1 ≤ k → f k = conj (w * κ k * (2 * π * Complex.I) ^ k)) → ∀ d : ℕ,
      ((fun N : ℕ =>
          kashaevValue K N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
            (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) ↔
      (fun N : ℕ => Kashaev.ofLink K N / ((N : ℂ) ^ (3 / 2 : ℂ) *
          Complex.exp (N * (Complex.I * v + c) / (2 * π * Complex.I))) -
            ∑ k ∈ Finset.range (d + 1), f k * ((N : ℂ)⁻¹) ^ k)
        =O[atTop] fun N : ℕ => ((N : ℝ)⁻¹) ^ (d + 1) := by
    intro ς c hς w κ f hw h0 hf d
    have hV : Complex.I * v + c = 2 * π * Complex.I * conj ς := by
      have := congrArg conj hς
      simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at this
      linear_combination -Complex.I * this + c * Complex.I_mul_I
    refine Iff.trans ?_ ((isBigO_div_sub_iff (x := fun N => kashaevValue K N /
      (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) hw h0 hf d).trans ?_)
    · simp only [div_div]
    · refine isBigO_congr ?_ EventuallyEq.rfl
      filter_upwards [eventually_ne_atTop 0] with N hN
      rw [exp_mul_eq_conj hV, map_div₀, kashaevValue_eq_conj K hN, Complex.conj_conj]
  constructor
  · rintro ⟨ς, c, w, κ, hw, hc, hς, h⟩
    refine ⟨c, PowerSeries.mk fun k =>
      if k = 0 then conj w else conj (w * κ k * (2 * π * Complex.I) ^ k), hc, ?_, fun M => ?_⟩
    · simpa using hw
    · have hf : ∀ k, 1 ≤ k → PowerSeries.coeff k (PowerSeries.mk fun k => 
        if k = 0 then conj w else conj (w * κ k * (2 * π * Complex.I) ^ k)) =
          conj (w * κ k * (2 * π * Complex.I) ^ k) := fun k hk => by
        rw [PowerSeries.coeff_mk, if_neg (by omega)]
      exact isBigO_sub_sum_of_le (by omega : M ≤ M + 1 + 1)
        ((key hς hw (by simp) hf (M + 1)).1 (h (M + 1) (by omega)))
  · rintro ⟨c, f, hc, h0, h⟩
    have hς : 2 * π * ((v + Complex.I * c) / (2 * π)) = v + Complex.I * c :=
      mul_div_cancel₀ _ (left_ne_zero_of_mul hpi)
    have hw : conj (PowerSeries.coeff 0 f) ≠ 0 := (map_ne_zero _).2 h0
    refine ⟨_, c, _, fun k => conj (PowerSeries.coeff k f) /
      (conj (PowerSeries.coeff 0 f) * (2 * π * Complex.I) ^ k), hw, hc, hς, fun d _ =>
        (key hς hw (f := fun k => PowerSeries.coeff k f) (Complex.conj_conj _).symm
          (fun k _ => ?_) d).2 (h (d + 1))⟩
    rw [mul_right_comm, mul_div_cancel₀ _ (mul_ne_zero hw (pow_ne_zero k hpi)), Complex.conj_conj]

end Published2.Links.VolumeConjecture
