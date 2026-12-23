import Canon.Lemmas.GaussSum.PartsBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The limit of the boundary sum

The boundary sum `V(m, M, N) = ∑_{u < m N} (m N - u) (-1)^u exp (-π i u² / (M N)) - m N / 2` is
an oscillating sum of `m N` terms of size up to `m N`.  For `2m < M` it nevertheless stays
bounded, and this file finds its behaviour for large `N`.

The alternating Gaussian phase `z(u) = (-1)^u exp (-π i u² / L)` satisfies
`z(u + 1) = -w(u) z(u)` with `w(u) = exp (-π i (2u + 1) / L)`, and `1 + w(u)` stays away from `0`
for `u ≤ m N`, because `2m < M`.  So a sum `∑ h(u) z(u)` may be summed by parts, which replaces
the weight `h` by `-T h`, a weight smaller by a factor of order `1 / N`, at the cost of two
boundary terms.  Three summations by parts leave a remainder that tends to `0`, and the boundary
terms have explicit limits.

## Main results

* `GaussSum.tendsto_boundarySum`: for `1 ≤ m` and `2m < M`,
  `V(m, M, N) - 1/4 + (-1)^{m N} exp (-π i m² N / M) / (4 cos² (π m / M)) → 0` as `N → ∞`.
-/

open Finset Complex Filter Topology

noncomputable section

namespace GaussSum

/-! ### Summation by parts against the alternating Gaussian phase -/

/-- The alternating Gaussian phase `z(u) = (-1)^u g_L(u)` satisfies `z(u+1) = -w(u) z(u)`. -/
private theorem altChirp_succ (L u : ℕ) :
    (-1 : ℂ) ^ (u + 1) * chirp L ((u + 1 : ℕ) : ℤ) =
      -(stepPhase L u * ((-1) ^ u * chirp L (u : ℤ))) := by
  have h : chirp L ((u + 1 : ℕ) : ℤ) = stepPhase L u * chirp L (u : ℤ) := by
    rw [chirp, chirp, stepPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, pow_succ]
  ring

/-- The phase `1 + w(u)` does not vanish while `2u + 1 < L`. -/
private theorem one_add_stepPhase_ne_zero {L u : ℕ} (h : 2 * u + 1 < L) :
    1 + stepPhase L u ≠ 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set x : ℝ := Real.pi * (2 * u + 1) / L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxpi : x < Real.pi := by
    rw [hx, div_lt_iff₀ hL]
    have h' : ((2 * u + 1 : ℕ) : ℝ) < L := by exact_mod_cast h
    push_cast at h'
    exact mul_lt_mul_of_pos_left h' Real.pi_pos
  have hcos : -1 < Real.cos x := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hx0 le_rfl hxpi
    rwa [Real.cos_pi] at this
  have hre : (1 + stepPhase L u).re = 1 + Real.cos x := by
    have h1 : stepPhase L u = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
      rw [stepPhase, hx]
      congr 1
      push_cast
      ring
    rw [Complex.add_re, h1, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.one_re]
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

/-- `a(u) (1 + w(u)) = 1` while `2u + 1 < L`. -/
private theorem stepInv_mul {L u : ℕ} (h : 2 * u + 1 < L) :
    stepInv L u * (1 + stepPhase L u) = 1 :=
  inv_mul_cancel₀ (one_add_stepPhase_ne_zero h)

/-- One summation by parts: `∑_{u<K} h(u) z(u) = a(0) h(0) - a(K) h(K) z(K) - ∑_{u<K} (T h)(u) z(u)`
for the alternating Gaussian phase `z(u) = (-1)^u g_L(u)`. -/
private theorem sum_mul_altChirp {L K : ℕ} (hK : 2 * K < L) (h : ℕ → ℂ) :
    ∑ u ∈ range K, h u * ((-1) ^ u * chirp L u) =
      stepInv L 0 * h 0 - (-1) ^ K * chirp L K * (stepInv L K * h K) -
        ∑ u ∈ range K, partsOp L h u * ((-1) ^ u * chirp L u) := by
  have hsum := Finset.sum_range_sub'
    (fun u : ℕ => stepInv L u * h u * ((-1) ^ u * chirp L u)) K
  simp only [pow_zero, Nat.cast_zero, chirp_zero, mul_one] at hsum
  have hrhs : stepInv L 0 * h 0 - (-1) ^ K * chirp L K * (stepInv L K * h K) =
      stepInv L 0 * h 0 - stepInv L K * h K * ((-1) ^ K * chirp L K) := by ring
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, hrhs, ← hsum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : 2 * u + 1 < L := by
    have := Finset.mem_range.1 hu
    omega
  rw [altChirp_succ, partsOp]
  linear_combination (-(h u * ((-1) ^ u * chirp L u))) * stepInv_mul hu'

/-! ### The three-fold summation by parts of the boundary sum -/

/-- The weight `h₁ = -T h₀` produced by one summation by parts from `h₀(u) = K - u`. -/
private def weightOne (L K : ℕ) : ℕ → ℂ := fun v => -partsOp L (fun x => (K : ℂ) - x) v

/-- The weight `h₂ = -T h₁` produced by two summations by parts from `h₀(u) = K - u`. -/
private def weightTwo (L K : ℕ) : ℕ → ℂ := fun w => -partsOp L (weightOne L K) w

/-- The phase `w(1)` is the cube of `w(0)`. -/
private theorem stepPhase_one (L : ℕ) : stepPhase L 1 = stepPhase L 0 ^ 3 := by
  rw [stepPhase, stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Three summations by parts turn `∑_{u<K} (K - u) (-1)^u g_L(u) - K/2 - 1/4` into two boundary
contributions at `u = 0`, two at `u = K` and a remainder sum, each of which is small or explicit
for large `L`. -/
private theorem sum_weight_eq {L K : ℕ} (hK : 2 * K + 3 < L) :
    ∑ u ∈ range K, ((K : ℂ) - u) * (-1) ^ u * chirp L u - K / 2 - 1 / 4 =
      K * (1 - stepPhase L 0) * (stepInv L 0 * (1 / 2 - stepPhase L 0 ^ 2 * stepInv L 1)) +
        (stepInv L 0 * stepInv L 1 * stepPhase L 0 - 1 / 4) +
        stepInv L 0 * weightTwo L K 0 -
        (-1) ^ K * chirp L K * (stepInv L K * stepPhase L K * stepInv L (K + 1)) -
        (-1) ^ K * chirp L K * (stepInv L K * weightTwo L K K) -
        ∑ u ∈ range K, partsOp L (weightTwo L K) u * ((-1) ^ u * chirp L u) := by
  have e0 : ∑ u ∈ range K, ((K : ℂ) - u) * (-1) ^ u * chirp L u =
      ∑ u ∈ range K, (fun x : ℕ => (K : ℂ) - x) u * ((-1) ^ u * chirp L u) :=
    Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
  have e1 := sum_mul_altChirp (by omega : 2 * K < L) (fun x : ℕ => (K : ℂ) - x)
  have e2 := sum_mul_altChirp (by omega : 2 * K < L) (weightOne L K)
  have e3 := sum_mul_altChirp (by omega : 2 * K < L) (weightTwo L K)
  have n1 : ∑ u ∈ range K, partsOp L (fun x : ℕ => (K : ℂ) - x) u * ((-1) ^ u * chirp L u) =
      -∑ u ∈ range K, weightOne L K u * ((-1) ^ u * chirp L u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [weightOne]
  have n2 : ∑ u ∈ range K, partsOp L (weightOne L K) u * ((-1) ^ u * chirp L u) =
      -∑ u ∈ range K, weightTwo L K u * ((-1) ^ u * chirp L u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [weightTwo]
  have c0 : weightOne L K 0 =
      -(stepPhase L 0 * (stepInv L 1 * ((K : ℂ) - 1) - stepInv L 0 * K)) := by
    simp [weightOne, partsOp]
  have cK : weightOne L K K = stepPhase L K * stepInv L (K + 1) := by
    simp [weightOne, partsOp]
  have a0 := stepInv_mul (by omega : 2 * 0 + 1 < L)
  have a1 := stepInv_mul (by omega : 2 * 1 + 1 < L)
  rw [stepPhase_one] at a1
  rw [e0, e1, n1, e2, n2, e3, c0, cK]
  simp only [Nat.cast_zero, sub_zero, sub_self, mul_zero]
  linear_combination (K : ℂ) * ((1 / 2 + stepInv L 0 * stepPhase L 0 * stepInv L 1 *
    (1 - stepPhase L 0 + stepPhase L 0 ^ 2)) * a0 - stepInv L 0 ^ 2 * stepPhase L 0 * a1)

/-! ### Limits of the boundary contributions -/

/-- Along `L = M N` the phase `w(j N + c)` tends to `exp (-2π i j / M)`. -/
private theorem tendsto_stepPhase {M : ℕ} (hM : 0 < M) (j c : ℕ) :
    Tendsto (fun N : ℕ => stepPhase (M * N) (j * N + c)) atTop
      (𝓝 (Complex.exp (-(2 * Real.pi * Complex.I * j / M)))) := by
  have h1 : Tendsto (fun N : ℕ => -(2 * Real.pi * Complex.I * j / M) +
      -(Real.pi * Complex.I * (2 * c + 1) / M) * ((N : ℂ))⁻¹) atTop
      (𝓝 (-(2 * Real.pi * Complex.I * j / M) + -(Real.pi * Complex.I * (2 * c + 1) / M) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at h1
  refine h1.cexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [stepPhase]
  congr 1
  push_cast
  field_simp
  ring

/-- Along `L = M N` the reciprocal `a(j N + c)` tends to `1 / (1 + exp (-2π i j / M))`. -/
private theorem tendsto_stepInv {M : ℕ} (hM : 0 < M) (j c : ℕ)
    (h : 1 + Complex.exp (-(2 * Real.pi * Complex.I * j / M)) ≠ 0) :
    Tendsto (fun N : ℕ => stepInv (M * N) (j * N + c)) atTop
      (𝓝 (1 + Complex.exp (-(2 * Real.pi * Complex.I * j / M)))⁻¹) :=
  ((tendsto_stepPhase hM j c).const_add 1).inv₀ h

/-- For `2m < M` the number `e = exp (-2π i m / M)` satisfies `1 + e ≠ 0` and
`e / (1 + e)² = 1 / (4 cos² (π m / M))`. -/
private theorem exp_div_one_add_sq {m M : ℕ} (hmM : 2 * m < M) :
    1 + Complex.exp (-(2 * Real.pi * Complex.I * m / M)) ≠ 0 ∧
      (1 + Complex.exp (-(2 * Real.pi * Complex.I * m / M)))⁻¹ *
          Complex.exp (-(2 * Real.pi * Complex.I * m / M)) *
          (1 + Complex.exp (-(2 * Real.pi * Complex.I * m / M)))⁻¹ =
        1 / (4 * (Real.cos (Real.pi * m / M) : ℂ) ^ 2) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set x : ℝ := Real.pi * m / M with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x < Real.pi / 2 := by
    rw [hx, div_lt_div_iff₀ hM two_pos]
    have h' : ((2 * m : ℕ) : ℝ) < M := by exact_mod_cast hmM
    push_cast at h'
    nlinarith [Real.pi_pos]
  have hcos : (Real.cos x : ℂ) ≠ 0 := by
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    exact_mod_cast this.ne'
  set t : ℂ := Complex.exp (-((x : ℂ) * Complex.I)) with ht
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have he : Complex.exp (-(2 * Real.pi * Complex.I * m / M)) = t ^ 2 := by
    rw [ht, ← Complex.exp_nat_mul, hx]
    congr 1
    push_cast
    ring
  have hc : (Real.cos x : ℂ) = (t⁻¹ + t) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ht, ← Complex.exp_neg, neg_neg, neg_mul]
  have h1 : 1 + t ^ 2 ≠ 0 := by
    intro h0
    apply hcos
    rw [hc]
    field_simp
    linear_combination h0
  rw [he, hc]
  refine ⟨h1, ?_⟩
  have h2 : t⁻¹ + t ≠ 0 := by
    intro h0
    apply hcos
    rw [hc, h0, zero_div]
  field_simp
  norm_num

/-- A bounded sequence times a null sequence is a null sequence. -/
private theorem tendsto_bdd_mul {b X : ℕ → ℂ} (B : ℝ) (hb : ∀ N, ‖b N‖ ≤ B)
    (hX : Tendsto X atTop (𝓝 0)) : Tendsto (fun N => b N * X N) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N => B * ‖X N‖) (fun N => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb N) (norm_nonneg _)
  · simpa using (tendsto_const_nhds (x := B)).mul hX.norm

/-- The product `K (1 - w(0))` stays bounded along `K = m N`, `L = M N`. -/
private theorem norm_mul_one_sub_stepPhase_le {M : ℕ} (hM : 0 < M) (m N : ℕ) :
    ‖((m * N : ℕ) : ℂ) * (1 - stepPhase (M * N) 0)‖ ≤ Real.pi * m / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [mul_zero, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : stepPhase (M * N) 0 =
      Complex.exp (Complex.I * ((-(Real.pi / (M * N)) : ℝ) : ℂ)) := by
    rw [stepPhase]
    congr 1
    push_cast
    ring
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(Real.pi / (M * N)))
  rw [norm_neg, Real.norm_of_nonneg (by positivity)] at h2
  rw [norm_mul, norm_sub_rev, h1, Complex.norm_natCast]
  calc ((m * N : ℕ) : ℝ) * ‖Complex.exp (Complex.I * ((-(Real.pi / (M * N)) : ℝ) : ℂ)) - 1‖
      ≤ ((m * N : ℕ) : ℝ) * (Real.pi / (M * N)) := by gcongr
    _ = Real.pi * m / M := by
      push_cast
      field_simp

/-! ### The limit of the boundary sum -/

/-- **The boundary sum.**  For `1 ≤ m` and `2m < M`,
`V(m, M, N) - 1/4 + (-1)^{mN} exp (-π i m² N / M) / (4 cos² (π m / M)) → 0` as `N → ∞`. -/
theorem tendsto_boundarySum (m M : ℕ) (hm : 1 ≤ m) (hmM : 2 * m < M) :
    Filter.Tendsto
      (fun N : ℕ => boundarySum m M N - 1 / 4 +
        (-1) ^ (m * N) * Complex.exp (-(Real.pi * Complex.I * (m : ℂ) ^ 2 * N / M)) /
          (4 * (Real.cos (Real.pi * m / M) : ℂ) ^ 2))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, N₀, hC⟩ := exists_partsOp_bound m M hmM
  have hM : 0 < M := by omega
  obtain ⟨he0, he⟩ := exp_div_one_add_sq hmM
  -- the limits of the phases and reciprocals at both ends
  have hw0 : Tendsto (fun N : ℕ => stepPhase (M * N) 0) atTop (𝓝 1) := by
    simpa using tendsto_stepPhase hM 0 0
  have ha0 : Tendsto (fun N : ℕ => stepInv (M * N) 0) atTop (𝓝 (1 / 2)) := by
    have := tendsto_stepInv hM 0 0 (by norm_num)
    norm_num at this
    simpa using this
  have ha1 : Tendsto (fun N : ℕ => stepInv (M * N) 1) atTop (𝓝 (1 / 2)) := by
    have := tendsto_stepInv hM 0 1 (by norm_num)
    norm_num at this
    simpa using this
  have hwK := tendsto_stepPhase hM m 0
  have haK := tendsto_stepInv hM m 0 he0
  have haK1 := tendsto_stepInv hM m 1 he0
  simp only [add_zero] at hwK haK
  -- the twice summed weight is small at both ends
  have hh0 : Tendsto (fun N : ℕ => weightTwo (M * N) (m * N) 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h := (hC N hN).1 0 (Nat.zero_le _)
    change ‖-partsOp (M * N) (weightOne (M * N) (m * N)) 0‖ ≤ C / N
    rw [norm_neg]
    exact h
  have hhK : Tendsto (fun N : ℕ => weightTwo (M * N) (m * N) (m * N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h := (hC N hN).1 (m * N) le_rfl
    change ‖-partsOp (M * N) (weightOne (M * N) (m * N)) (m * N)‖ ≤ C / N
    rw [norm_neg]
    exact h
  -- the remainder sum is small
  have hR : Tendsto (fun N : ℕ => ∑ u ∈ range (m * N),
      partsOp (M * N) (weightTwo (M * N) (m * N)) u * ((-1) ^ u * chirp (M * N) u))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ((m : ℝ) * C))
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hN hN1
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
    have hterm : ∀ u ∈ range (m * N), ‖partsOp (M * N) (weightTwo (M * N) (m * N)) u *
        ((-1) ^ u * chirp (M * N) u)‖ ≤ C / N ^ 2 := by
      intro u hu
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_chirp, mul_one,
        mul_one]
      exact (hC N hN).2 u (Finset.mem_range.1 hu)
    refine (norm_sum_le_of_le _ hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  -- the two explicit boundary contributions
  have hT1 : Tendsto (fun N : ℕ => ((m * N : ℕ) : ℂ) * (1 - stepPhase (M * N) 0) *
      (stepInv (M * N) 0 * (1 / 2 - stepPhase (M * N) 0 ^ 2 * stepInv (M * N) 1)))
      atTop (𝓝 0) := by
    refine tendsto_bdd_mul _ (norm_mul_one_sub_stepPhase_le hM m) ?_
    have := ha0.mul (((hw0.pow 2).mul ha1).const_sub (1 / 2))
    norm_num at this
    simpa using this
  have hT2 : Tendsto (fun N : ℕ => stepInv (M * N) 0 * stepInv (M * N) 1 *
      stepPhase (M * N) 0 - 1 / 4) atTop (𝓝 0) := by
    have := ((ha0.mul ha1).mul hw0).sub_const (1 / 4)
    norm_num at this
    simpa using this
  have hT3 : Tendsto (fun N : ℕ => stepInv (M * N) (m * N) * stepPhase (M * N) (m * N) *
      stepInv (M * N) (m * N + 1) - 1 / (4 * (Real.cos (Real.pi * m / M) : ℂ) ^ 2))
      atTop (𝓝 0) := by
    have := ((haK.mul hwK).mul haK1).sub_const (1 / (4 * (Real.cos (Real.pi * m / M) : ℂ) ^ 2))
    rwa [he, sub_self] at this
  have hz : ∀ N : ℕ, ‖(-1 : ℂ) ^ (m * N) * chirp (M * N) ((m * N : ℕ) : ℤ)‖ ≤ 1 := by
    intro N
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_chirp, mul_one]
  have hTK := haK.mul hhK
  rw [mul_zero] at hTK
  have key := ((((hT1.add hT2).add (ha0.mul hh0)).sub (tendsto_bdd_mul 1 hz hT3)).sub
    (tendsto_bdd_mul 1 hz hTK)).sub hR
  simp only [add_zero, mul_zero, sub_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hK : 2 * (m * N) + 3 < M * N := by nlinarith
  have hchirp : chirp (M * N) ((m * N : ℕ) : ℤ) =
      Complex.exp (-(Real.pi * Complex.I * (m : ℂ) ^ 2 * N / M)) := by
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [chirp]
    congr 1
    push_cast
    field_simp
  have hid := sum_weight_eq hK
  rw [boundarySum, ← hchirp]
  linear_combination -hid

end GaussSum
