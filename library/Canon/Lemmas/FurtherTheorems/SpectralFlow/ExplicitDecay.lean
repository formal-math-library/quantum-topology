/-
Decay functions with stretched exponential decay and a convolution constant.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange
import Canon.Lemmas.FurtherTheorems.SpectralFlow.DecayFunction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stretched exponential decay functions

Let `u r = r / log (e + r) ^ 2`.  On a metric space with polynomially growing balls the functions
`exp (-μ u (κ r)) / (1 + r) ^ p` for large `p` are decay functions.  They bound every
`exp (-ν u (κ r))` with `μ < ν`, and are below a multiple of the decay `F_Ψ` of the generator of the
spectral flow when `F` is at least a stretched exponential.

* `FurtherTheorems.SpectralFlow.exists_siteGeometry`: the geometry of the distances rounded up.
* `FurtherTheorems.SpectralFlow.exists_decayFunction`: the decay function.
-/

open Finset LatticeDynamics Real FurtherTheorems.AutomorphicEquivalence

namespace FurtherTheorems.SpectralFlow

/-- The distances of a metric space with polynomially growing balls, rounded up, form a geometry. -/
theorem exists_siteGeometry {V : Type*} [PseudoMetricSpace V] {κ ν : ℝ}
    (hball : ∀ (x : V) (r : ℝ) (S : Finset V), 1 ≤ r → (∀ y ∈ S, dist x y ≤ r) →
      (S.card : ℝ) ≤ κ * r ^ ν) :
    ∃ G : SiteGeometry V, ∀ x y, G.dist x y = ⌈dist x y⌉₊ := by
  have hcard : ∀ (x : V) (n : ℕ) (S : Finset V), (∀ y ∈ S, dist x y ≤ n) →
      (S.card : ℝ) ≤ max κ 0 * (1 + n : ℝ) ^ ⌈ν⌉₊ := fun x n S hS => by
    have h1 : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right n.cast_nonneg
    refine (hball x (1 + n) S h1 fun y hy => (hS y hy).trans
      (le_add_of_nonneg_left zero_le_one)).trans ?_
    rw [← rpow_natCast]
    exact mul_le_mul (le_max_left _ _) (rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil ν))
      (by positivity) (le_max_right _ _)
  have hfin : ∀ (x : V) (n : ℕ), {y | dist x y ≤ n}.Finite := fun x n => by
    by_contra h
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq h
      (⌊max κ 0 * (1 + n : ℝ) ^ ⌈ν⌉₊⌋₊ + 1)
    have := hcard x n S hS
    rw [hc] at this
    push_cast at this
    exact absurd this (Nat.lt_floor_add_one _).not_ge
  exact ⟨{
    dist := fun x y => ⌈dist x y⌉₊
    ball := fun x n => (hfin x n).toFinset
    growth := max κ 0
    dim := ⌈ν⌉₊
    dist_self := fun x => by simp
    dist_comm := fun x y => by rw [dist_comm]
    dist_triangle := fun x y z => (Nat.ceil_mono (dist_triangle x z y)).trans (Nat.ceil_add_le _ _)
    mem_ball := fun x n z => by simp [Nat.ceil_le]
    growth_nonneg := le_max_right _ _
    card_ball_le := fun x n => hcard x n _ fun y hy => (hfin x n).mem_toFinset.1 hy },
    fun _ _ => rfl⟩

/-- The exponents with `log r` and with `log (e + r)` differ by at most one for `e ^ 2 ≤ r`. -/
theorem div_log_sq_le {r : ℝ} (hr : exp 2 ≤ r) : r / log r ^ 2 ≤ logDampedExponent r + 1 := by
  have hr0 : 0 < r := (exp_pos 2).trans_le hr
  have hl : 2 ≤ log r := (le_log_iff_exp_le hr0).2 hr
  have he : exp 1 * exp 1 ≤ r := by rwa [← exp_add, one_add_one_eq_two]
  have hle : log r ≤ log (exp 1 + r) := log_le_log hr0 (by linarith [exp_pos (1 : ℝ)])
  have hL : 0 < log (exp 1 + r) := by linarith
  have hlog : log (exp 1 + r) ≤ log r + exp 1 / r := by
    have h := log_le_sub_one_of_pos (show 0 < (exp 1 + r) / r by positivity)
    rw [log_div (by positivity) hr0.ne', add_div, div_self hr0.ne'] at h
    linarith
  have h1 : r * log (exp 1 + r) ^ 2 ≤ r * log r ^ 2 + 2 * exp 1 * log r + 1 := by
    calc r * log (exp 1 + r) ^ 2 ≤ r * (log r + exp 1 / r) ^ 2 := by gcongr
      _ = r * log r ^ 2 + 2 * exp 1 * log r + exp 1 * exp 1 / r := by field_simp; ring
      _ ≤ _ := by gcongr; rwa [div_le_one hr0]
  have h2 : log r ^ 2 * log r ^ 2 ≤ log r ^ 2 * log (exp 1 + r) ^ 2 := by gcongr
  have h3 : 4 * (2 * log r) ≤ log r ^ 2 * log r ^ 2 := by
    have h4 : 2 * log r ≤ log r ^ 2 := by nlinarith
    have h5 : 4 ≤ log r ^ 2 := by nlinarith
    gcongr
  rw [logDampedExponent, div_add_one (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [exp_one_lt_three]

section sums

variable {V : Type*} [PseudoMetricSpace V] (G : SiteGeometry V)
  (hG : ∀ x y, G.dist x y = ⌈dist x y⌉₊)
include hG

/-- Large negative powers are decay functions. -/
theorem exists_isDecayFunction_inv_pow {p : ℕ} (hp : G.dim + 2 ≤ p) :
    ∃ C, IsDecayFunction V (fun r => ((1 + r) ^ p)⁻¹) C := by
  obtain ⟨M, hM, h⟩ := exists_sum_inv_one_add_pow_le G.growth_nonneg G.card_le hp
  have hsum : ∀ (x : V) (S : Finset V), ∑ y ∈ S, ((1 + dist x y) ^ p)⁻¹ ≤ 2 ^ p * M := fun x S => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x S) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h1 := (Nat.ceil_lt_add_one (dist_nonneg (x := x) (y := y))).le
    rw [hG, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
      one_le_div (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [dist_nonneg (x := x) (y := y)]) p
  refine ⟨2 ^ p * (2 ^ p * M + 2 ^ p * M), fun r hr => by positivity, fun r (hr : 0 ≤ r) s _ hrs =>
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) p), ⟨_, hsum⟩,
    by positivity, fun x y S => ?_⟩
  set D := dist x y
  calc _ ≤ ∑ z ∈ S, 2 ^ p * ((1 + D) ^ p)⁻¹ *
          (((1 + dist x z) ^ p)⁻¹ + ((1 + dist y z) ^ p)⁻¹) := by
        refine sum_le_sum fun z _ => ?_
        have hxz : 0 ≤ dist x z := dist_nonneg
        have hyz : 0 ≤ dist y z := dist_nonneg
        have hD : 0 ≤ D := dist_nonneg
        have key : (1 + D) ^ p ≤ 2 ^ p * ((1 + dist x z) ^ p + (1 + dist y z) ^ p) := by
          refine (pow_le_pow_left₀ (by positivity) (show 1 + D ≤ (1 + dist x z) + (1 + dist y z) by
            linarith [dist_triangle_right x y z]) p).trans ((add_pow_le (by positivity)
              (by positivity) p).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ one_le_two p.pred_le) (by positivity)))
        rw [dist_comm z y, ← mul_inv, inv_add_inv (by positivity) (by positivity), ← div_eq_mul_inv,
          div_mul_div_comm, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul]
        exact mul_le_mul_of_nonneg_right key (by positivity)
    _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, mul_right_comm]
        gcongr
        exacts [hsum x S, hsum y S]

/-- **The decay function of the generating interaction**: it bounds the stretched exponential
`exp (-ν u (κ r))` and is at most `F_Ψ` at the rate `μ` and the scale `κ`. -/
theorem exists_decayFunction {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ r → 0 < F r)
    (hF' : AntitoneOn F (Set.Ici 0)) {δ : ℝ}
    (hFgrowth : ∃ C : ℝ, ∀ r, 1 < r → exp (-δ * r / log r ^ 2) ≤ C * F r) {μ ν κ : ℝ}
    (hκ : 0 < κ) (hν : 0 < ν) (hμ : μ + δ < ν) :
    ∃ (g : ℝ → ℝ) (C : ℝ), IsDecayFunction V g C ∧ (∀ r, 0 ≤ r → g r ≤ flowDecay F μ κ r) ∧
      ∃ K, 0 ≤ K ∧ ∀ r, 0 ≤ r → exp (-(ν * logDampedExponent (κ * r))) ≤ K * g r := by
  obtain ⟨B, hB⟩ := hFgrowth
  have hB0 : 0 < B := pos_of_mul_pos_left ((exp_pos _).trans_le (hB 2 one_lt_two))
    (hF 2 zero_le_two).le
  set μ₁ := max (μ + δ) 0
  have hμ₁ : 0 ≤ μ₁ := le_max_right _ _
  have hμν : μ₁ < ν := max_lt hμ hν
  obtain ⟨C, hC⟩ := exists_isDecayFunction_inv_pow G hG le_rfl
  obtain ⟨D, hD, hpow⟩ := exists_one_add_pow_mul_exp_neg_le (G.dim + 2)
    (show 0 < (ν - μ₁) * min 1 κ from mul_pos (sub_pos.2 hμν) (lt_min one_pos hκ))
  have hF2 := hF (exp 2) (exp_pos _).le
  set ε := min 1 (min (exp (-μ * exp 2 / 2 ^ 2) * F (exp 2)) (B⁻¹ * exp (-μ₁)))
  have hε : 0 < ε := by positivity
  refine ⟨fun r => ε * exp (-(μ₁ * logDampedExponent (κ * r))) * ((1 + r) ^ (G.dim + 2))⁻¹, C,
    isDecayFunction_mul hC (fun r _ => by positivity) (fun r (hr : 0 ≤ r) s _ hrs => ?_)
      fun r s hr hs => ?_, fun r hr => ?_, D / ε, by positivity, fun r hr => ?_⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (logDampedExponent_le_logDampedExponent (by positivity) (by gcongr)) hμ₁))) hε.le
  · have h1 := mul_le_mul_of_nonneg_left (logDampedExponent_add_le
      (show 0 ≤ κ * r by positivity) (show 0 ≤ κ * s by positivity)) hμ₁
    rw [mul_mul_mul_comm, ← exp_add, mul_add κ]
    refine mul_le_mul (mul_le_of_le_one_left hε.le (min_le_left _ _)) (exp_le_exp.2 ?_)
      (exp_pos _).le hε.le
    linarith
  · have h1 : ε * exp (-(μ₁ * logDampedExponent (κ * r))) * ((1 + r) ^ (G.dim + 2))⁻¹ ≤
        ε * exp (-(μ₁ * logDampedExponent (κ * r))) :=
      mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    refine h1.trans ?_
    unfold flowDecay
    rcases le_or_gt (κ * r) (exp 2) with h | h
    · rw [max_eq_right h, log_exp]
      refine (mul_le_of_le_one_right hε.le (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ₁
        (logDampedExponent_nonneg (by positivity)))))).trans
          (((min_le_right _ _).trans (min_le_left _ _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (hF' (Set.mem_Ici.2 (by positivity))
        (Set.mem_Ici.2 (exp_pos _).le) h) (exp_pos _).le
    · rw [max_eq_left h.le]
      set m := κ * r
      have hm : 0 ≤ m / log m ^ 2 := by positivity
      calc ε * exp (-(μ₁ * logDampedExponent m))
          ≤ B⁻¹ * exp (-μ₁) * exp (-(μ₁ * logDampedExponent m)) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ B⁻¹ * (exp (-μ * m / log m ^ 2) * exp (-δ * m / log m ^ 2)) := by
            rw [mul_assoc, ← exp_add, ← exp_add]
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left (div_log_sq_le h.le) hμ₁
            have h3 := mul_le_mul_of_nonneg_right (le_max_left (μ + δ) 0) hm
            have h4 : ∀ c : ℝ, -c * m / log m ^ 2 = -(c * (m / log m ^ 2)) := fun c => by ring
            rw [h4, h4]
            linarith
        _ ≤ B⁻¹ * (exp (-μ * m / log m ^ 2) * (B * F m)) := by
            gcongr
            exact hB m ((one_lt_exp_iff.2 two_pos).trans h)
        _ = _ := by field_simp
  · have h1 := hpow r hr
    have h2 : exp (-(ν * logDampedExponent (κ * r))) ≤ exp (-(μ₁ * logDampedExponent (κ * r))) *
        exp (-((ν - μ₁) * min 1 κ * logDampedExponent r)) := by
      rw [← exp_add, exp_le_exp, mul_assoc (ν - μ₁)]
      linarith [mul_le_mul_of_nonneg_left (logDampedExponent_mul_ge hκ.le hr) (sub_pos.2 hμν).le]
    rw [mul_comm, ← le_div_iff₀ (by positivity)] at h1
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq ?_)
    field_simp

end sums

end FurtherTheorems.SpectralFlow
