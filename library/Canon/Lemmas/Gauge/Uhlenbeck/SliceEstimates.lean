/-
The estimates on the coefficients which the local slice needs: a form with small fourth powers
makes the linearised operator small, and smooth forms have bounded norms in the Wiener algebra.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.CubeIntegral
import Canon.Lemmas.Gauge.Uhlenbeck.Linearised
import Canon.Lemmas.Gauge.Uhlenbeck.TorusEnergy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Estimates for the local slice

The bracket with a form whose fourth powers are small maps `L²₁` to `L²` with a small norm, by
Hölder's inequality and the embedding of `L²₁` in `L⁴`.  As `Δ⁻¹ d⋆` gains one derivative, the
linearised operator then halves the norm `L²₁`.

## Main results

* `Gauge.Uhlenbeck.exists_four_mul_sqMass_linearPart_le`: the linearised operator is small.
* `Gauge.Uhlenbeck.exists_sq_mass_fcoeff_le`: the mass of weight one is controlled by `L²₄`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Real Topology

noncomputable section

namespace Gauge.Uhlenbeck

open Wiener
open FloerAnalysis.Beltrami (norm_phase)

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- A sum of squares in the extended nonnegative numbers is the real one. -/
theorem sqMass_eq_ofReal (k : ℕ) {c : (Fin 4 → ℤ) → 𝔹}
    (h : Summable fun n => ((1 + ‖n‖) ^ k * ‖c n‖) ^ 2) :
    sqMass k c = ENNReal.ofReal (∑' n, ((1 + ‖n‖) ^ k * ‖c n‖) ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h, sqMass]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
  simp [wt]

/-- The coefficients of weight one are square summable with that weight. -/
theorem summable_sq_wt_mul_coef (ξ : Wiener 𝔹 1) :
    Summable fun n => ((1 + ‖n‖) ^ 1 * ‖coef ξ n‖) ^ 2 := by
  have h : sqMass 1 (coef ξ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top (by exact_mod_cast mass_coef_ne_top ξ))
      (sqMass_le_sq_mass 1 _)
  refine (ENNReal.summable_toReal h).congr fun n => ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm]
  simp [wt]

variable [FiniteDimensional ℂ 𝔹]

variable (𝔹) in
/-- The fourth powers of a function with coefficients of weight one are controlled by the sum of
their squares with that weight. -/
theorem exists_quartic_eval_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Wiener 𝔹 1, quartic (fun x => Wiener.eval x ξ) ≤
      C * (∑' n, ((1 + ‖n‖) ^ 1 * ‖coef ξ n‖) ^ 2) ^ 2 := by
  have := FiniteDimensional.complete ℂ 𝔹
  obtain ⟨Cq, hCq, hgns⟩ := exists_quartic_le 𝔹
  obtain ⟨P, hP, hpar⟩ := exists_parseval 𝔹
  refine ⟨Cq * (P * (1 + 4 * (2 * π) ^ 2)) ^ 2, by positivity, fun ξ => ?_⟩
  set c := coef ξ with hc
  set M : ℝ := ∑' n, ((1 + ‖n‖) ^ 1 * ‖c n‖) ^ 2
  have hsum : Summable fun n => ‖c n‖ := summable_norm_coef ξ
  let d : Finset (Fin 4 → ℤ) → (Fin 4 → ℤ) → 𝔹 := fun t n => if n ∈ t then c n else 0
  have hd0 : ∀ t, ∀ n ∉ t, d t n = 0 := fun t n hn => if_neg hn
  have hle : ∀ t, quartic (series (d t)) ≤ Cq * (P * (1 + 4 * (2 * π) ^ 2) * M) ^ 2 := by
    intro t
    have hmass : ∀ s : ℕ, mass s (d t) ≠ ⊤ := fun s => by
      rw [mass, tsum_eq_sum (s := t) fun n hn => by simp [hd0 t n hn]]
      exact ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top
    have hv := smoothPeriodic_series hmass
    have hcoef : fcoeff (series (d t)) = d t :=
      funext (fcoeff_series (summable_norm_of_mass_ne_top (z := ((0 : ℕ) : ℤ)) le_rfl (hmass 0)))
    have hsplit : ∀ (g : (Fin 4 → ℝ) → 𝔹) (w : (Fin 4 → ℤ) → ℝ), Continuous g → Periodic g →
        (∀ n, ‖fcoeff g n‖ ^ 2 = w n * ‖d t n‖ ^ 2) → (∀ n, w n ≤ (2 * π) ^ 2 * (1 + ‖n‖) ^ 2) →
        energy g ≤ P * ((2 * π) ^ 2 * M) := by
      intro g w hg hgp hw hwle
      refine (hpar g hg hgp).2.1.trans (mul_le_mul_of_nonneg_left ?_ hP.le)
      rw [tsum_congr hw, tsum_eq_sum (s := t) fun n hn => by simp [hd0 t n hn]]
      calc ∑ n ∈ t, w n * ‖d t n‖ ^ 2
          ≤ ∑ n ∈ t, (2 * π) ^ 2 * ((1 + ‖n‖) ^ 1 * ‖c n‖) ^ 2 := Finset.sum_le_sum fun n hn => by
            rw [show d t n = c n from if_pos hn, pow_one, mul_pow (1 + ‖n‖), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hwle n) (sq_nonneg _)
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((summable_sq_wt_mul_coef ξ).sum_le_tsum t fun n _ => sq_nonneg _) (sq_nonneg _)
    have hM0 : 0 ≤ M := tsum_nonneg fun n => sq_nonneg _
    have he : energy (series (d t)) ≤ P * M := by
      refine (hpar _ hv.continuous hv.2).2.1.trans (mul_le_mul_of_nonneg_left ?_ hP.le)
      rw [hcoef, tsum_eq_sum (s := t) fun n hn => by simp [hd0 t n hn]]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_)
        ((summable_sq_wt_mul_coef ξ).sum_le_tsum t fun n _ => sq_nonneg _)
      rw [show d t n = c n from if_pos hn, pow_one]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg n))) 2
    have hj : ∀ j, energy (pd j (series (d t))) ≤ P * ((2 * π) ^ 2 * M) := fun j =>
      hsplit _ (fun n => (2 * π) ^ 2 * (n j : ℝ) ^ 2) (hv.pd j).continuous (hv.pd j).2
        (fun n => by rw [sq_norm_fcoeff_pd hv, hcoef, mul_assoc]) fun n => by
          rw [← sq_abs (n j : ℝ)]
          gcongr
          have := norm_le_pi_norm n j
          rw [Int.norm_eq_abs] at this
          linarith
    refine (hgns _ hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sobolev_nonneg _ _) ?_ 2) hCq.le)
    rw [sobolev_one]
    calc energy (series (d t)) + ∑ j, energy (pd j (series (d t)))
        ≤ P * M + ∑ _j : Fin 4, P * ((2 * π) ^ 2 * M) :=
          add_le_add he (Finset.sum_le_sum fun j _ => hj j)
      _ = _ := by simp; ring
  have hlim : Tendsto (fun t => quartic (series (d t))) atTop
      (𝓝 (quartic fun x => Wiener.eval x ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (∑' n, ‖c n‖) ^ 4) (Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ae_of_all _ fun x => ?_)
      (integrableOn_cube continuous_const) (ae_of_all _ fun x => ?_)
    · exact ((continuous_series (c := d t) (summable_of_ne_finset_zero (s := t) fun n hn => by
        simp [hd0 t n hn])).norm.pow 4).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
      rw [series, tsum_eq_sum (s := t) fun n hn => by simp [hd0 t n hn]]
      refine (norm_sum_le _ _).trans ((le_of_eq (Finset.sum_congr rfl fun n hn => ?_)).trans
        (hsum.sum_le_tsum t fun n _ => norm_nonneg _))
      simp [d, hn, norm_smul, norm_phase]
    · refine ((?_ : Tendsto (fun t => series (d t) x) atTop _).norm).pow 4
      show Tendsto _ _ (𝓝 (Wiener.eval x ξ))
      rw [eval_apply]
      refine ((summable_norm_smul_phase hsum x).of_norm.hasSum).congr fun t => ?_
      rw [series, tsum_eq_sum (s := t) fun n hn => by simp [hd0 t n hn]]
      exact Finset.sum_congr rfl fun n hn => by simp [d, hn]
  refine (le_of_tendsto hlim (Eventually.of_forall hle)).trans (le_of_eq ?_)
  ring

omit [FiniteDimensional ℂ 𝔹] in
/-- The energy of a bracket is bounded by Hölder's inequality. -/
theorem energy_bracket_le {f v : (Fin 4 → ℝ) → 𝔹} (hf : Continuous f) (hv : Continuous v)
    {s : ℝ} (hs : 0 < s) :
    energy (fun x => f x * v x - v x * f x) ≤ 2 * (s⁻¹ * quartic f + s * quartic v) := by
  rw [energy, quartic, quartic, ← integral_const_mul s⁻¹, ← integral_const_mul s,
    ← integral_add (integrableOn_cube ((hf.norm.fun_pow 4).const_mul _))
      (integrableOn_cube ((hv.norm.fun_pow 4).const_mul _)), ← integral_const_mul]
  refine setIntegral_mono (integrableOn_cube (((hf.mul hv).sub (hv.mul hf)).norm.pow 2))
    (integrableOn_cube (((hf.norm.fun_pow 4).const_mul _).fun_add
      ((hv.norm.fun_pow 4).const_mul _) |>.const_mul _)) fun x => ?_
  have h1 : ‖f x * v x - v x * f x‖ ≤ 2 * (‖f x‖ * ‖v x‖) := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_mul_le (f x) (v x), norm_mul_le (v x) (f x), mul_comm ‖f x‖ ‖v x‖]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 2 * (‖f x‖ ^ 2 * ‖v x‖ ^ 2) ≤ s⁻¹ * ‖f x‖ ^ 4 + s * ‖v x‖ ^ 4 := by
    rw [← sub_nonneg]
    have h : 0 ≤ (‖f x‖ ^ 2 - s * ‖v x‖ ^ 2) ^ 2 / s := by positivity
    refine h.trans_eq ?_
    field_simp
    ring
  nlinarith

variable (𝔹) in
/-- **The linearised operator at a form with small fourth powers halves the norm `L²₁`.** -/
theorem exists_four_mul_sqMass_linearPart_le :
    ∃ η : ℝ, 0 < η ∧ ∀ f : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (f i)) →
      ∀ a : Fin 4 → Wiener 𝔹 1, (∀ i, coef (a i) = fcoeff (f i)) → ∑ i, quartic (f i) ≤ η →
      ∀ ξ : Wiener 𝔹 1, 4 * sqMass 1 (coef (linearPart a ξ)) ≤ sqMass 1 (coef ξ) := by
  have := FiniteDimensional.complete ℂ 𝔹
  obtain ⟨K, hK, hquartic⟩ := exists_quartic_eval_le 𝔹
  obtain ⟨P, hP, hpar⟩ := exists_parseval 𝔹
  set r : ℝ := (256 * P * (1 + K))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r ^ 2, by positivity, fun f hf a ha hη ξ => ?_⟩
  set M : ℝ := ∑' n, ((1 + ‖n‖) ^ 1 * ‖coef ξ n‖) ^ 2 with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n => sq_nonneg _
  set v : (Fin 4 → ℝ) → 𝔹 := fun x => Wiener.eval x ξ with hv
  have hvc : Continuous v := continuous_series (summable_norm_coef ξ)
  set c : Fin 4 → (Fin 4 → ℤ) → 𝔹 := fun i => coef (a i * ξ - ξ * a i) with hc
  -- the coefficients of the brackets
  have hbr : ∀ i, sqMass 0 (c i) ≤
      ENNReal.ofReal (P * energy (fun x => f i x * v x - v x * f i x)) := by
    intro i
    have hval : series (c i) = fun x => f i x * v x - v x * f i x := funext fun x => by
      show Wiener.eval x (a i * ξ - ξ * a i) = _
      rw [map_sub, eval_mul, eval_mul, show Wiener.eval x (a i) = f i x by
        rw [eval_apply, ha i, series_fcoeff (hf i)]]
    have hp := hpar (series (c i)) (continuous_series (summable_norm_coef _)) (periodic_series _)
    rw [funext (fcoeff_series (c := c i) (summable_norm_coef _)), hval] at hp
    rw [sqMass_eq_ofReal 0 (by simpa using hp.1)]
    exact ENNReal.ofReal_le_ofReal (by simpa using hp.2.2)
  have hmain : sqMass 1 (coef (linearPart a ξ)) ≤ 8 * ∑ i, sqMass 0 (c i) := by
    rw [coef_linearPart]
    refine (sqMass_sum_fin_four_le 1 _).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => ?_))
    refine (sqMass_smul_le (C := 1) (k := 0) (fun n => ?_) _).trans (le_of_eq ?_)
    · rw [pow_one, pow_zero, mul_one]
      exact wt_mul_nnnorm_invDivSymbol_le i n
    · simp [hc, coef_mul]
  have hsum : ∀ M₀, M < M₀ → ∑ i, P * energy (fun x => f i x * v x - v x * f i x) ≤
      8 * P * (r * (1 + K)) * M₀ := by
    intro M₀ hM₀
    have hpos : 0 < M₀ := hM0.trans_lt hM₀
    have hs : 0 < r / M₀ := by positivity
    have hqv : quartic v ≤ K * M₀ ^ 2 :=
      (hquartic ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM₀.le 2) hK.le)
    calc ∑ i, P * energy (fun x => f i x * v x - v x * f i x)
        ≤ ∑ i, P * (2 * ((r / M₀)⁻¹ * quartic (f i) + r / M₀ * quartic v)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (energy_bracket_le (hf i).continuous hvc hs) hP.le
      _ = 2 * P * ((r / M₀)⁻¹ * ∑ i, quartic (f i) + 4 * (r / M₀ * quartic v)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          ring
      _ ≤ 2 * P * ((r / M₀)⁻¹ * r ^ 2 + 4 * (r / M₀ * (K * M₀ ^ 2))) := by gcongr
      _ = 2 * P * (r * (1 + 4 * K)) * M₀ := by field_simp
      _ ≤ 8 * P * (r * (1 + K)) * M₀ := by nlinarith [mul_pos (mul_pos hP hr0) hpos]
  have hfin : ∑ i, P * energy (fun x => f i x * v x - v x * f i x) ≤
      8 * P * (r * (1 + K)) * M :=
    le_of_forall_pos_le_add fun ε hε => by
      have hC : 0 < 8 * P * (r * (1 + K)) := by positivity
      refine (hsum (M + ε / (8 * P * (r * (1 + K)))) (lt_add_of_pos_right _ (by positivity))).trans
        (le_of_eq ?_)
      field_simp
  calc 4 * sqMass 1 (coef (linearPart a ξ)) ≤ 4 * (8 * ∑ i, sqMass 0 (c i)) :=
        mul_le_mul' le_rfl hmain
    _ ≤ 32 * ENNReal.ofReal (∑ i, P * energy (fun x => f i x * v x - v x * f i x)) := by
        rw [← mul_assoc, ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg hP.le (energy_nonneg _)]
        refine mul_le_mul' (by norm_num) (Finset.sum_le_sum fun i _ => hbr i)
    _ ≤ 32 * ENNReal.ofReal (8 * P * (r * (1 + K)) * M) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hfin)
    _ = sqMass 1 (coef ξ) := by
        rw [sqMass_eq_ofReal 1 (summable_sq_wt_mul_coef ξ), ← hM,
          show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [hr]
        field_simp
        ring_nf

variable (𝔹) in
/-- **The mass of weight one is controlled by the norm `L²₄`.** -/
theorem exists_sq_mass_fcoeff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f →
      mass 1 (fcoeff f) ^ 2 ≤ ENNReal.ofReal (C * sobolev 4 f) := by
  obtain ⟨C, hC, hwt⟩ := exists_tsum_wt_le_sobolev 𝔹 4
  set S : ℝ := ∑' n : Fin 4 → ℤ, ((1 + ‖n‖) ^ 6)⁻¹ with hS
  refine ⟨(S + 1) * C, by positivity, fun f hf => ?_⟩
  have hS' : (∑' n : Fin 4 → ℤ, (↑(wt n ^ (2 * ((1 : ℤ) - 4))) : ℝ≥0∞)) ≤
      ENNReal.ofReal (S + 1) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
    rw [hS, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      summable_inv_one_add_norm_pow_six]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_zpow]
    congr 1
  have hW : sqMass 4 (fcoeff f) ≤ ENNReal.ofReal (C * sobolev 4 f) := by
    rw [sqMass_eq_ofReal 4 (hwt f hf).1]
    exact ENNReal.ofReal_le_ofReal (hwt f hf).2
  refine (sq_mass_le_mul_sqMass 1 4 _).trans ((mul_le_mul' hS' hW).trans_eq ?_)
  rw [mul_assoc, ← ENNReal.ofReal_mul (add_nonneg (tsum_nonneg fun n => by positivity) zero_le_one)]

end Gauge.Uhlenbeck
