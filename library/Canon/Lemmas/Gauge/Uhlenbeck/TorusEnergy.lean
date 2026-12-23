/-
Energy inequalities for periodic functions of four variables, from Fourier series.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.CubeIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Energy inequalities on the four-torus

Parseval's identity turns the energies of derivatives into weighted sums of squares of the
Fourier coefficients, for which the inequalities below hold term by term.

## Main results

* `Gauge.Uhlenbeck.exists_energy_sub_mean_le`: Poincaré's inequality.
* `Gauge.Uhlenbeck.exists_pdEnergy_le_curl_div`: the derivatives of a form are controlled by its
  exterior derivative and its divergence.
* `Gauge.Uhlenbeck.exists_tsum_wt_le_sobolev`: weighted sums of squares of the coefficients are
  controlled by the Sobolev norms.
* `Gauge.Uhlenbeck.exists_sq_norm_le_sobolev`: the supremum is controlled by the norm `L²₃`.
-/

open MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The coefficient of frequency zero is the mean. -/
theorem fcoeff_zero (f : (Fin 4 → ℝ) → 𝔹) : fcoeff f 0 = ∫ x in cube, f x := by
  simp [fcoeff, FloerAnalysis.Beltrami.phase, FloerAnalysis.Beltrami.dot]

/-- The coefficients of a difference. -/
theorem fcoeff_sub {f g : (Fin 4 → ℝ) → 𝔹} (hf : Continuous f) (hg : Continuous g)
    (n : Fin 4 → ℤ) : fcoeff (fun x => f x - g x) n = fcoeff f n - fcoeff g n := by
  simp only [fcoeff, smul_sub]
  exact integral_sub (integrableOn_cube ((continuous_phase _).smul hf))
    (integrableOn_cube ((continuous_phase _).smul hg))

/-- The coefficients of a finite sum. -/
theorem fcoeff_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 4 → ℝ) → 𝔹}
    (hf : ∀ k, Continuous (f k)) (n : Fin 4 → ℤ) :
    fcoeff (fun x => ∑ k ∈ s, f k x) n = ∑ k ∈ s, fcoeff (f k) n := by
  simp only [fcoeff, Finset.smul_sum]
  exact integral_finsetSum _ fun k _ => integrableOn_cube ((continuous_phase _).smul (hf k))

/-- The coefficients of a constant away from the frequency zero vanish. -/
theorem fcoeff_const (v : 𝔹) (n : Fin 4 → ℤ) :
    fcoeff (fun _ => v) n = if n = 0 then v else 0 := by
  rw [fcoeff, integral_smul_const, integral_phase]
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- The size of the coefficient of a partial derivative. -/
theorem sq_norm_fcoeff_pd [FiniteDimensional ℂ 𝔹] {f : (Fin 4 → ℝ) → 𝔹} (hf : SmoothPeriodic f)
    (j : Fin 4) (n : Fin 4 → ℤ) :
    ‖fcoeff (pd j f) n‖ ^ 2 = (2 * π) ^ 2 * ((n j : ℝ) ^ 2 * ‖fcoeff f n‖ ^ 2) := by
  rw [fcoeff_pd hf, norm_smul, mul_pow]
  simp [abs_of_pos Real.pi_pos, mul_pow, mul_assoc]

variable (𝔹) in
/-- **Poincaré's inequality on the four-torus.** -/
theorem exists_energy_sub_mean_le [FiniteDimensional ℂ 𝔹] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f →
      energy (fun x => f x - ∫ y in cube, f y) ≤ C * pdEnergy 1 f := by
  obtain ⟨P, hP, hpar⟩ := exists_parseval 𝔹
  refine ⟨P * P, mul_pos hP hP, fun f hf => ?_⟩
  set g : (Fin 4 → ℝ) → 𝔹 := fun x => f x - ∫ y in cube, f y with hg
  have hgc : Continuous g := hf.continuous.sub continuous_const
  obtain ⟨hgs, hg1, -⟩ := hpar g hgc fun x m => by simp [g, hf.2 x m]
  have hj : ∀ j, Summable (fun n => ‖fcoeff (pd j f) n‖ ^ 2) ∧
      (∑' n, ‖fcoeff (pd j f) n‖ ^ 2) ≤ P * energy (pd j f) := fun j =>
    ⟨(hpar _ (hf.pd j).continuous (hf.pd j).2).1, (hpar _ (hf.pd j).continuous (hf.pd j).2).2.2⟩
  have hle : ∀ n, ‖fcoeff g n‖ ^ 2 ≤ ∑ j, ‖fcoeff (pd j f) n‖ ^ 2 := by
    intro n
    rw [hg, fcoeff_sub hf.continuous continuous_const, fcoeff_const]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, ← fcoeff_zero f, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
    · rw [if_neg hn, sub_zero]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hn
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ j))
      rw [sq_norm_fcoeff_pd hf, ← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      have h1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
        exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hj)
      nlinarith [Real.two_le_pi]
  calc energy g ≤ P * ∑' n, ∑ j, ‖fcoeff (pd j f) n‖ ^ 2 :=
        hg1.trans (mul_le_mul_of_nonneg_left
          (hgs.tsum_le_tsum hle (summable_sum fun j _ => (hj j).1)) hP.le)
    _ ≤ P * ∑ j, P * energy (pd j f) := by
        rw [Summable.tsum_finsetSum fun j _ => (hj j).1]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hj j).2) hP.le
    _ = P * P * pdEnergy 1 f := by simp [pdEnergy, Finset.mul_sum, mul_assoc]

/-- A vector indexed form is controlled by its exterior product with a frequency and its inner
product with it. -/
theorem sum_sq_mul_sq_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : Fin 4 → ℝ) (c : Fin 4 → V) :
    ∑ i, ∑ j, r j ^ 2 * ‖c i‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖r i • c j - r j • c i‖ ^ 2 + ‖∑ i, r i • c i‖ ^ 2) := by
  set R : ℝ := ∑ j, r j ^ 2 with hR
  set D : ℝ := ‖∑ i, r i • c i‖
  set X : Fin 4 → Fin 4 → ℝ := fun i j => ‖r i • c j - r j • c i‖ with hX
  have hid : ∀ i, R • c i = ∑ j, r j • (r j • c i - r i • c j) + r i • ∑ j, r j • c j := fun i => by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, hR, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_smul, smul_smul, smul_smul, sq, mul_comm (r i) (r j), sub_add_cancel]
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hi : ∀ i, R ^ 2 * ‖c i‖ ^ 2 ≤ 2 * (R * ∑ j, X i j ^ 2) + 2 * (r i ^ 2 * D ^ 2) := fun i => by
    have h1 : R * ‖c i‖ ≤ ∑ j, |r j| * X i j + |r i| * D := by
      rw [← abs_of_nonneg hR0, ← Real.norm_eq_abs, ← norm_smul, hid]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq ?_))
        (by rw [norm_smul, Real.norm_eq_abs]))
      simp only [hX, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |r j|) (X i)
    simp only [sq_abs] at h2
    have h3 : (R * ‖c i‖) ^ 2 ≤ (∑ j, |r j| * X i j + |r i| * D) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hR0 (norm_nonneg _)) h1 2
    rw [← sq_abs (r i)]
    nlinarith [sq_nonneg ((∑ j, |r j| * X i j) - |r i| * D)]
  have hsum : R ^ 2 * ∑ i, ‖c i‖ ^ 2 ≤ R * (2 * (∑ i, ∑ j, X i j ^ 2 + D ^ 2)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hR]
    ring
  rcases hR0.eq_or_lt with h | h
  · have hz : ∀ j, r j = 0 := fun j =>
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j)).1
        h.symm j (Finset.mem_univ j))
    simp only [hz, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero]
    positivity
  · rw [show ∑ i, ∑ j, r j ^ 2 * ‖c i‖ ^ 2 = R * ∑ i, ‖c i‖ ^ 2 by
      simp only [hR, Finset.mul_sum, Finset.sum_mul]]
    exact le_of_mul_le_mul_left (by rw [← mul_assoc, ← sq]; exact hsum) h

variable (𝔹) in
/-- **The derivatives of a form are controlled by its exterior derivative and its divergence.** -/
theorem exists_pdEnergy_le_curl_div [FiniteDimensional ℂ 𝔹] :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
      ∑ i, pdEnergy 1 (a i) ≤
        C * (∑ i, ∑ j, energy (fun x => pd i (a j) x - pd j (a i) x) + energy (div a)) := by
  obtain ⟨P, hP, hpar⟩ := exists_parseval 𝔹
  refine ⟨P * (2 * P), by positivity, fun a ha => ?_⟩
  set c : Fin 4 → (Fin 4 → ℤ) → 𝔹 := fun i => fcoeff (a i)
  have hd : ∀ i j, Continuous (pd j (a i)) := fun i j => ((ha i).pd j).continuous
  have hL : ∀ i j, Summable (fun n => ‖fcoeff (pd j (a i)) n‖ ^ 2) ∧
      energy (pd j (a i)) ≤ P * ∑' n, ‖fcoeff (pd j (a i)) n‖ ^ 2 := fun i j =>
    ⟨(hpar _ (hd i j) ((ha i).pd j).2).1, (hpar _ (hd i j) ((ha i).pd j).2).2.1⟩
  have hX : ∀ i j, Summable (fun n => ‖fcoeff (fun x => pd i (a j) x - pd j (a i) x) n‖ ^ 2) ∧
      (∑' n, ‖fcoeff (fun x => pd i (a j) x - pd j (a i) x) n‖ ^ 2) ≤
        P * energy (fun x => pd i (a j) x - pd j (a i) x) := by
    intro i j
    have h := hpar _ ((hd j i).sub (hd i j)) fun x m => by
      simp [((ha j).pd i).2 x m, ((ha i).pd j).2 x m]
    exact ⟨h.1, h.2.2⟩
  have hD : Summable (fun n => ‖fcoeff (div a) n‖ ^ 2) ∧
      (∑' n, ‖fcoeff (div a) n‖ ^ 2) ≤ P * energy (div a) := by
    have h := hpar (div a) (continuous_finsetSum _ fun i _ => hd i i) fun x m => by
      simp only [div, ((ha _).pd _).2 x m]
    exact ⟨h.1, h.2.2⟩
  have hpd : ∀ i j n, fcoeff (pd j (a i)) n = (2 * π * Complex.I : ℂ) • ((n j : ℝ) • c i n) :=
    fun i j n => by
      rw [fcoeff_pd (ha i), ← Complex.coe_smul, smul_smul, Complex.ofReal_intCast]
  have hpt : ∀ n, ∑ i, ∑ j, ‖fcoeff (pd j (a i)) n‖ ^ 2 ≤
      2 * (∑ i, ∑ j, ‖fcoeff (fun x => pd i (a j) x - pd j (a i) x) n‖ ^ 2 +
        ‖fcoeff (div a) n‖ ^ 2) := by
    intro n
    have hdiv : fcoeff (div a) n = ∑ i, fcoeff (pd i (a i)) n := fcoeff_sum _ (fun i => hd i i) n
    rw [hdiv]
    simp only [fun i j => fcoeff_sub (hd j i) (hd i j) n, hpd, ← smul_sub, ← Finset.smul_sum,
      norm_smul (2 * π * Complex.I : ℂ), norm_smul (_ : ℝ), mul_pow, ← Finset.mul_sum, ← mul_add,
      Real.norm_eq_abs, sq_abs]
    rw [mul_left_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact sum_sq_mul_sq_norm_le (fun j => (n j : ℝ)) fun i => c i n
  have hsL : Summable fun n => ∑ i, ∑ j, ‖fcoeff (pd j (a i)) n‖ ^ 2 :=
    summable_sum fun i _ => summable_sum fun j _ => (hL i j).1
  have hsX : Summable fun n =>
      ∑ i, ∑ j, ‖fcoeff (fun x => pd i (a j) x - pd j (a i) x) n‖ ^ 2 :=
    summable_sum fun i _ => summable_sum fun j _ => (hX i j).1
  calc ∑ i, pdEnergy 1 (a i) ≤ ∑ i, ∑ j, P * ∑' n, ‖fcoeff (pd j (a i)) n‖ ^ 2 := by
        simp only [pdEnergy]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hL i j).2
    _ = P * ∑' n, ∑ i, ∑ j, ‖fcoeff (pd j (a i)) n‖ ^ 2 := by
        rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hL i j).1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Summable.tsum_finsetSum fun j _ => (hL i j).1, Finset.mul_sum]
    _ ≤ P * ∑' n, 2 * (∑ i, ∑ j, ‖fcoeff (fun x => pd i (a j) x - pd j (a i) x) n‖ ^ 2 +
          ‖fcoeff (div a) n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsL.tsum_le_tsum hpt ((hsX.add hD.1).mul_left 2)) hP.le
    _ ≤ P * (2 * (∑ i, ∑ j, P * energy (fun x => pd i (a j) x - pd j (a i) x) +
          P * energy (div a))) := by
        rw [tsum_mul_left, hsX.tsum_add hD.1,
          Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hX i j).1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (Finset.sum_le_sum fun i _ => ?_) hD.2) zero_le_two) hP.le
        rw [Summable.tsum_finsetSum fun j _ => (hX i j).1]
        exact Finset.sum_le_sum fun j _ => (hX i j).2
    _ = P * (2 * P) * (∑ i, ∑ j, energy (fun x => pd i (a j) x - pd j (a i) x) +
          energy (div a)) := by
        simp only [← Finset.mul_sum]
        ring

/-- The family `(1 + ‖n‖)⁻⁶` is summable over `ℤ⁴`. -/
theorem summable_inv_one_add_norm_pow_six :
    Summable fun n : Fin 4 → ℤ => ((1 + ‖n‖) ^ 6)⁻¹ := by
  set w : ℤ → ℝ := fun k => ((1 + |(k : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ with hw
  have hone : Summable w := by
    refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => |(k : ℝ)| ^ (-(3 / 2) : ℝ))
      (Real.summable_abs_int_rpow (by norm_num)) ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _), hw]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num))
  have hprod : ∀ e : ℕ, Summable fun n : Fin e → ℤ => ∏ j, w (n j) := by
    intro e
    induction e with
    | zero => exact Summable.of_finite
    | succ e ih =>
      refine (Fin.consEquiv fun _ => ℤ).summable_iff.1 ?_
      refine (hone.mul_of_nonneg ih (fun _ => by positivity) fun _ => by positivity).congr ?_
      rintro ⟨a, b⟩
      simp [Fin.prod_univ_succ]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hprod 4)
  rw [hw, Finset.prod_inv_distrib]
  refine inv_anti₀ (by positivity) ?_
  calc ∏ j, (1 + |(n j : ℝ)|) ^ (3 / 2 : ℝ) ≤ ∏ _j : Fin 4, (1 + ‖n‖) ^ (3 / 2 : ℝ) := by
        gcongr with j
        rw [← Int.norm_eq_abs]
        exact norm_le_pi_norm n j
    _ = (1 + ‖n‖) ^ 6 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast _ 4,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 6]
        norm_num

/-- An iterated partial derivative of a smooth periodic function is smooth and periodic, and the
size of its coefficients. -/
theorem SmoothPeriodic.iterate_pd [FiniteDimensional ℂ 𝔹] {f : (Fin 4 → ℝ) → 𝔹}
    (hf : SmoothPeriodic f) (j : Fin 4) (k : ℕ) :
    SmoothPeriodic ((Uhlenbeck.pd j)^[k] f) ∧ ∀ n, ‖fcoeff ((Uhlenbeck.pd j)^[k] f) n‖ ^ 2 =
      ((2 * π) ^ 2 * (n j : ℝ) ^ 2) ^ k * ‖fcoeff f n‖ ^ 2 := by
  induction k with
  | zero => exact ⟨hf, fun n => by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.pd j, fun n => ?_⟩
    rw [sq_norm_fcoeff_pd ih.1, ih.2 n, pow_succ ((2 * π) ^ 2 * (n j : ℝ) ^ 2)]
    ring

/-- The energy of a pure derivative is at most the sum over all derivatives of that order. -/
theorem energy_iterate_pd_le (j : Fin 4) (k : ℕ) (f : (Fin 4 → ℝ) → 𝔹) :
    energy ((pd j)^[k] f) ≤ pdEnergy k f := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (Finset.single_le_sum (f := fun i => pdEnergy k (pd i f))
      (fun i _ => pdEnergy_nonneg _ _) (Finset.mem_univ j))

variable (𝔹) in
/-- The weighted sums of squares of the coefficients are controlled by the Sobolev norms. -/
theorem exists_tsum_wt_le_sobolev [FiniteDimensional ℂ 𝔹] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f →
      Summable (fun n => ((1 + ‖n‖) ^ k * ‖fcoeff f n‖) ^ 2) ∧
        ∑' n, ((1 + ‖n‖) ^ k * ‖fcoeff f n‖) ^ 2 ≤ C * sobolev k f := by
  obtain ⟨P, hP, hpar⟩ := exists_parseval 𝔹
  refine ⟨4 ^ k * (5 * P), by positivity, fun f hf => ?_⟩
  have hD := fun j => hf.iterate_pd j k
  have hw : ∀ n, ((1 + ‖n‖) ^ k * ‖fcoeff f n‖) ^ 2 ≤
      4 ^ k * (‖fcoeff f n‖ ^ 2 + ∑ j, ‖fcoeff ((pd j)^[k] f) n‖ ^ 2) := by
    intro n
    have hs : 0 ≤ ∑ j, ‖fcoeff ((pd j)^[k] f) n‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    rcases le_or_gt ‖n‖ 1 with h | h
    · calc ((1 + ‖n‖) ^ 2) ^ k * ‖fcoeff f n‖ ^ 2 ≤ 4 ^ k * ‖fcoeff f n‖ ^ 2 := by
            gcongr
            nlinarith [norm_nonneg n]
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hs
    · obtain ⟨j, hjn⟩ : ∃ j, ‖n‖ ≤ ‖n j‖ := by
        by_contra hcon
        push Not at hcon
        exact lt_irrefl _ ((pi_norm_lt_iff (lt_trans one_pos h)).2 hcon)
      rw [Int.norm_eq_abs] at hjn
      calc ((1 + ‖n‖) ^ 2) ^ k * ‖fcoeff f n‖ ^ 2
          ≤ (4 * ((2 * π) ^ 2 * (n j : ℝ) ^ 2)) ^ k * ‖fcoeff f n‖ ^ 2 := by
            gcongr
            rw [← sq_abs (n j : ℝ)]
            nlinarith [norm_nonneg n, Real.two_le_pi,
              one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ 2 * π by linarith [Real.two_le_pi]),
              pow_le_pow_left₀ (norm_nonneg n) hjn 2]
        _ = 4 ^ k * ‖fcoeff ((pd j)^[k] f) n‖ ^ 2 := by rw [(hD j).2 n, mul_pow, mul_assoc]
        _ ≤ _ := by
            gcongr
            exact (Finset.single_le_sum (f := fun j => ‖fcoeff ((pd j)^[k] f) n‖ ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
              (le_add_of_nonneg_left (sq_nonneg _))
  have hp0 := hpar f hf.continuous hf.2
  have hp := fun j => hpar _ (hD j).1.continuous (hD j).1.2
  have hR := (hp0.1.add (summable_sum (s := Finset.univ) fun j _ => (hp j).1)).mul_left
    ((4 : ℝ) ^ k)
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hw hR
  refine ⟨hs, (hs.tsum_le_tsum hw hR).trans ?_⟩
  rw [tsum_mul_left, hp0.1.tsum_add (summable_sum fun j _ => (hp j).1),
    Summable.tsum_finsetSum fun j _ => (hp j).1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add hp0.2.2
    (Finset.sum_le_sum fun j _ => (hp j).2.2)).trans ?_) (by positivity)
  have h0 : energy f ≤ sobolev k f :=
    Finset.single_le_sum (f := fun i => pdEnergy i f) (fun i _ => pdEnergy_nonneg _ _)
      (Finset.mem_range.2 k.succ_pos)
  have h1 : ∀ j, P * energy ((pd j)^[k] f) ≤ P * sobolev k f := fun j =>
    mul_le_mul_of_nonneg_left ((energy_iterate_pd_le j k f).trans
      (Finset.single_le_sum (f := fun i => pdEnergy i f) (fun i _ => pdEnergy_nonneg _ _)
        (Finset.mem_range.2 k.lt_succ_self))) hP.le
  calc P * energy f + ∑ j, P * energy ((pd j)^[k] f)
      ≤ P * sobolev k f + ∑ _j : Fin 4, P * sobolev k f :=
        add_le_add (mul_le_mul_of_nonneg_left h0 hP.le) (Finset.sum_le_sum fun j _ => h1 j)
    _ = 5 * P * sobolev k f := by simp; ring

variable (𝔹) in
/-- **The supremum is controlled by the norm `L²₃`.** -/
theorem exists_sq_norm_le_sobolev [FiniteDimensional ℂ 𝔹] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 4 → ℝ) → 𝔹, SmoothPeriodic f → ∀ x,
      ‖f x‖ ^ 2 ≤ C * sobolev 3 f := by
  obtain ⟨C₃, hC₃, hwt⟩ := exists_tsum_wt_le_sobolev 𝔹 3
  set S : ℝ := ∑' n : Fin 4 → ℤ, ((1 + ‖n‖) ^ 6)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨(S + 1) * C₃, by positivity, fun f hf x => ?_⟩
  obtain ⟨hsW, hW⟩ := hwt f hf
  set W : ℝ := ∑' n, ((1 + ‖n‖) ^ 3 * ‖fcoeff f n‖) ^ 2
  have hsum0 : Summable fun n => ‖fcoeff f n‖ :=
    summable_norm_of_mass_ne_top le_rfl (mass_fcoeff_ne_top hf 0)
  have hbd : ‖f x‖ ≤ ∑' n, ‖fcoeff f n‖ := by
    conv_lhs => rw [← series_fcoeff hf, series]
    refine (norm_tsum_le_tsum_norm (summable_norm_smul_phase hsum0 x)).trans (le_of_eq ?_)
    simp [norm_smul, FloerAnalysis.Beltrami.norm_phase]
  have hW0 : 0 ≤ W := tsum_nonneg fun n => by positivity
  have hCS : ∑' n, ‖fcoeff f n‖ ≤ Real.sqrt (S * W) := by
    refine Real.tsum_le_of_sum_le (fun n => norm_nonneg _) fun s => Real.le_sqrt_of_sq_le ?_
    have h : ∀ n, ‖fcoeff f n‖ =
        ((1 + ‖n‖) ^ 3)⁻¹ * ((1 + ‖n‖) ^ 3 * ‖fcoeff f n‖) := fun n =>
      (inv_mul_cancel_left₀ (by positivity) _).symm
    rw [Finset.sum_congr rfl fun n _ => h n]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul ((le_of_eq (Finset.sum_congr rfl fun n _ => ?_)).trans
      (summable_inv_one_add_norm_pow_six.sum_le_tsum s fun n _ => by positivity))
      (hsW.sum_le_tsum s fun n _ => by positivity) (Finset.sum_nonneg fun n _ => by positivity) hS
    rw [inv_pow, ← pow_mul]
  calc ‖f x‖ ^ 2 ≤ Real.sqrt (S * W) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd.trans hCS) 2
    _ = S * W := Real.sq_sqrt (mul_nonneg hS hW0)
    _ ≤ (S + 1) * (C₃ * sobolev 3 f) := mul_le_mul (by linarith) hW hW0 (by linarith)
    _ = _ := by ring

end Gauge.Uhlenbeck
