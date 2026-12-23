/-
The switched operator of `π` and a turned conjugation on the admitted functions of the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Coupled.Modes
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming

/-!
# The equation `∂ₛ u + i ∂ₜ u + π u + κ a (s) exp (2π i m t) ū = f`

The potential `z ↦ π z + κ exp (2π i m t) z̄` is negative hyperbolic for `m = 1` and elliptic for
`m = 0`.  Its switched operator is bijective on the admitted functions for `|m| ≤ 1`, `|κ| ≤ 1`,
and the solutions depend continuously on `κ` at every point.

## Main result

* `GaugeAnalysis.Coupled.exists_solutionFamily`.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

noncomputable section

open FarFloer.Taubes

namespace GaugeAnalysis.Coupled

open Hyperbolic (conj_character mode_conj mode_mul_left isPeriodicField_mul_left)

/-- The potential `z ↦ π z + κ exp (2π i m t) z̄`. -/
def twisted (m : ℤ) (κ t : ℝ) : ℂ →L[ℝ] ℂ :=
  (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ +
    ((κ : ℂ) * character m t) • Complex.conjCLE.toContinuousLinearMap

theorem twisted_apply (m : ℤ) (κ t : ℝ) (z : ℂ) :
    twisted m κ t z = Real.pi * z + κ * character m t * conj z :=
  rfl

theorem twisted_zero (m : ℤ) : twisted m 0 =
    fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  funext t
  ext z
  simp [twisted]

/-- The potential of the switched operator. -/
def switched (m : ℤ) (κ : ℝ) : ℝ → ℝ → ℂ →L[ℝ] ℂ :=
  switchedPotential (twisted m κ) fun _ => (Real.pi : ℂ) • ContinuousLinearMap.id ℝ ℂ

theorem switched_apply (m : ℤ) (κ s t : ℝ) (z : ℂ) :
    switched m κ s t z = Real.pi * z + coupling κ s * (character m t * conj z) := by
  simp only [switched, switchedPotential, coupling, Hyperbolic.step, add_apply, smul_apply,
    twisted_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem cylinderOperator_switched (m : ℤ) (κ : ℝ) (u : CylinderField) (s t : ℝ) :
    cylinderOperator (switched m κ) u s t =
        timeDerivative u s t + Complex.I * circleDerivative u s t +
      (Real.pi * u s t + coupling κ s * (character m t * conj (u s t))) := by
  rw [cylinderOperator, switched_apply]
  rfl

theorem character_mul (n i : ℤ) (t : ℝ) : character n t * character i t = character (n + i) t := by
  simp only [character, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The twisted conjugate exchanges the modes `n` and `m - n`. -/
theorem mode_twist (m : ℤ) (f : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) :
    mode (fun s t => character m t * conj (f s t)) n s = conj (mode f (m - n) s) := by
  rw [mode, mode, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_mul, conj_character, neg_sub]
  rw [← mul_assoc, character_mul]
  ring_nf

/-! ### The series of the modes -/

variable {m : ℤ} {κ w M : ℝ} {F : ℝ → ℝ → ℂ} {V : ℤ → ℝ → ℂ}

/-- The modes decay rapidly over compact intervals, uniformly in `κ`. -/
theorem exists_pow_mul_norm_le (hm : |m| ≤ 1) (hF : IsPeriodicField F)
    (hM : ∀ s t, ‖F s t‖ ≤ M) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ κ ∈ Icc (-1 : ℝ) 1, ∀ V, IsModes m κ w (mode F) V → ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
      (1 + |(n : ℝ)|) ^ k * ‖V n s‖ ≤ C := by
  obtain ⟨L, hL⟩ := exists_mode_le hF k (R + 1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hgb : ∀ n s, ‖mode F n s‖ ≤ M := fun n s => norm_mode_le (hM s) n
  refine ⟨2 * (2 ^ k * max L 0 + M * (16 ^ k * k.factorial)), fun κ hκ V hV n s hs => ?_⟩
  set c := pairSize m n with hc
  obtain ⟨hc3, hcn⟩ : Real.pi ≤ pairSize m n ∧ 1 + |(n : ℝ)| ≤ 2 * pairSize m n :=
    ⟨pi_le_pairSize m n, one_add_abs_le_pairSize hm n⟩
  rw [← hc] at hc3 hcn
  have hc0 : 0 ≤ c := Real.pi_pos.le.trans hc3
  set P := (1 + |(n : ℝ)|) ^ k with hP
  have hP0 : 0 < P := by positivity
  set E := Real.exp (-(c / 8))
  set C := 2 ^ k * max L 0 / P + M * E with hC
  have hC0 : 0 ≤ C := by positivity
  have hle : ∀ i : ℤ, 1 + |(n : ℝ)| ≤ 2 * (1 + |(i : ℝ)|) →
      ∀ r, ‖mode F i r‖ ≤ C * Real.exp (c / 8 * |r - s|) := fun i hi r => by
    rcases le_total |r - s| 1 with h | h
    · have h1 : ‖mode F i r‖ ≤ 2 ^ k * max L 0 / P := by
        rw [le_div_iff₀' hP0]
        calc P * ‖mode F i r‖ ≤ (2 * (1 + |(i : ℝ)|)) ^ k * ‖mode F i r‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi k) (norm_nonneg _)
          _ = 2 ^ k * ((1 + |(i : ℝ)|) ^ k * ‖mode F i r‖) := by rw [mul_pow, mul_assoc]
          _ ≤ 2 ^ k * max L 0 := mul_le_mul_of_nonneg_left ((hL i r
              (by linarith [abs_sub_abs_le_abs_sub r s])).trans (le_max_left L 0)) (by positivity)
      exact (h1.trans (le_add_of_nonneg_right (by positivity))).trans
        (le_mul_of_one_le_right hC0 (Real.one_le_exp (by positivity)))
    · refine (hgb i r).trans ?_
      rw [hC, add_mul, mul_assoc M, ← Real.exp_add]
      refine le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hM0
        (Real.one_le_exp ?_))
      nlinarith [Real.pi_pos]
  have hPE : P * E ≤ 16 ^ k * k.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (x := (1 + |(n : ℝ)|) / 16) (by positivity) k
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    calc Real.exp ((1 + |(n : ℝ)|) / 16) * k.factorial * 16 ^ k * E
        = 16 ^ k * k.factorial * (Real.exp ((1 + |(n : ℝ)|) / 16) * E) := by ring
      _ ≤ 16 ^ k * k.factorial * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  have h := hV.norm_le hκ hw hw' (fun i => (contDiff_mode hF i).continuous) hgb
    (hle n (by linarith [abs_nonneg (n : ℝ)])) (hle (m - n) (one_add_abs_le hm n))
  rw [← hc] at h
  refine (mul_le_mul_of_nonneg_left h hP0.le).trans ?_
  calc P * (4 * C / c) ≤ P * (2 * C) := mul_le_mul_of_nonneg_left (by
        rw [div_le_iff₀ (by linarith [Real.pi_pos])]
        nlinarith [Real.two_le_pi]) hP0.le
    _ = 2 * (2 ^ k * max L 0 + M * (P * E)) := by rw [hC]; field_simp
    _ ≤ _ := by gcongr

theorem IsModes.contDiff (hV : IsModes m κ w (mode F) V) (hF : IsPeriodicField F) (n : ℤ) :
    ContDiff ℝ ∞ (V n) := contDiff_infty.2 fun k => by
  induction k generalizing n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (hV.ode n s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hV.ode n s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (hV.ode n s).deriv]
    exact ((contDiff_const.mul (ih n)).sub (((contDiff_coupling κ).of_le
      (by exact_mod_cast le_top)).mul (Complex.conjCLE.contDiff.comp (ih (m - n))))).add
        ((contDiff_mode hF n).of_le (by exact_mod_cast le_top))

/-- All derivatives of the modes decay rapidly over compact intervals. -/
theorem IsModes.isRapid (hm : |m| ≤ 1) (hV : IsModes m κ w (mode F) V)
    (hκ : κ ∈ Icc (-1 : ℝ) 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1 / 2) (hF : IsPeriodicField F) (hM : ∀ s t, ‖F s t‖ ≤ M) : IsRapid V := by
  have hsm := hV.contDiff hF
  have hiter : ∀ j : ℕ, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ,
      ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
        (1 + |(n : ℝ)|) ^ k * ‖iteratedDeriv j (fun r => φ r * V n r) s‖ ≤ C := by
    intro j
    induction j with
    | zero =>
      intro φ hφ k R
      obtain ⟨C, hC⟩ := exists_pow_mul_norm_le hm hF hM hw hw' k R
      obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
        hφ.continuous.continuousOn
      refine ⟨A * C, fun n s hs => ?_⟩
      rw [iteratedDeriv_zero, norm_mul, mul_left_comm]
      exact mul_le_mul (hA s (abs_le.1 hs)) (hC κ hκ V hV n s hs) (by positivity)
        ((norm_nonneg _).trans (hA s (abs_le.1 hs)))
    | succ j ih =>
      intro φ hφ k R
      have hφ' : ContDiff ℝ ∞ (fun r => deriv φ r + ((w - Real.pi : ℝ) : ℂ) * φ r) :=
        (contDiff_infty_iff_deriv.1 hφ).2.add (contDiff_const.mul hφ)
      have hψ : ContDiff ℝ ∞ (fun r => coupling κ r * conj (φ r)) :=
        (contDiff_coupling κ).mul (Complex.conjCLE.contDiff.comp hφ)
      obtain ⟨A, hA⟩ := ih _ hφ' k R
      obtain ⟨C, hC⟩ := ih φ hφ (k + 1) R
      obtain ⟨C', hC'⟩ := ih _ hψ k R
      obtain ⟨E, hE⟩ := exists_iteratedDeriv_mode_le (isPeriodicField_mul_left hφ hF) j k R
      refine ⟨A + 2 * Real.pi * C + 2 ^ k * C' + E, fun n s hs => ?_⟩
      have hd : deriv (fun r => φ r * V n r) = fun r =>
          (deriv φ r + ((w - Real.pi : ℝ) : ℂ) * φ r) * V n r +
            ((2 * Real.pi * n : ℝ) : ℂ) * (φ r * V n r) -
            conj (coupling κ r * conj (φ r) * V (m - n) r) +
            mode (fun s t => φ s * F s t) n r := funext fun r => by
        rw [((hφ.differentiable (by simp) r).hasDerivAt.fun_mul (hV.ode n r)).deriv, mode_mul_left,
          map_mul, map_mul, Complex.conj_conj, conj_coupling]
        simp only [modeExponent]
        push_cast
        ring
      have c1 : ContDiff ℝ ∞ fun r => (deriv φ r + ((w - Real.pi : ℝ) : ℂ) * φ r) * V n r :=
        hφ'.mul (hsm n)
      have c2 : ContDiff ℝ ∞ fun r => φ r * V n r := hφ.mul (hsm n)
      have c3 : ContDiff ℝ ∞ fun r => conj (coupling κ r * conj (φ r) * V (m - n) r) :=
        Complex.conjCLE.contDiff.comp (hψ.mul (hsm (m - n)))
      have c4 : ContDiff ℝ ∞ fun r => mode (fun s t => φ s * F s t) n r :=
        contDiff_mode (isPeriodicField_mul_left hφ hF) n
      have cle : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ContDiffAt ℝ j g s := fun hg =>
        (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [iteratedDeriv_succ', hd,
        iteratedDeriv_fun_add (cle ((c1.add (contDiff_const.mul c2)).sub c3)) (cle c4),
        iteratedDeriv_fun_sub (cle (c1.add (contDiff_const.mul c2))) (cle c3),
        iteratedDeriv_fun_add (cle c1) (cle (contDiff_const.mul c2)),
        iteratedDeriv_const_mul_field]
      have hn : 0 ≤ (1 + |(n : ℝ)|) ^ k := by positivity
      have h2 : (1 + |(n : ℝ)|) ^ k * ‖((2 * Real.pi * n : ℝ) : ℂ) *
          iteratedDeriv j (fun r => φ r * V n r) s‖ ≤ 2 * Real.pi * C := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
        calc _ ≤ (1 + |(n : ℝ)|) ^ k * (2 * Real.pi * (1 + |(n : ℝ)|) *
              ‖iteratedDeriv j (fun r => φ r * V n r) s‖) := by gcongr; linarith
          _ = 2 * Real.pi * ((1 + |(n : ℝ)|) ^ (k + 1) *
              ‖iteratedDeriv j (fun r => φ r * V n r) s‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hC n s hs) Real.two_pi_pos.le
      have h3 : (1 + |(n : ℝ)|) ^ k * ‖iteratedDeriv j
          (fun r => conj (coupling κ r * conj (φ r) * V (m - n) r)) s‖ ≤ 2 ^ k * C' := by
        rw [Hyperbolic.iteratedDeriv_norm_conj]
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (one_add_abs_le hm n) k)
          (norm_nonneg _)).trans ?_
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC' (m - n) s hs) (by positivity)
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        ((_root_.norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) hn).trans ?_
      rw [mul_add, mul_add, mul_add]
      exact add_le_add (add_le_add (add_le_add (hA n s hs) h2) h3) (hE n s hs)
  exact ⟨hsm, fun j k R => by simpa using hiter j (fun _ => 1) contDiff_const k R⟩

/-- The function with bounded modes is bounded. -/
theorem IsModes.exists_series_le (hm : |m| ≤ 1) (hV : IsModes m κ w (mode F) V)
    (hκ : κ ∈ Icc (-1 : ℝ) 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) (hF : IsPeriodicField F) (hM : ∀ s t, ‖F s t‖ ≤ M) :
    ∃ B : ℝ, ∀ s t, ‖series V s t‖ ≤ B := by
  have hgc : ∀ n, Continuous (mode F n) := fun n => (contDiff_mode hF n).continuous
  have hgb : ∀ n s, ‖mode F n s‖ ≤ M := fun n s => norm_mode_le (hM s) n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hnw : ∀ n : ℤ, Real.pi - w ≠ 2 * Real.pi * n := fun n h => by
    have h1 := (le_abs_weighted hw hw' m n).1
    rw [show modeExponent (Real.pi - w) n = 0 by rw [modeExponent]; linarith, abs_zero] at h1
    linarith [pi_le_pairSize m n, Real.two_le_pi]
  obtain ⟨ε, hε, hgap⟩ := exists_gap hnw
  obtain ⟨K, hK⟩ := exists_sum_exponent_le hnw
  let G : ℤ → ℝ → ℂ := fun n r => mode F n r - coupling κ r * conj (V (m - n) r)
  have hGc : ∀ n, Continuous (G n) := fun n => (hgc n).sub
    ((contDiff_coupling κ).continuous.mul
      (Complex.continuous_conj.comp (hV.contDiff hF (m - n)).continuous))
  have hG1 : ∀ n r, ‖coupling κ r * conj (V (m - n) r)‖ ≤ 8 * M / (1 + |(n : ℝ)|) := fun n r => by
    rw [norm_mul, Complex.norm_conj]
    have h := hV.norm_le_div hκ hw hw' hgc hgb (m - n) r
    rw [pairSize_swap] at h
    refine ((mul_le_of_le_one_left (norm_nonneg _) (norm_coupling_le hκ r)).trans h).trans ?_
    rw [div_le_div_iff₀ (Real.pi_pos.trans_le (pi_le_pairSize m n)) (by positivity)]
    nlinarith [one_add_abs_le_pairSize hm n]
  have hres : ∀ n, V n = response (modeExponent (Real.pi - w) n) (G n) := fun n =>
    eq_response_of_bounded (abs_pos.1 (hε.trans_le (hgap n))) (hGc n) (M := M + 8 * M)
      (fun r => (_root_.norm_sub_le _ _).trans (add_le_add (hgb n r) ((hG1 n r).trans
        (div_le_self (by positivity) (le_add_of_nonneg_right (abs_nonneg _))))))
      (fun r => (hV.ode n r).congr_deriv (by simp only [G]; ring))
      (hV.norm_le_const hκ hw hw' hgc hgb n)
  set S := ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
  set Q := Real.sqrt (2 * M ^ 2 + 2 * ((8 * M) ^ 2 * S))
  refine ⟨K * Real.Gamma (3 / 2) + Q ^ 2 * ((1 / ε) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)),
    fun s t => ?_⟩
  refine le_of_tendsto (((hV.isRapid hm hκ hw hw' hF hM).hasSum_series s t).norm)
    (Eventually.of_forall fun T => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_character, mul_one]
  rw [Finset.sum_congr rfl fun n _ => congrArg norm (congrFun (hres n) s)]
  refine sum_norm_response_le hε (fun n _ => hgap n) (fun n _ => hGc n) (fun r => ?_) (hK T) s
  rw [Real.sq_sqrt (by positivity)]
  have hG2 : ∀ n : ℤ, ‖G n r‖ ^ 2 ≤ 2 * ‖mode F n r‖ ^ 2 +
      2 * ((8 * M) ^ 2 * ((1 + |(n : ℝ)|) ^ 2)⁻¹) := fun n => by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((_root_.norm_sub_le _ _).trans
      (add_le_add le_rfl (hG1 n r))) 2).trans ((add_sq_le).trans_eq ?_)
    field_simp
  refine (Finset.sum_le_sum fun n _ => hG2 n).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  gcongr
  · exact sum_sq_mode_le hF (hM r) T
  · exact summable_inv_one_add_sq.sum_le_tsum T fun n _ => by positivity

/-- The function with these modes solves the weighted equation. -/
theorem IsModes.operator_series (hm : |m| ≤ 1) (hV : IsModes m κ w (mode F) V)
    (hκ : κ ∈ Icc (-1 : ℝ) 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) (hF : IsPeriodicField F) (hM : ∀ s t, ‖F s t‖ ≤ M) (s t : ℝ) :
    timeDerivative (series V) s t + Complex.I * circleDerivative (series V) s t +
      ((Real.pi - w : ℝ) : ℂ) * series V s t +
      coupling κ s * (character m t * conj (series V s t)) = F s t := by
  have hr := hV.isRapid hm hκ hw hw' hF hM
  rw [hr.timeDerivative_series, hr.circleDerivative_series]
  have hconj : HasSum (fun n => conj (V (m - n) s) * character n t)
      (character m t * conj (series V s t)) := by
    have h := (Complex.hasSum_conj'.2 (hr.hasSum_series s t)).mul_left (character m t)
    refine ((Equiv.subLeft m).hasSum_iff.2 h).congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply, map_mul, conj_character]
    rw [mul_left_comm, character_mul]
    ring_nf
  have h := (((hr.deriv.hasSum_series s t).add
    ((hr.times.hasSum_series s t).mul_left Complex.I)).add
      ((hr.hasSum_series s t).mul_left ((Real.pi - w : ℝ) : ℂ))).add
        (hconj.mul_left (coupling κ s))
  refine h.unique ((hasSum_series_mode hF s t).congr_fun fun n => ?_)
  rw [(hV.ode n s).deriv, modeExponent]
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * n * V n s * character n t) * Complex.I_mul_I

/-! ### The solutions -/

/-- Without the weight the modes solve the equation of the modes of the right-hand side. -/
theorem IsModes.hasDerivAt_unweighted {h : ℤ → ℝ → ℂ}
    (hV : IsModes m κ w (fun n s => (Real.exp (w * s) : ℂ) * h n s) V) (n : ℤ) (s : ℝ) :
    HasDerivAt (fun r => (Real.exp (-w * r) : ℂ) * V n r)
      ((modeExponent Real.pi n : ℂ) * ((Real.exp (-w * s) : ℂ) * V n s) -
        coupling κ s * conj ((Real.exp (-w * s) : ℂ) * V (m - n) s) + h n s) s := by
  have he : HasDerivAt (fun r : ℝ => (Real.exp (-w * r) : ℂ))
      ((Real.exp (-w * s) : ℂ) * -w) s := by
    simpa [-Complex.ofReal_exp] using ((hasDerivAt_id s).const_mul (-w)).exp.ofReal_comp
  refine (he.fun_mul (hV.ode n s)).congr_deriv ?_
  have e : (Real.exp (-w * s) : ℂ) * (Real.exp (w * s) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  rw [modeExponent_weight, map_mul, Complex.conj_ofReal]
  push_cast [-Complex.ofReal_exp]
  linear_combination h n s * e

/-- The modes of an admitted solution solve the equation of the modes of the right-hand side. -/
theorem hasDerivAt_mode_solution {u f : CylinderField} (hu : IsPeriodicField u)
    (hf : IsPeriodicField f) (h : cylinderOperator (switched m κ) u = f) (n : ℤ) (s : ℝ) :
    HasDerivAt (mode u n) ((modeExponent Real.pi n : ℂ) * mode u n s -
      coupling κ s * conj (mode u (m - n) s) + mode f n s) s := by
  refine (hasDerivAt_mode hu n s).congr_deriv ?_
  have hi : ∀ g : ℝ → ℝ → ℂ, Continuous (g s) →
      IntervalIntegrable (fun t => character (-n) t * g s t) volume 0 1 := fun g hg =>
    ((continuous_character _).mul hg).intervalIntegrable _ _
  have hg : Continuous fun t => coupling κ s * (character m t * conj (u s t)) :=
    continuous_const.mul ((continuous_character m).mul
      (Complex.continuous_conj.comp (hu.continuous_right s)))
  have h1 : mode (timeDerivative u) n s = -Complex.I * mode (circleDerivative u) n s -
      (Real.pi : ℂ) * mode u n s -
      coupling κ s * mode (fun s t => character m t * conj (u s t)) n s + mode f n s := by
    rw [← mode_mul_left (coupling κ) (fun s t => character m t * conj (u s t))]
    simp only [mode]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((hi _ (hu.circleDerivative.continuous_right s)).const_mul _)
        ((hi _ (hu.continuous_right s)).const_mul _),
      ← intervalIntegral.integral_sub (((hi _ (hu.circleDerivative.continuous_right s)).const_mul
        _).sub ((hi _ (hu.continuous_right s)).const_mul _)) (hi
          (fun s t => coupling κ s * (character m t * conj (u s t))) hg),
      ← intervalIntegral.integral_add ((((hi _ (hu.circleDerivative.continuous_right s)).const_mul
        _).sub ((hi _ (hu.continuous_right s)).const_mul _)).sub (hi
          (fun s t => coupling κ s * (character m t * conj (u s t))) hg))
        (hi _ (hf.continuous_right s))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← h, cylinderOperator_switched]
    ring
  rw [h1, mode_circleDerivative hu, mode_twist, modeExponent]
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * n * mode u n s)) * Complex.I_mul_I

/-- **The solutions**: the switched operators are bijective on the admitted functions, and the
solutions for one right-hand side depend continuously on `κ` at every point. -/
theorem exists_solutionFamily (hm : |m| ≤ 1) {f : CylinderField} (hf : f ∈ cylinderFields) :
    ∃ u : ℝ → CylinderField,
      (∀ κ ∈ Icc (-1 : ℝ) 1, u κ ∈ cylinderFields ∧ cylinderOperator (switched m κ) (u κ) = f ∧
        ∀ v ∈ cylinderFields, cylinderOperator (switched m κ) v = f → v = u κ) ∧
      ∀ s t, ContinuousOn (fun κ => u κ s t) (Icc (-1 : ℝ) 1) := by
  obtain ⟨δ₀, hδ₀, hbd⟩ := exists_exp_bound hf
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hf' := isPeriodicField_of_mem hf
  let F : ℝ → ℝ → ℝ → ℂ := fun a s t => (Real.exp (a * s) : ℂ) * f s t
  have hF : ∀ a, IsPeriodicField (F a) := fun a => (operator_exp_mul hf' a 0 0 0).1
  have hFb : ∀ a, 0 < a → a ≤ δ → ∃ M : ℝ, ∀ s t, ‖F a s t‖ ≤ M := fun a ha had => by
    obtain ⟨C, hC⟩ := hbd a ha (had.trans (min_le_left _ _))
    refine ⟨C, fun s t => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hC s t) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  have hmodeF : ∀ a, mode (F a) = fun n s => (Real.exp (a * s) : ℂ) * mode f n s := fun a =>
    funext₂ fun n s => mode_mul_left (fun s => (Real.exp (a * s) : ℂ)) f n s
  have hmodes : ∀ a κ, ∃ V, 0 < a → a ≤ δ → κ ∈ Icc (-1 : ℝ) 1 → IsModes m κ a (mode (F a)) V :=
    fun a κ => by
      by_cases h : 0 < a ∧ a ≤ δ ∧ κ ∈ Icc (-1 : ℝ) 1
      · obtain ⟨M, hM⟩ := hFb a h.1 h.2.1
        obtain ⟨V, hV⟩ := exists_isModes h.2.2 h.1.le (h.2.1.trans (min_le_right _ _))
          (g := mode (F a)) (fun n => (contDiff_mode (hF a) n).continuous)
          fun n s => norm_mode_le (hM s) n
        exact ⟨V, fun _ _ _ => hV⟩
      · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose V hV using hmodes
  let sol : ℝ → ℝ → CylinderField := fun a κ s t =>
    (Real.exp (-a * s) : ℂ) * series (V a κ) s t
  have hexp : ∀ a, 0 < a → a ≤ δ → ∀ s : ℝ, Real.exp (-a * s) ≤ Real.exp (|s| / 2) :=
    fun a ha had s => Real.exp_le_exp.2 (by
      nlinarith [neg_abs_le s, abs_nonneg s, le_abs_self s, had.trans (min_le_right δ₀ (1 / 2))])
  have hgrow : ∀ a, 0 < a → a ≤ δ → ∀ κ ∈ Icc (-1 : ℝ) 1, ∃ K, 0 ≤ K ∧ ∀ (n : ℤ) (s : ℝ),
      ‖(Real.exp (-a * s) : ℂ) * V a κ n s‖ ≤ K * Real.exp (|s| / 2) := fun a ha had κ hκ => by
    obtain ⟨M, hM⟩ := hFb a ha had
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
    refine ⟨2 * M, by positivity, fun n s => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul ((hV a κ ha had hκ).norm_le_const hκ ha.le (had.trans (min_le_right _ _))
      (fun n => (contDiff_mode (hF a) n).continuous) (fun n s => norm_mode_le (hM s) n) n s)
      (hexp a ha had s) (Real.exp_pos _).le (by positivity)
  have hode : ∀ a, 0 < a → a ≤ δ → ∀ κ ∈ Icc (-1 : ℝ) 1, ∀ (n : ℤ) (s : ℝ), _ :=
    fun a ha had κ hκ => (hmodeF a ▸ hV a κ ha had hκ).hasDerivAt_unweighted
  have hsum : ∀ a, 0 < a → a ≤ δ → ∀ κ ∈ Icc (-1 : ℝ) 1, ∀ s t,
      HasSum (fun n => (Real.exp (-a * s) : ℂ) * V a κ n s * character n t) (sol a κ s t) :=
    fun a ha had κ hκ s t => by
      obtain ⟨M, hM⟩ := hFb a ha had
      simpa only [mul_assoc] using (((hV a κ ha had hκ).isRapid hm hκ ha.le
        (had.trans (min_le_right _ _)) (hF a) hM).hasSum_series s t).mul_left
          (Real.exp (-a * s) : ℂ)
  have heq : ∀ κ ∈ Icc (-1 : ℝ) 1, ∀ {u : CylinderField} (v : ℤ → ℝ → ℂ),
      (∀ s t, HasSum (fun n => v n s * character n t) (u s t)) →
      (∀ n s, HasDerivAt (v n) ((modeExponent Real.pi n : ℂ) * v n s -
        coupling κ s * conj (v (m - n) s) + mode f n s) s) →
      (∃ K, ∀ n s, ‖v n s‖ ≤ K * Real.exp (|s| / 2)) → u = sol δ κ := by
    rintro κ hκ u v hv hv' ⟨K, hK⟩
    obtain ⟨K', -, hK'⟩ := hgrow δ hδ le_rfl κ hκ
    let d : ℤ → ℝ → ℂ := fun n s => v n s - (Real.exp (-δ * s) : ℂ) * V δ κ n s
    have hd : ∀ n, d n = 0 := eq_zero_of_modes hκ (m := m) (K := K + K')
      (fun n s => ((hv' n s).sub (hode δ hδ le_rfl κ hκ n s)).congr_deriv (by
        simp only [d, map_sub, map_mul]
        ring))
      fun n s => (_root_.norm_sub_le _ _).trans
        ((add_le_add (hK n s) (hK' n s)).trans_eq (add_mul _ _ _).symm)
    funext s t
    refine (hv s t).unique ((hsum δ hδ le_rfl κ hκ s t).congr_fun fun n => ?_)
    rw [sub_eq_zero.1 (congrFun (hd n) s)]
  have hfield : ∀ a, 0 < a → a ≤ δ → ∀ κ ∈ Icc (-1 : ℝ) 1,
      IsPeriodicField (sol a κ) ∧ (∃ C : ℝ, ∀ s t, ‖sol a κ s t‖ ≤ C * Real.exp (-a * s)) ∧
        cylinderOperator (switched m κ) (sol a κ) = f := fun a ha had κ hκ => by
    obtain ⟨M, hM⟩ := hFb a ha had
    have hw' := had.trans (min_le_right _ _)
    have hVa := hV a κ ha had hκ
    have hr := hVa.isRapid hm hκ ha.le hw' (hF a) hM
    obtain ⟨B, hB⟩ := hVa.exists_series_le hm hκ ha.le hw' (hF a) hM
    refine ⟨(operator_exp_mul hr.isPeriodicField_series (-a) 0 0 0).1, ⟨B, fun s t => ?_⟩, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le
    · funext s t
      have h1 := (operator_exp_mul hr.isPeriodicField_series (-a) Real.pi s t).2
      have h2 := hVa.operator_series hm hκ ha.le hw' (hF a) hM s t
      have e : (Real.exp (-a * s) : ℂ) * (Real.exp (a * s) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      rw [cylinderOperator_switched]
      simp only [sol, map_mul, Complex.conj_ofReal]
      simp only [F] at h2
      push_cast [-Complex.ofReal_exp] at h1 h2 ⊢
      linear_combination h1 + (Real.exp (-a * s) : ℂ) * h2 + f s t * e
  refine ⟨sol δ, fun κ hκ => ?_, fun s t => ?_⟩
  · obtain ⟨hu, -, hop⟩ := hfield δ hδ le_rfl κ hκ
    refine ⟨mem_cylinderFields hu hδ fun a ha had => ?_, hop, fun v hv hv' => ?_⟩
    · obtain ⟨-, hb, -⟩ := hfield a ha had κ hκ
      rwa [heq κ hκ _ (hsum a ha had κ hκ) (hode a ha had κ hκ)
        ((hgrow a ha had κ hκ).imp fun K h => h.2)] at hb
    · obtain ⟨δ₁, hδ₁, hvb⟩ := exists_exp_bound hv
      obtain ⟨C, hC⟩ := hvb (min δ₁ δ) (lt_min hδ₁ hδ) (min_le_left _ _)
      have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
      refine heq κ hκ (mode v) (fun s t => hasSum_series_mode (isPeriodicField_of_mem hv) s t)
        (hasDerivAt_mode_solution (isPeriodicField_of_mem hv) hf' hv')
        ⟨C, fun n s => (norm_mode_le (hC s) n).trans (mul_le_mul_of_nonneg_left
          (hexp _ (lt_min hδ₁ hδ) (min_le_right _ _) s) hC0)⟩
  · obtain ⟨M, hM⟩ := hFb δ hδ le_rfl
    have hw' : δ ≤ 1 / 2 := min_le_right _ _
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
    obtain ⟨C, hC⟩ := exists_pow_mul_norm_le hm (hF δ) hM hδ.le hw' 2 |s|
    refine continuousOn_const.mul (continuousOn_tsum (u := fun n : ℤ => C * ((1 + |(n : ℝ)|) ^ 2)⁻¹)
      (fun n => ?_) (summable_inv_one_add_sq.mul_left C) fun n κ hκ => ?_)
    · refine ((LipschitzOnWith.of_dist_le_mul (K := ⟨4 * M, by positivity⟩)
        fun κ hκ κ' hκ' => ?_).continuousOn).mul continuousOn_const
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      exact (hV δ κ hδ le_rfl hκ).norm_sub_le (hV δ κ' hδ le_rfl hκ') hκ hκ' hδ.le hw'
        (fun n => (contDiff_mode (hF δ) n).continuous) (fun n s => norm_mode_le (hM s) n) n s
    · rw [norm_mul, norm_character, mul_one, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact hC κ hκ _ (hV δ κ hδ le_rfl hκ) n s le_rfl

end GaugeAnalysis.Coupled

end
