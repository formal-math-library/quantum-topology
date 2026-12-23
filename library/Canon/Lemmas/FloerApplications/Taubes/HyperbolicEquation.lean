/-
The operator of the end at a positive hyperbolic orbit on the admitted functions of the cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicModes
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The equation `∂ₛ u + i ∂ₜ u + 2π a (s) ū = f`

Here `a` is a profile.  The modes `n` and `-n` are coupled, and after an exponential weight they
have bounded solutions with bounded sum.  Where `a` is the step the operator on the admitted
functions is onto and its kernel is the line of `(exp (∫₀ 2π a))⁻¹`, so a solution is fixed by the
real part of one value.

## Main result

* `FarFloer.Taubes.Hyperbolic.existsUnique_of_re`: the operator followed by the real part at the
  origin is bijective.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Taubes.Hyperbolic

/-- The potential `v ↦ 2π a (s) v̄`. -/
def potential (s _ : ℝ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * step s) • Complex.conjCLE.toContinuousLinearMap

theorem potential_apply (s t : ℝ) (v : ℂ) :
    potential s t v = ((2 * Real.pi * step s : ℝ) : ℂ) * conj v :=
  Complex.real_smul

/-- The coefficient `2π a` as a complex function. -/
def coefficient (s : ℝ) : ℂ := ((2 * Real.pi * step s : ℝ) : ℂ)

theorem conj_coefficient (s : ℝ) : conj (coefficient s) = coefficient s := Complex.conj_ofReal _

theorem contDiff_coefficient : ContDiff ℝ ∞ coefficient :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_step)

theorem cylinderOperator_potential (u : CylinderField) (s t : ℝ) :
    cylinderOperator potential u s t =
      timeDerivative u s t + Complex.I * circleDerivative u s t + coefficient s * conj (u s t) := by
  rw [cylinderOperator, potential_apply]
  rfl

/-! ### Modes under conjugation and multiplication -/

theorem conj_character (n : ℤ) (t : ℝ) : conj (character n t) = character (-n) t := by
  rw [character, character, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem mode_conj (f : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) :
    mode (fun s t => conj (f s t)) n s = conj (mode f (-n) s) := by
  rw [mode, mode, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_mul, conj_character, neg_neg]

theorem mode_mul_left (φ : ℝ → ℂ) (f : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) :
    mode (fun s t => φ s * f s t) n s = φ s * mode f n s := by
  rw [mode, mode, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _

theorem isPeriodicField_conj {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f) :
    IsPeriodicField fun s t => conj (f s t) :=
  ⟨Complex.conjCLE.contDiff.comp hf.smooth, fun s t => congrArg _ (hf.periodic s t)⟩

theorem isPeriodicField_mul_left {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {f : ℝ → ℝ → ℂ}
    (hf : IsPeriodicField f) : IsPeriodicField fun s t => φ s * f s t :=
  ⟨(hφ.comp contDiff_fst).mul hf.smooth, fun s t => congrArg _ (hf.periodic s t)⟩

theorem iteratedDeriv_conj (g : ℝ → ℂ) (j : ℕ) :
    iteratedDeriv j (fun s => conj (g s)) = fun s => conj (iteratedDeriv j g s) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [iteratedDeriv_succ]
    exact deriv.star

theorem iteratedDeriv_norm_conj (g : ℝ → ℂ) (j : ℕ) (s : ℝ) :
    ‖iteratedDeriv j (fun s => conj (g s)) s‖ = ‖iteratedDeriv j g s‖ := by
  rw [iteratedDeriv_conj]
  exact Complex.norm_conj _

/-! ### The bounded solution of the weighted equation -/

/-- **The weighted equation**: bounded smooth right-hand sides have bounded smooth solutions. -/
theorem exists_bounded_solution {a : ℝ → ℝ} {L : ℝ} (ha : IsProfile a L) {w M : ℝ} (hw : 0 < w)
    (hw' : w ≤ 1 / 2) {F : ℝ → ℝ → ℂ}
    (hF : IsPeriodicField F) (hM : ∀ s t, ‖F s t‖ ≤ M) :
    ∃ v : ℝ → ℝ → ℂ, IsPeriodicField v ∧ (∃ B : ℝ, ∀ s t, ‖v s t‖ ≤ B) ∧
      ∀ s t, timeDerivative v s t + Complex.I * circleDerivative v s t +
        ((2 * Real.pi * a s : ℝ) : ℂ) * conj (v s t) - (w : ℂ) * v s t = F s t := by
  set co := fun s => ((2 * Real.pi * a s : ℝ) : ℂ) with hco
  have hAd : ContDiff ℝ ∞ co := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ha.contDiff)
  have hAn : ∀ s, ‖co s‖ ≤ 2 * Real.pi := fun s => by
    rw [hco, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg Real.two_pi_pos.le (ha.mem s).1)]
    exact mul_le_of_le_one_right Real.two_pi_pos.le (ha.mem s).2
  have hAc : ∀ s, conj (co s) = co s := fun s => Complex.conj_ofReal _
  have hπ := Real.pi_gt_three
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hgc : ∀ n, Continuous (mode F n) := fun n => (contDiff_mode hF n).continuous
  have hgb : ∀ n s, ‖mode F n s‖ ≤ M := fun n s => norm_mode_le (hM s) n
  -- the mode zero
  obtain ⟨f, hf, N, hN⟩ := exists_zeroMode ha hw hw'
    (h := fun s => (Real.exp (-w * s) : ℂ) * mode F 0 s) (M := M)
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul (hgc 0)) fun s => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgb 0 s) (Real.exp_pos _).le
  -- the other modes
  have hpair := fun m : ℕ => exists_pairSolution ha (c := 2 * Real.pi * (m + 1 : ℝ)) (M := M)
    (le_mul_of_one_le_right Real.two_pi_pos.le (le_add_of_nonneg_left m.cast_nonneg)) hw.le hw'
    (g := mode F (m + 1 : ℤ)) (h := fun s => conj (mode F (-(m + 1 : ℤ)) s)) (hgc _)
    (Complex.continuous_conj.comp (hgc _)) (hgb _) fun s => (Complex.norm_conj _).trans_le (hgb _ s)
  choose U W hU hW hUW using hpair
  let V : ℤ → ℝ → ℂ
    | Int.ofNat 0 => fun s => (Real.exp (w * s) : ℂ) * f s
    | Int.ofNat (m + 1) => U m
    | Int.negSucc m => fun s => conj (W m s)
  have hneg1 : ∀ m : ℕ, -Int.negSucc m = Int.ofNat (m + 1) := fun m => rfl
  have hneg2 : ∀ m : ℕ, -Int.ofNat (m + 1) = Int.negSucc m := fun m => rfl
  have hode : ∀ n s, HasDerivAt (V n) (((2 * Real.pi * n + w : ℝ) : ℂ) * V n s -
      co s * conj (V (-n) s) + mode F n s) s
    | Int.ofNat 0, s => by
      have he : HasDerivAt (fun r : ℝ => (Real.exp (w * r) : ℂ))
          ((Real.exp (w * s) : ℂ) * w) s := by
        simpa [-Complex.ofReal_exp] using ((hasDerivAt_id s).const_mul w).exp.ofReal_comp
      refine (he.fun_mul (hf s)).congr_deriv ?_
      have e : (Real.exp (w * s) : ℂ) * (Real.exp (-w * s) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one]
      show _ = ((2 * Real.pi * ((0 : ℤ) : ℝ) + w : ℝ) : ℂ) * ((Real.exp (w * s) : ℂ) * f s) -
        co s * conj ((Real.exp (w * s) : ℂ) * f s) + mode F 0 s
      simp only [map_mul, Complex.conj_ofReal, co]
      push_cast [-Complex.ofReal_exp]
      linear_combination mode F 0 s * e
    | Int.ofNat (m + 1), s => by
      refine (hU m s).congr_deriv ?_
      show _ = _ * U m s - co s * conj (conj (W m s)) + _
      simp only [Complex.conj_conj, co]
      push_cast [Int.ofNat_eq_natCast]
      ring
    | Int.negSucc m, s => by
      refine (hW m s).star.congr_deriv ?_
      show conj _ = _ * conj (W m s) - co s * conj (U m s) + _
      simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, co,
        Int.cast_negSucc]
      push_cast [show (-(↑m + 1) : ℤ) = Int.negSucc m from rfl]
      ring
  -- bounds
  have hU6 : ∀ (m : ℕ) (C : ℝ), 0 ≤ C →
      24 * C / (2 * Real.pi * (m + 1 : ℝ)) ≤ 4 * C / (m + 1) := fun m C hC => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hC (show (0 : ℝ) ≤ m + 1 by positivity)]
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ n s, ‖V n s‖ ≤ B / (1 + |(n : ℝ)|) := by
    refine ⟨max (8 * M) N, le_max_of_le_left (by linarith), fun n s => ?_⟩
    have key : ∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ 24 * M / (2 * Real.pi * (m + 1 : ℝ)) →
        ‖z‖ ≤ max (8 * M) N / (1 + (m + 1 : ℝ)) := fun m z hz => by
      refine hz.trans ((hU6 m M hM0).trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := le_max_left (8 * M) N
      nlinarith [mul_nonneg hM0 (show (0 : ℝ) ≤ m by positivity)]
    have hg : ∀ (n : ℤ) (C : ℝ) (r : ℝ), M ≤ C →
        ‖mode F n r‖ ≤ C * Real.exp (0 * r) := fun n C r hC => by simpa using (hgb n r).trans hC
    match n with
    | Int.ofNat 0 =>
      show ‖(Real.exp (w * s) : ℂ) * f s‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hN s) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      simp
    | Int.ofNat (m + 1) =>
      have h := (hUW m s M (fun r => (hgb _ r).trans (le_mul_of_one_le_right hM0
        (Real.one_le_exp (by positivity)))) fun r =>
          ((Complex.norm_conj _).trans_le (hgb _ r)).trans
          (le_mul_of_one_le_right hM0 (Real.one_le_exp (by positivity)))).1
      refine (key m _ h).trans_eq ?_
      have e : |((Int.ofNat (m + 1) : ℤ) : ℝ)| = m + 1 := by
        push_cast [Int.ofNat_eq_natCast]
        exact abs_of_nonneg (by positivity)
      rw [e]
    | Int.negSucc m =>
      show ‖conj (W m s)‖ ≤ _
      rw [Complex.norm_conj]
      have h := (hUW m s M (fun r => (hgb _ r).trans (le_mul_of_one_le_right hM0
        (Real.one_le_exp (by positivity)))) fun r =>
          ((Complex.norm_conj _).trans_le (hgb _ r)).trans
          (le_mul_of_one_le_right hM0 (Real.one_le_exp (by positivity)))).2
      refine (key m _ h).trans_eq ?_
      rw [Int.cast_negSucc, abs_neg]
      push_cast
      rw [abs_of_nonneg (by positivity)]
  have hVM : ∀ n s, ‖V n s‖ ≤ B := fun n s => (hB n s).trans
    (div_le_self hB0 (le_add_of_nonneg_right (abs_nonneg _)))
  have hsm : ∀ n, ContDiff ℝ ∞ (V n) := fun n => contDiff_infty.2 fun k => by
    induction k generalizing n with
    | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
        (hode n s).continuousAt)
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hode n s).differentiableAt, by simp, ?_⟩
      rw [funext fun s => (hode n s).deriv]
      exact ((contDiff_const.mul (ih n)).sub ((hAd.of_le
        (by exact_mod_cast le_top)).mul (Complex.conjCLE.contDiff.comp (ih (-n))))).add
          ((contDiff_mode hF n).of_le (by exact_mod_cast le_top))
  -- rapid decay of the modes over compact intervals
  have hzero : ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
      (1 + |(n : ℝ)|) ^ k * ‖V n s‖ ≤ C := fun k R => by
    obtain ⟨L, hL⟩ := exists_mode_le hF k (R + 1)
    set K := 4 * (max L 0 + M * (2 ^ k * k.factorial * Real.exp (1 / 2)))
    refine ⟨max B K, fun n s hs => ?_⟩
    have key : ∀ (m : ℕ) (z : ℂ),
        (∀ C, (∀ (i : ℤ) (r : ℝ), |(i : ℝ)| = m + 1 → ‖mode F i r‖ ≤
          C * Real.exp (2 * Real.pi * (m + 1 : ℝ) / 8 * |r - s|)) →
          ‖z‖ ≤ 24 * C / (2 * Real.pi * (m + 1 : ℝ))) →
        (1 + (m + 1 : ℝ)) ^ k * ‖z‖ ≤ max B K := fun m z hz => by
      refine le_max_of_le_right ?_
      set P := (1 + (m + 1 : ℝ)) ^ k with hP
      have hP0 : 0 < P := by positivity
      set E := Real.exp (-(2 * Real.pi * (m + 1 : ℝ) / 8))
      set C := max L 0 / P + M * E with hC
      have hC0 : 0 ≤ C := by positivity
      have hle : ∀ (i : ℤ) (r : ℝ), |(i : ℝ)| = m + 1 → ‖mode F i r‖ ≤
          C * Real.exp (2 * Real.pi * (m + 1 : ℝ) / 8 * |r - s|) := fun i r hi => by
        rcases le_total |r - s| 1 with h | h
        · have h1 : ‖mode F i r‖ ≤ max L 0 / P := by
            rw [le_div_iff₀' hP0, hP, ← hi]
            refine (hL i r ?_).trans (le_max_left L 0)
            linarith [abs_sub_abs_le_abs_sub r s]
          exact (h1.trans (le_add_of_nonneg_right (by positivity))).trans
            (le_mul_of_one_le_right hC0 (Real.one_le_exp (by positivity)))
        · refine (hgb i r).trans ?_
          rw [hC, add_mul, mul_assoc M, ← Real.exp_add]
          refine le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hM0
            (Real.one_le_exp ?_))
          have h8 : 0 ≤ 2 * Real.pi * (m + 1 : ℝ) / 8 := by positivity
          nlinarith
      have hPE : P * E ≤ 2 ^ k * k.factorial * Real.exp (1 / 2) := by
        have h1 := Real.pow_div_factorial_le_exp (x := (1 + (m + 1 : ℝ)) / 2) (by positivity) k
        rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
        refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
        calc Real.exp ((1 + (m + 1 : ℝ)) / 2) * k.factorial * 2 ^ k * E
            = 2 ^ k * k.factorial * (Real.exp ((1 + (m + 1 : ℝ)) / 2) * E) := by ring
          _ ≤ 2 ^ k * k.factorial * Real.exp (1 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
      calc P * ‖z‖ ≤ P * (4 * C / (m + 1)) :=
            mul_le_mul_of_nonneg_left ((hz C hle).trans (hU6 m C hC0)) hP0.le
        _ ≤ P * (4 * C) := mul_le_mul_of_nonneg_left (div_le_self (by positivity)
            (le_add_of_nonneg_left m.cast_nonneg)) hP0.le
        _ = 4 * (max L 0 + M * (P * E)) := by rw [hC]; field_simp
        _ ≤ K := mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPE hM0)) (by norm_num)
    match n with
    | Int.ofNat 0 =>
      refine le_max_of_le_left ?_
      simpa using hVM 0 s
    | Int.ofNat (m + 1) =>
      have e : |((Int.ofNat (m + 1) : ℤ) : ℝ)| = m + 1 := by
        push_cast [Int.ofNat_eq_natCast]
        exact abs_of_nonneg (by positivity)
      rw [e]
      refine key m (U m s) fun C hC => (hUW m s C (fun r => hC _ r ?_) fun r =>
        (Complex.norm_conj _).trans_le (hC _ r ?_)).1
      all_goals
        simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one, abs_neg]
        exact abs_of_nonneg (by positivity)
    | Int.negSucc m =>
      show _ * ‖conj (W m s)‖ ≤ _
      rw [Complex.norm_conj, Int.cast_negSucc, abs_neg, Nat.cast_add_one,
        abs_of_nonneg (by positivity)]
      refine key m (W m s) fun C hC => (hUW m s C (fun r => hC _ r ?_) fun r =>
        (Complex.norm_conj _).trans_le (hC _ r ?_)).2
      all_goals
        simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one, abs_neg]
        exact abs_of_nonneg (by positivity)
  have hiter : ∀ j : ℕ, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ,
      ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
        (1 + |(n : ℝ)|) ^ k * ‖iteratedDeriv j (fun r => φ r * V n r) s‖ ≤ C := by
    intro j
    induction j with
    | zero =>
      intro φ hφ k R
      obtain ⟨C, hC⟩ := hzero k R
      obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
        hφ.continuous.continuousOn
      refine ⟨A * C, fun n s hs => ?_⟩
      rw [iteratedDeriv_zero, norm_mul, mul_left_comm]
      exact mul_le_mul (hA s (abs_le.1 hs)) (hC n s hs) (by positivity)
        ((norm_nonneg _).trans (hA s (abs_le.1 hs)))
    | succ j ih =>
      intro φ hφ k R
      have hφ' : ContDiff ℝ ∞ (fun r => deriv φ r + (w : ℂ) * φ r) :=
        (contDiff_infty_iff_deriv.1 hφ).2.add (contDiff_const.mul hφ)
      have hψ : ContDiff ℝ ∞ (fun r => co r * conj (φ r)) :=
        hAd.mul (Complex.conjCLE.contDiff.comp hφ)
      obtain ⟨A, hA⟩ := ih _ hφ' k R
      obtain ⟨C, hC⟩ := ih φ hφ (k + 1) R
      obtain ⟨C', hC'⟩ := ih _ hψ k R
      obtain ⟨E, hE⟩ := exists_iteratedDeriv_mode_le (isPeriodicField_mul_left hφ hF) j k R
      refine ⟨A + 2 * Real.pi * C + C' + E, fun n s hs => ?_⟩
      have hd : deriv (fun r => φ r * V n r) = fun r =>
          (deriv φ r + (w : ℂ) * φ r) * V n r + ((2 * Real.pi * n : ℝ) : ℂ) * (φ r * V n r) -
            conj (co r * conj (φ r) * V (-n) r) +
            mode (fun s t => φ s * F s t) n r := funext fun r => by
        rw [((hφ.differentiable (by simp) r).hasDerivAt.fun_mul (hode n r)).deriv, mode_mul_left,
          map_mul, map_mul, Complex.conj_conj, hAc]
        push_cast
        ring
      have c1 : ContDiff ℝ ∞ fun r => (deriv φ r + (w : ℂ) * φ r) * V n r := hφ'.mul (hsm n)
      have c2 : ContDiff ℝ ∞ fun r => φ r * V n r := hφ.mul (hsm n)
      have c3 : ContDiff ℝ ∞ fun r => conj (co r * conj (φ r) * V (-n) r) :=
        Complex.conjCLE.contDiff.comp (hψ.mul (hsm (-n)))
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
      have h3 := hC' (-n) s hs
      rw [Int.cast_neg, abs_neg, ← iteratedDeriv_norm_conj] at h3
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) hn).trans ?_
      rw [mul_add, mul_add, mul_add]
      exact add_le_add (add_le_add (add_le_add (hA n s hs) h2) h3) (hE n s hs)
  have hrapid : IsRapid V :=
    ⟨hsm, fun j k R => by simpa using hiter j (fun _ => 1) contDiff_const k R⟩
  refine ⟨series V, hrapid.isPeriodicField_series, ?_, fun s t => ?_⟩
  · -- the modes are responses, so their sum is bounded
    have hnw : ∀ n : ℤ, -w ≠ 2 * Real.pi * n := fun n h => by
      rcases le_total 0 n with h0 | h0
      · have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
        nlinarith
      · rcases h0.lt_or_eq with h1 | h1
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith
        · rw [h1, Int.cast_zero, mul_zero] at h
          linarith
    obtain ⟨ε, hε, hgap⟩ := exists_gap hnw
    obtain ⟨K, hK⟩ := exists_sum_exponent_le hnw
    let G : ℤ → ℝ → ℂ := fun n r => mode F n r - co r * conj (V (-n) r)
    have hGc : ∀ n, Continuous (G n) := fun n => (hgc n).sub
      (hAd.continuous.mul (Complex.continuous_conj.comp (hsm (-n)).continuous))
    have hres : ∀ n, V n = response (modeExponent (-w) n) (G n) := fun n =>
      eq_response_of_bounded (abs_pos.1 (hε.trans_le (hgap n))) (hGc n)
        (fun r => (norm_sub_le _ _).trans (add_le_add (hgb n r) ((norm_mul_le _ _).trans
          (mul_le_mul (hAn r) ((Complex.norm_conj _).trans_le (hVM (-n) r))
            (norm_nonneg _) Real.two_pi_pos.le))))
        (fun r => (hode n r).congr_deriv (by simp only [G, modeExponent, sub_neg_eq_add]; ring))
        (hVM n)
    set S := ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹
    have hS : 0 ≤ S := tsum_nonneg fun n => by positivity
    set Q := Real.sqrt (2 * M ^ 2 + 2 * (2 * Real.pi) ^ 2 * (B ^ 2 * S))
    refine ⟨K * Real.Gamma (3 / 2) + Q ^ 2 * ((1 / ε) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)),
      fun s t => ?_⟩
    refine le_of_tendsto ((hrapid.hasSum_series s t).norm) (Eventually.of_forall fun T => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_character, mul_one]
    rw [Finset.sum_congr rfl fun n _ => congrArg norm (congrFun (hres n) s)]
    refine sum_norm_response_le hε (fun n _ => hgap n) (fun n _ => hGc n) (fun r => ?_) (hK T) s
    rw [Real.sq_sqrt (by positivity)]
    have hG2 : ∀ n : ℤ, ‖G n r‖ ^ 2 ≤ 2 * ‖mode F n r‖ ^ 2 +
        2 * (2 * Real.pi) ^ 2 * (B ^ 2 * ((1 + |(n : ℝ)|) ^ 2)⁻¹) := fun n => by
      have h1 : ‖co r * conj (V (-n) r)‖ ≤ 2 * Real.pi * (B / (1 + |(n : ℝ)|)) := by
        rw [norm_mul, Complex.norm_conj]
        refine mul_le_mul (hAn r) ?_ (norm_nonneg _) Real.two_pi_pos.le
        simpa using hB (-n) r
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add le_rfl h1)) 2).trans ((add_sq_le).trans_eq ?_)
      field_simp
    refine (Finset.sum_le_sum fun n _ => hG2 n).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    · exact sum_sq_mode_le hF (hM r) T
    · exact summable_inv_one_add_sq.sum_le_tsum T fun n _ => by positivity
  · rw [hrapid.timeDerivative_series, hrapid.circleDerivative_series]
    have hconj : HasSum (fun n => conj (V (-n) s) * character n t) (conj (series V s t)) := by
      have h := (Complex.hasSum_conj'.2 (hrapid.hasSum_series s t))
      refine ((Equiv.neg ℤ).hasSum_iff.2 h).congr_fun fun n => ?_
      simp [conj_character]
    have h := (((hrapid.deriv.hasSum_series s t).add
      ((hrapid.times.hasSum_series s t).mul_left Complex.I)).add
        (hconj.mul_left (co s))).sub ((hrapid.hasSum_series s t).mul_left (w : ℂ))
    refine h.unique ((hasSum_series_mode hF s t).congr_fun fun n => ?_)
    rw [(hode n s).deriv]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * n * V n s * character n t) * Complex.I_mul_I

/-! ### The kernel and bijectivity -/

theorem factor_step_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    factor step s = Real.exp (2 * Real.pi * s) := by
  rw [factor, intervalIntegral.integral_congr (g := fun _ => 2 * Real.pi) fun x hx => by
    rw [uIcc_of_le hs] at hx
    simp [step_of_nonneg hx.1]]
  simp
  ring

/-- The solution `(exp (∫₀ 2π a))⁻¹` of the homogeneous equation. -/
def kernelField : CylinderField := fun s _ => ((factor step s)⁻¹ : ℝ)

theorem hasDerivAt_kernel (s : ℝ) :
    HasDerivAt (fun r => ((factor step r)⁻¹ : ℝ) : ℝ → ℂ)
      (-(coefficient s) * ((factor step s)⁻¹ : ℝ)) s := by
  refine ((isProfile_step.hasDerivAt_factor s).inv
    (factor_pos step s).ne').ofReal_comp.congr_deriv ?_
  have := (factor_pos step s).ne'
  rw [coefficient, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_inj]
  field_simp

theorem kernelField_le {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 2 * Real.pi) (s t : ℝ) :
    ‖kernelField s t‖ ≤ Real.exp (2 * Real.pi) * Real.exp (-w * s) := by
  rw [kernelField, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (factor_pos step s)).le]
  rcases le_total 0 s with hs | hs
  · rw [factor_step_of_nonneg hs, ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.two_pi_pos])
  · have h := (isProfile_step.factor_mem s).1
    rw [max_eq_right hs, mul_zero, Real.exp_zero, mul_one] at h
    refine ((inv_le_iff_one_le_mul₀ (factor_pos step s)).2 h).trans ?_
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by nlinarith))

theorem isPeriodicField_kernel : IsPeriodicField kernelField :=
  ⟨Complex.ofRealCLM.contDiff.comp ((isProfile_step.contDiff_factor.comp contDiff_fst).inv fun q =>
    (factor_pos step q.1).ne'), fun _ _ => rfl⟩

theorem kernelField_mem : kernelField ∈ cylinderFields :=
  mem_cylinderFields isPeriodicField_kernel zero_lt_one fun _ ha ha' =>
    ⟨_, kernelField_le ha.le (by linarith [Real.two_le_pi])⟩

theorem operator_kernel (s t : ℝ) :
    timeDerivative kernelField s t + Complex.I * circleDerivative kernelField s t +
      coefficient s * conj (kernelField s t) = 0 := by
  have e1 : timeDerivative kernelField s t = _ := (hasDerivAt_kernel s).deriv
  have e2 : circleDerivative kernelField s t = 0 := deriv_const _ _
  rw [e1, e2, kernelField, Complex.conj_ofReal]
  ring

/-- The operator is linear on smooth functions. -/
theorem operator_add {u v : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) (hv : IsPeriodicField v)
    (r : ℝ) (s t : ℝ) :
    timeDerivative (fun s t => u s t + (r : ℂ) * v s t) s t +
        Complex.I * circleDerivative (fun s t => u s t + (r : ℂ) * v s t) s t +
        coefficient s * conj (u s t + (r : ℂ) * v s t) =
      (timeDerivative u s t + Complex.I * circleDerivative u s t + coefficient s * conj (u s t)) +
        (r : ℂ) * (timeDerivative v s t + Complex.I * circleDerivative v s t +
          coefficient s * conj (v s t)) := by
  have e1 : timeDerivative (fun s t => u s t + (r : ℂ) * v s t) s t =
      timeDerivative u s t + (r : ℂ) * timeDerivative v s t :=
    ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt.fun_add
      ((hv.hasDerivAt_fst s t).differentiableAt.hasDerivAt.const_mul _)).deriv
  have e2 : circleDerivative (fun s t => u s t + (r : ℂ) * v s t) s t =
      circleDerivative u s t + (r : ℂ) * circleDerivative v s t :=
    ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.fun_add
      ((hv.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_mul _)).deriv
  rw [e1, e2, map_add, map_mul, Complex.conj_ofReal]
  ring

/-- **The kernel**: a solution of the homogeneous equation that grows at most like `exp |s|` is
the multiple of the kernel field with its real part at the origin. -/
theorem eq_kernel {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u)
    (h : ∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t +
      coefficient s * conj (u s t) = 0)
    {C : ℝ} (hC : ∀ s t, ‖u s t‖ ≤ C * Real.exp |s|) :
    u = fun s t => ((u 0 0).re : ℂ) * kernelField s t := by
  have hπ := Real.pi_gt_three
  have hode : ∀ n s, HasDerivAt (mode u n)
      (((2 * Real.pi * n : ℝ) : ℂ) * mode u n s - coefficient s * conj (mode u (-n) s)) s := by
    intro n s
    refine (hasDerivAt_mode hu n s).congr_deriv ?_
    have hg := isPeriodicField_mul_left contDiff_coefficient (isPeriodicField_conj hu)
    have hi : ∀ g : ℝ → ℝ → ℂ, IsPeriodicField g →
        IntervalIntegrable (fun t => character (-n) t * g s t) volume 0 1 := fun g hg =>
      ((continuous_character _).mul (hg.continuous_right s)).intervalIntegrable _ _
    have h1 : mode (timeDerivative u) n s = -Complex.I * mode (circleDerivative u) n s -
        mode (fun s t => coefficient s * conj (u s t)) n s := by
      simp only [mode]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hi _ hu.circleDerivative).const_mul _) (hi _ hg)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      linear_combination character (-n) t * h s t
    rw [h1, mode_circleDerivative hu, mode_mul_left _ (fun s t => conj (u s t)), mode_conj]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * n * mode u n s)) * Complex.I_mul_I
  have hmb : ∀ n s, ‖mode u n s‖ ≤ C * Real.exp |s| := fun n s => norm_mode_le (hC s) n
  have hpos : ∀ n : ℤ, 1 ≤ n → mode u n = 0 ∧ mode u (-n) = 0 := fun n hn => by
    have hc : 2 * Real.pi ≤ 2 * Real.pi * (n : ℝ) :=
      le_mul_of_one_le_right Real.two_pi_pos.le (by exact_mod_cast hn)
    have hv : ∀ s, HasDerivAt (fun s => conj (mode u (-n) s))
        (-((2 * Real.pi * n : ℝ) : ℂ) * conj (mode u (-n) s) -
          coefficient s * mode u n s) s := fun s => by
      refine (hode (-n) s).star.congr_deriv ?_
      show conj _ = _
      simp only [map_sub, map_mul, Complex.conj_ofReal, conj_coefficient, Complex.conj_conj,
        neg_neg, Int.cast_neg]
      push_cast
      ring
    obtain ⟨h1, h2⟩ := eq_zero_of_pair hc (u := mode u n) (v := fun s => conj (mode u (-n) s))
      (K := C) (fun s => hode n s) hv (hmb n)
      fun s => (Complex.norm_conj _).trans_le (hmb _ s)
    exact ⟨h1, funext fun s => by simpa using congrFun h2 s⟩
  -- the mode zero
  set z := mode u 0 with hz
  have hz' : ∀ s, HasDerivAt z (-(coefficient s) * conj (z s)) s := fun s => by
    simpa using hode 0 s
  have hconst : ∀ s, (z s).re * factor step s = (z 0).re ∧ (z s).im / factor step s = (z 0).im := by
    have hd : ∀ r, HasDerivAt (fun r => (z r).re * factor step r) 0 r ∧
        HasDerivAt (fun r => (z r).im / factor step r) 0 r := fun r => by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hz' r)
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hz' r)
      have hne := (factor_pos step r).ne'
      constructor
      · refine (h1.fun_mul (isProfile_step.hasDerivAt_factor r)).congr_deriv ?_
        simp [coefficient]
        ring
      · refine (h2.fun_div (isProfile_step.hasDerivAt_factor r) hne).congr_deriv ?_
        simp [coefficient]
        exact Or.inl (by ring)
    intro s
    refine ⟨?_, ?_⟩
    · simpa [factor_zero step] using is_const_of_deriv_eq_zero
        (fun r => (hd r).1.differentiableAt) (fun r => (hd r).1.deriv) s 0
    · simpa [factor_zero step] using is_const_of_deriv_eq_zero
        (fun r => (hd r).2.differentiableAt) (fun r => (hd r).2.deriv) s 0
  have him : (z 0).im = 0 := by
    refine abs_nonpos_iff.1 (ge_of_tendsto (f := fun x => C * Real.exp (-(2 * Real.pi - 1) * x))
      ?_ (eventually_atTop.2 ⟨(0 : ℝ), fun x hx => ?_⟩))
    · have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
        (show (0 : ℝ) < 2 * Real.pi - 1 by linarith))).const_mul C
      rw [mul_zero] at hl
      exact hl.congr fun x => by simp only [Function.comp_apply, id, neg_mul]
    · rw [← (hconst x).2, abs_div, abs_of_pos (factor_pos step x), div_le_iff₀ (factor_pos step x),
        factor_step_of_nonneg hx, mul_assoc, ← Real.exp_add]
      refine ((Complex.abs_im_le_norm _).trans (hmb 0 x)).trans_eq ?_
      rw [abs_of_nonneg hx]
      ring_nf
  have hzs : ∀ s t, u s t = z s := fun s t => by
    refine (hasSum_series_mode hu s t).unique ?_
    convert hasSum_single (f := fun n => mode u n s * character n t) 0 fun n hn => ?_ using 1
    · simp [hz, character]
    · rcases lt_or_gt_of_ne hn with h0 | h0
      · have := congrFun (hpos (-n) (by omega)).2 s
        simp_all
      · have := congrFun (hpos n h0).1 s
        simp_all
  funext s t
  rw [hzs s t, hzs 0 0]
  have hne := (factor_pos step s).ne'
  apply Complex.ext
  · simp [kernelField]
    rw [← (hconst s).1]
    field_simp
  · have := (hconst s).2
    rw [him, div_eq_zero_iff] at this
    simpa [kernelField, hne] using this

/-- **Bijectivity**: the operator followed by the real part at the origin is bijective on the
admitted functions. -/
theorem existsUnique_of_re {f : CylinderField} (hf : f ∈ cylinderFields) (y : ℝ) :
    ∃! u, u ∈ cylinderFields ∧ cylinderOperator potential u = f ∧ (u 0 0).re = y := by
  obtain ⟨δ₀, hδ₀, hbd⟩ := exists_exp_bound hf
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsol : ∀ w, 0 < w → w ≤ δ → ∃ u : ℝ → ℝ → ℂ, IsPeriodicField u ∧
      (∃ C : ℝ, ∀ s t, ‖u s t‖ ≤ C * Real.exp (-w * s)) ∧ (u 0 0).re = y ∧
      ∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t +
        coefficient s * conj (u s t) = f s t := fun w hw hwd => by
    obtain ⟨C, hC⟩ := hbd w hw (hwd.trans (min_le_left _ _))
    have hg := (operator_exp_mul (isPeriodicField_of_mem hf) w 0 0 0).1
    have hg' : ∀ s t, ‖(Real.exp (w * s) : ℂ) * f s t‖ ≤ C := fun s t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hC s t) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    obtain ⟨v, hv, ⟨B, hB⟩, hv'⟩ :=
      exists_bounded_solution isProfile_step hw (hwd.trans (min_le_right _ _)) hg hg'
    have hx := fun s t => operator_exp_mul hv (-w) 0 s t
    let u₀ : ℝ → ℝ → ℂ := fun s t => (Real.exp (-w * s) : ℂ) * v s t
    refine ⟨fun s t => u₀ s t + ((y - (u₀ 0 0).re : ℝ) : ℂ) * kernelField s t, ?_,
      ⟨B + |y - (u₀ 0 0).re| * Real.exp (2 * Real.pi), fun s t => ?_⟩, ?_, fun s t => ?_⟩
    · exact ⟨(hx 0 0).1.smooth.add ((contDiff_const).mul isPeriodicField_kernel.smooth),
        fun s t => congrArg₂ (fun a b => a + _ * b) ((hx 0 0).1.periodic s t)
          (isPeriodicField_kernel.periodic s t)⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, add_mul, mul_assoc,
        mul_comm (Real.exp (-w * s))]
      exact add_le_add (mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left (kernelField_le hw.le
          (by linarith [min_le_right δ₀ (1 / 2), Real.two_le_pi]) s t) (abs_nonneg _))
    · simp [kernelField, factor_zero step]
    · rw [operator_add (hx 0 0).1 isPeriodicField_kernel, operator_kernel, mul_zero, add_zero]
      have h := (hx s t).2
      have e : (Real.exp (-w * s) : ℂ) * (Real.exp (w * s) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one]
      simp only [map_mul, Complex.conj_ofReal, coefficient] at h ⊢
      push_cast [-Complex.ofReal_exp] at h
      have h2 := hv' s t
      push_cast [-Complex.ofReal_exp] at h2 ⊢
      linear_combination h + (Real.exp (-w * s) : ℂ) * h2 + f s t * e
  have huniq : ∀ u v : ℝ → ℝ → ℂ, IsPeriodicField u → IsPeriodicField v →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      (∃ A : ℝ, ∀ s t, ‖u s t‖ ≤ A * Real.exp (-a * s)) →
      (∃ B : ℝ, ∀ s t, ‖v s t‖ ≤ B * Real.exp (-b * s)) → (u 0 0).re = (v 0 0).re →
      (∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t +
          coefficient s * conj (u s t) =
        timeDerivative v s t + Complex.I * circleDerivative v s t +
          coefficient s * conj (v s t)) → u = v := by
    rintro u v hu hv a b ha ha1 hb hb1 ⟨A, hA⟩ ⟨B, hB⟩ hre h
    have hw : IsPeriodicField fun s t => u s t + ((-1 : ℝ) : ℂ) * v s t :=
      ⟨hu.smooth.add (contDiff_const.mul hv.smooth), fun s t => by
        simp only [hu.periodic s t, hv.periodic s t]⟩
    have key := eq_kernel hw
      (fun s t => by rw [operator_add hu hv, h]; push_cast; ring)
      (C := max A 0 + max B 0) fun s t => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, norm_neg, norm_one, one_mul, add_mul]
        have hexp : ∀ {a : ℝ}, 0 ≤ a → a ≤ 1 → Real.exp (-a * s) ≤ Real.exp |s| := fun ha ha1 =>
          Real.exp_le_exp.2 (by nlinarith [neg_abs_le s, abs_nonneg s, le_abs_self s])
        exact add_le_add ((hA s t).trans (mul_le_mul (le_max_left _ _) (hexp ha ha1)
            (Real.exp_pos _).le (le_max_right _ _)))
          ((hB s t).trans (mul_le_mul (le_max_left _ _) (hexp hb hb1)
            (Real.exp_pos _).le (le_max_right _ _)))
    funext s t
    have h1 := congrFun (congrFun key s) t
    simp [hre] at h1
    linear_combination h1
  have hle : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨u, hu, hub, hu0, hu'⟩ := hsol δ hδ le_rfl
  have hmem : u ∈ cylinderFields := mem_cylinderFields hu hδ fun a ha had => by
    obtain ⟨v, hv, hvb, hv0, hv'⟩ := hsol a ha had
    have h := huniq u v hu hv δ a hδ.le hle ha.le (had.trans hle) hub hvb (hu0.trans hv0.symm)
      fun s t => by rw [hu', hv']
    rwa [h]
  refine ⟨u, ⟨hmem, funext₂ fun s t => (cylinderOperator_potential u s t).trans (hu' s t), hu0⟩,
    fun v hv => ?_⟩
  obtain ⟨δ₁, hδ₁, hvb⟩ := exists_exp_bound hv.1
  refine huniq v u (isPeriodicField_of_mem hv.1) hu (min δ₁ δ) δ (le_min hδ₁.le hδ.le)
    ((min_le_right _ _).trans hle) hδ.le hle (hvb _ (lt_min hδ₁ hδ) (min_le_left _ _)) hub
    (hv.2.2.trans hu0.symm) fun s t => ?_
  rw [hu', ← cylinderOperator_potential, hv.2.1]

end FarFloer.Taubes.Hyperbolic

end
