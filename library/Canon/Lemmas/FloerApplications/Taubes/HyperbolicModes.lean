/-
The modes of the end equation of a positive hyperbolic orbit.
-/
import Canon.Lemmas.FloerApplications.Taubes.CoupledResponse
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Modes of `∂ₛ f + i ∂ₜ f + 2π a (s) f̄`

Here `a` is a profile: smooth, with values in `[0, 1]` and with integral from zero within a bound
`L` of the positive part of the time; the step increases from `0` before time `-1` to `1` after
time `0`.  The modes `n` and `-n` are
coupled by `u' = (c + w) u - 2π a v + g`, `v' = (w - c) v - 2π a u + h` with `c = 2π n`, where `w`
is a weight.  About the midpoint `a = 1/2` the pair is diagonal in an orthogonal frame with the
exponents `w ± √(c² + π²)`, which leaves a coupling of size at most `3π/2`.  The mode zero has the
solutions given by the integrating factor `exp (∫₀ 2π a)`.

## Main results

* `FarFloer.Taubes.Hyperbolic.exists_pairSolution`: the coupled modes.
* `FarFloer.Taubes.Hyperbolic.exists_zeroMode`: the mode zero.
* `FarFloer.Taubes.Hyperbolic.eq_zero_of_pair`: uniqueness of the coupled modes.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Taubes.Hyperbolic

/-- The profile of the switch: zero before `-1`, one after `0`. -/
def step (s : ℝ) : ℝ := 1 - Real.smoothTransition (-s)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_neg)

theorem step_mem (s : ℝ) : 0 ≤ step s ∧ step s ≤ 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem step_of_nonneg {s : ℝ} (hs : 0 ≤ s) : step s = 1 := by
  rw [step, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs), sub_zero]

theorem step_of_le {s : ℝ} (hs : s ≤ -1) : step s = 0 := by
  rw [step, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- A switch between `0` at minus infinity and `1` at plus infinity, within `L` of the jump at
zero. -/
structure IsProfile (a : ℝ → ℝ) (L : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ a
  mem : ∀ s, 0 ≤ a s ∧ a s ≤ 1
  abs_integral_sub_le : ∀ s, |(∫ x in (0 : ℝ)..s, a x) - max s 0| ≤ L

theorem isProfile_step : IsProfile step 1 := by
  refine ⟨contDiff_step, step_mem, fun s => ?_⟩
  have hc := contDiff_step.continuous
  rcases le_total 0 s with hs | hs
  · rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => by
      rw [uIcc_of_le hs] at hx
      exact step_of_nonneg hx.1]
    simp [hs]
  · rw [max_eq_right hs, sub_zero, intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hs fun x _ => (step_mem x).1)]
    rcases le_total (-1) s with h | h
    · refine (intervalIntegral.integral_mono_on hs (hc.intervalIntegrable _ _)
        (intervalIntegrable_const (c := 1)) fun x _ => (step_mem x).2).trans ?_
      simp
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := -1)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_congr (a := s) (g := fun _ => (0 : ℝ)) fun x hx => by
          rw [uIcc_of_le h] at hx
          exact step_of_le hx.2]
      rw [intervalIntegral.integral_zero, zero_add]
      exact (intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable (-1) 0)
        (intervalIntegrable_const (c := 1)) fun x _ => (step_mem x).2).trans_eq (by simp)

/-! ### The coupled modes -/

/-- **The coupled modes**: for bounded right-hand sides there is a bounded solution, bounded at
`s₀` by the size of these near `s₀` divided by the exponent. -/
theorem exists_pairSolution {a : ℝ → ℝ} {L : ℝ} (ha : IsProfile a L) {c w M : ℝ}
    (hc : 2 * Real.pi ≤ c) (hw : 0 ≤ w) (hw' : w ≤ 1 / 2)
    {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h) (hgM : ∀ s, ‖g s‖ ≤ M)
    (hhM : ∀ s, ‖h s‖ ≤ M) :
    ∃ u v : ℝ → ℂ,
      (∀ s, HasDerivAt u (((c + w : ℝ) : ℂ) * u s -
        ((2 * Real.pi * a s : ℝ) : ℂ) * v s + g s) s) ∧
      (∀ s, HasDerivAt v (((w - c : ℝ) : ℂ) * v s -
        ((2 * Real.pi * a s : ℝ) : ℂ) * u s + h s) s) ∧
      ∀ s₀ C, (∀ r, ‖g r‖ ≤ C * Real.exp (c / 8 * |r - s₀|)) →
        (∀ r, ‖h r‖ ≤ C * Real.exp (c / 8 * |r - s₀|)) →
          ‖u s₀‖ ≤ 24 * C / c ∧ ‖v s₀‖ ≤ 24 * C / c := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have hπ'' := Real.pi_gt_d2
  set μ := Real.sqrt (c ^ 2 + Real.pi ^ 2) with hμdef
  have hμ2 : μ ^ 2 = c ^ 2 + Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hμc : c ≤ μ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hμ7 : 7 ≤ μ := Real.le_sqrt_of_sq_le (by
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2 * Real.pi) hc 2,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) hπ''.le 2])
  set N := Real.sqrt ((c + μ) ^ 2 + Real.pi ^ 2) with hNdef
  have hN2 : N ^ 2 = (c + μ) ^ 2 + Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  set x := (c + μ) / N with hxdef
  set y := -Real.pi / N with hydef
  have hxN : x * N = c + μ := div_mul_cancel₀ _ hN.ne'
  have hyN : y * N = -Real.pi := div_mul_cancel₀ _ hN.ne'
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    rw [hxdef, hydef]; field_simp; linarith
  have hd2 : (c * x - Real.pi * y) = μ * x := by
    rw [hxdef, hydef]; field_simp; linear_combination -hμ2
  have hd3 : (-Real.pi * x - c * y) = μ * y := by
    rw [hxdef, hydef]; field_simp; ring
  have hsum : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → |p| + |q| ≤ 3 / 2 := fun p q hpq => by
    have h1 : (|p| + |q|) ^ 2 ≤ (3 / 2) ^ 2 := by
      linarith [add_sq (|p|) (|q|), two_mul_le_add_sq (|p|) (|q|), sq_abs p, sq_abs q]
    exact (abs_le_of_sq_le_sq' h1 (by norm_num)).2
  set k := 2 * x * y
  set l := y ^ 2 - x ^ 2
  have hkl : |k| + |l| ≤ 3 / 2 := by
    have : k ^ 2 + l ^ 2 = 1 := by linear_combination (x ^ 2 + y ^ 2 + 1) * hxy
    exact hsum k l this
  have hxy' : |x| + |y| ≤ 3 / 2 := hsum x y hxy
  let δ : ℝ → ℝ := fun s => Real.pi - 2 * Real.pi * a s
  have hδ : ∀ s, |δ s| ≤ Real.pi := fun s => abs_le.2
    ⟨by simp only [δ]; linarith [mul_le_of_le_one_right Real.two_pi_pos.le (ha.mem s).2],
      by simp only [δ]; linarith [mul_nonneg Real.two_pi_pos.le (ha.mem s).1]⟩
  let B : ℝ → ℂ × ℂ → ℂ × ℂ := fun s z =>
    ((δ s : ℂ) * ((k : ℂ) * z.1 + (l : ℂ) * z.2), (δ s : ℂ) * ((l : ℂ) * z.1 - (k : ℂ) * z.2))
  have hcomb : ∀ (p q : ℝ) (u v : ℂ) (b : ℝ), |p| + |q| ≤ 3 / 2 → ‖u‖ ≤ b → ‖v‖ ≤ b →
      ‖(p : ℂ) * u + (q : ℂ) * v‖ ≤ 3 / 2 * b := fun p q u v b hpq hu hv => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |p| * ‖u‖ + |q| * ‖v‖ ≤ |p| * b + |q| * b := by gcongr
      _ = (|p| + |q|) * b := by ring
      _ ≤ 3 / 2 * b := mul_le_mul_of_nonneg_right hpq ((norm_nonneg _).trans hu)
  have hBn : ∀ s z, ‖B s z‖ ≤ 3 * Real.pi / 2 * ‖z‖ := fun s z => by
    have h1 := hcomb k l z.1 z.2 ‖z‖ hkl (norm_fst_le z) (norm_snd_le z)
    have h2 := hcomb l (-k) z.1 z.2 ‖z‖ (by rw [abs_neg]; linarith) (norm_fst_le z) (norm_snd_le z)
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
    refine max_le ?_ ?_
    all_goals
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hδ s) (by assumption) (norm_nonneg _) Real.pi_pos.le).trans_eq ?_
      ring
  let G : ℝ → ℂ × ℂ := fun s =>
    ((x : ℂ) * g s + (y : ℂ) * h s, (y : ℂ) * g s + ((-x : ℝ) : ℂ) * h s)
  have hGb : ∀ {b : ℝ} {s : ℝ}, ‖g s‖ ≤ b → ‖h s‖ ≤ b → ‖G s‖ ≤ 3 / 2 * b := fun hgs hhs =>
    max_le (hcomb _ _ _ _ _ hxy' hgs hhs)
      (hcomb _ _ _ _ _ (by rw [abs_neg]; linarith) hgs hhs)
  have hGc : Continuous G := by fun_prop
  have hBc : Continuous fun q : ℝ × (ℂ × ℂ) => B q.1 q.2 := by
    have hs : Continuous a := ha.contDiff.continuous
    fun_prop
  have he₁ : μ - 1 / 2 ≤ |μ + w| := (by linarith : μ - 1 / 2 ≤ μ + w).trans (le_abs_self _)
  have he₂ : μ - 1 / 2 ≤ |w - μ| := (by linarith : μ - 1 / 2 ≤ -(w - μ)).trans (neg_le_abs _)
  obtain ⟨z, hzc, ⟨Nz, hNz⟩, hz⟩ := exists_isCoupledSolution (B := B) (G := G) he₁ he₂
    (by positivity : 0 ≤ 3 * Real.pi / 2) (by linarith) hBc
    (fun s v u => by simp only [B, Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]; ring_nf)
    hBn hGc fun s => hGb (hgM s) (hhM s)
  let u : ℝ → ℂ := fun s => (x : ℂ) * (z s).1 + (y : ℂ) * (z s).2
  let v : ℝ → ℂ := fun s => (y : ℂ) * (z s).1 + ((-x : ℝ) : ℂ) * (z s).2
  have cxy : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
  have cd2 : (c : ℂ) * x - (Real.pi : ℂ) * y = μ * x := by exact_mod_cast hd2
  have cd3 : -(Real.pi : ℂ) * x - (c : ℂ) * y = μ * y := by exact_mod_cast hd3
  refine ⟨u, v, fun s => ?_, fun s => ?_, fun s₀ C hgC hhC => ?_⟩
  · refine (((hz s).1.const_mul (x : ℂ)).add ((hz s).2.const_mul (y : ℂ))).congr_deriv ?_
    simp only [u, v, B, G, δ, k, l]
    push_cast
    linear_combination (-(z s).1) * cd2 + (z s).2 * cd3 +
      ((Real.pi : ℂ) - 2 * Real.pi * a s) * ((y : ℂ) * (z s).1 - (x : ℂ) * (z s).2) * cxy +
      g s * cxy
  · refine (((hz s).1.const_mul (y : ℂ)).add ((hz s).2.const_mul ((-x : ℝ) : ℂ))).congr_deriv ?_
    simp only [u, v, B, G, δ, k, l]
    push_cast
    linear_combination (-(z s).1) * cd3 + (-(z s).2) * cd2 +
      ((Real.pi : ℂ) - 2 * Real.pi * a s) * ((x : ℂ) * (z s).1 + (y : ℂ) * (z s).2) * cxy +
      h s * cxy
  · have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgC s₀)
    have h1 := hz.norm_le he₁ he₂ hBc hBn (by positivity) (θ := c / 8) (by linarith)
      (by linarith) hGc (fun s => hGb (hgM s) (hhM s)) hNz (C := 3 / 2 * C) (s₀ := s₀)
      (fun r => (hGb (hgC r) (hhC r)).trans_eq (by ring))
    have hb : ‖z s₀‖ ≤ 16 * C / c := by
      refine h1.trans ?_
      have hd : μ / 10 ≤ μ - 1 / 2 - c / 8 - 3 * Real.pi / 2 := by linarith
      refine (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hC) (by linarith) hd).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      calc 3 / 2 * C * c ≤ 3 / 2 * C * μ := mul_le_mul_of_nonneg_left hμc (by linarith)
        _ ≤ 16 * C * (μ / 10) := by linarith [mul_nonneg hC hμ0]
    have e : (24 : ℝ) * C / c = 3 / 2 * (16 * C / c) := by ring
    exact ⟨(hcomb _ _ _ _ _ hxy' ((norm_fst_le _).trans hb) ((norm_snd_le _).trans hb)).trans_eq
        e.symm,
      (hcomb _ _ _ _ _ (by rw [abs_neg]; linarith) ((norm_fst_le _).trans hb)
        ((norm_snd_le _).trans hb)).trans_eq e.symm⟩

/-- **Uniqueness of the coupled modes**: without a right-hand side and weight a solution that
grows at most like `exp |s|` vanishes. -/
theorem eq_zero_of_pair {a : ℝ → ℝ} {c K : ℝ} (hc : 2 * Real.pi ≤ c) {u v : ℝ → ℂ}
    (hu : ∀ s, HasDerivAt u ((c : ℂ) * u s - ((2 * Real.pi * a s : ℝ) : ℂ) * v s) s)
    (hv : ∀ s, HasDerivAt v (-(c : ℂ) * v s - ((2 * Real.pi * a s : ℝ) : ℂ) * u s) s)
    (hub : ∀ s, ‖u s‖ ≤ K * Real.exp |s|) (hvb : ∀ s, ‖v s‖ ≤ K * Real.exp |s|) :
    u = 0 ∧ v = 0 := by
  have hπ := Real.pi_gt_three
  let F : ℝ → ℝ := fun s => Complex.normSq (u s) - Complex.normSq (v s)
  let P : ℝ → ℝ := fun s => Complex.normSq (u s) + Complex.normSq (v s)
  have hnsq : ∀ {q : ℝ → ℂ} {q' : ℂ} {s : ℝ}, HasDerivAt q q' s →
      HasDerivAt (fun r => Complex.normSq (q r)) (2 * ((q s).re * q'.re + (q s).im * q'.im)) s :=
    fun {q q' s} hq => by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hq
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hq
      refine ((h1.mul h1).add (h2.mul h2)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_) |>.congr_deriv ?_
      · simp [Complex.normSq_apply]
      · simp
        ring
  have hF : ∀ s, HasDerivAt F (2 * c * P s) s := fun s => by
    refine ((hnsq (hu s)).sub (hnsq (hv s))).congr_deriv ?_
    simp [P, Complex.normSq_apply]
    ring
  have hP : ∀ s, |F s| ≤ P s := fun s => abs_le.2
    ⟨by simp only [F, P]; linarith [Complex.normSq_nonneg (u s)],
      by simp only [F, P]; linarith [Complex.normSq_nonneg (v s)]⟩
  have hKbound : ∀ s, |F s| ≤ 2 * K ^ 2 * Real.exp (2 * |s|) := fun s => by
    refine (hP s).trans ?_
    simp only [P, Complex.normSq_eq_norm_sq]
    have e : Real.exp (2 * |s|) = Real.exp |s| ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hub s) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hvb s) 2]
  have hmono : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Monotone fun s => Real.exp (-(σ * 2 * c) * s) * F s := fun σ hσ => by
    have hd := fun s : ℝ =>
      (((hasDerivAt_id s).const_mul (-(σ * 2 * c))).exp.mul (hF s))
    refine monotone_of_hasDerivAt_nonneg hd fun s => ?_
    have h2 := abs_le.1 (hP s)
    have he := Real.exp_pos (-(σ * 2 * c) * s)
    simp only [id, Pi.zero_apply, mul_one]
    rcases hσ with rfl | rfl
    · nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : 0 ≤ 2 * c))
        (by linarith : (0:ℝ) ≤ P s - F s)]
    · nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : 0 ≤ 2 * c))
        (by linarith : (0:ℝ) ≤ P s + F s)]
  have hlim : ∀ {b : ℝ}, (∀ x ≥ |b|, |F b| ≤ 2 * K ^ 2 * Real.exp (2 * c * |b|) *
      Real.exp (-(2 * c - 2) * x)) → F b = 0 := fun {b} hb => by
    refine abs_nonpos_iff.1 (ge_of_tendsto ?_ (eventually_atTop.2 ⟨|b|, hb⟩))
    have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * c - 2 by linarith))).const_mul
        (2 * K ^ 2 * Real.exp (2 * c * |b|))
    rw [mul_zero] at hl
    exact hl.congr fun x => by simp only [Function.comp_apply, id, neg_mul]
  have hF0 : ∀ b, F b = 0 := fun b => hlim fun x hx => by
    have hx0 : 0 ≤ x := (abs_nonneg b).trans hx
    obtain ⟨hb1, hb2⟩ := abs_le.1 hx
    have key : ∀ r e : ℝ, |r| = x → e ≤ 2 * c * |b| - 2 * c * x →
        Real.exp e * |F r| ≤ 2 * K ^ 2 * Real.exp (2 * c * |b|) *
          Real.exp (-(2 * c - 2) * x) := fun r e hr he => by
      refine (mul_le_mul (Real.exp_le_exp.2 he) (hKbound r) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_
      rw [hr, mul_left_comm, mul_assoc (2 * K ^ 2), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have hdiv : ∀ {α β A B : ℝ}, Real.exp α * A ≤ Real.exp β * B →
        A ≤ Real.exp (β - α) * B := fun {α β A B} h => by
      rw [Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos α), mul_comm A]
      exact h
    rcases le_total 0 (F b) with hs | hs
    · have h3 := hdiv (hmono 1 (.inl rfl) (show b ≤ x from hb2))
      rw [abs_of_nonneg hs]
      exact h3.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
        (key x _ (abs_of_nonneg hx0)
          (by linarith [mul_le_mul_of_nonneg_left (le_abs_self b) (show 0 ≤ 2 * c by linarith)])))
    · have h2 : Real.exp (-(-1 * 2 * c) * b) * -F b ≤
          Real.exp (-(-1 * 2 * c) * -x) * -F (-x) := by
        rw [mul_neg, mul_neg]
        exact neg_le_neg (hmono (-1) (.inr rfl) (show -x ≤ b by linarith))
      have h3 := hdiv h2
      rw [abs_of_nonpos hs]
      exact h3.trans ((mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le).trans
        (key (-x) _ (by rw [abs_neg, abs_of_nonneg hx0])
          (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs b) (show 0 ≤ 2 * c by linarith)])))
  have hP0 : ∀ s, P s = 0 := fun s => by
    have h1 := (hF s).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hF0))
    exact (mul_eq_zero.1 h1).resolve_left (by linarith)
  constructor <;> funext s <;> refine Complex.normSq_eq_zero.1 (le_antisymm ?_
    (Complex.normSq_nonneg _))
  · linarith [hP0 s, Complex.normSq_nonneg (v s)]
  · linarith [hP0 s, Complex.normSq_nonneg (u s)]

/-! ### The mode zero -/

/-- The integrating factor `exp (∫₀ 2π a)`. -/
def factor (a : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (∫ x in (0 : ℝ)..s, 2 * Real.pi * a x)

theorem factor_pos (a : ℝ → ℝ) (s : ℝ) : 0 < factor a s := Real.exp_pos _

theorem factor_zero (a : ℝ → ℝ) : factor a 0 = 1 := by simp [factor]

variable {a : ℝ → ℝ} {L : ℝ} (ha : IsProfile a L)

include ha

theorem IsProfile.hasDerivAt_factor (s : ℝ) :
    HasDerivAt (factor a) (2 * Real.pi * a s * factor a s) s := by
  have hc : Continuous fun x => 2 * Real.pi * a x :=
    continuous_const.mul ha.contDiff.continuous
  refine ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.exp).congr_deriv ?_
  simp [factor, mul_comm]

theorem IsProfile.contDiff_factor : ContDiff ℝ ∞ (factor a) := by
  refine contDiff_infty.2 fun k => ?_
  induction k with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
      (ha.hasDerivAt_factor s).continuousAt)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (ha.hasDerivAt_factor s).differentiableAt, by simp, ?_⟩
    rw [funext fun s => (ha.hasDerivAt_factor s).deriv]
    exact ((contDiff_const.mul (ha.contDiff.of_le (by exact_mod_cast le_top))).mul ih)

/-- The factor is comparable with `exp (2π max s 0)`. -/
theorem IsProfile.factor_mem (s : ℝ) :
    Real.exp (2 * Real.pi * max s 0) ≤ Real.exp (2 * Real.pi * L) * factor a s ∧
      factor a s ≤ Real.exp (2 * Real.pi * L) * Real.exp (2 * Real.pi * max s 0) := by
  rw [factor, intervalIntegral.integral_const_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp, ← mul_add, ← mul_add]
  obtain ⟨h1, h2⟩ := abs_le.1 (ha.abs_integral_sub_le s)
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le,
    mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le⟩

/-- **The mode zero**: a right-hand side bounded by `M exp (-w s)` has a solution with such a
bound. -/
theorem exists_zeroMode {w M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2) {h : ℝ → ℂ} (hh : Continuous h)
    (hM : ∀ s, ‖h s‖ ≤ M * Real.exp (-w * s)) :
    ∃ f : ℝ → ℂ, (∀ s, HasDerivAt f (-((2 * Real.pi * a s : ℝ) : ℂ) * conj (f s) + h s) s) ∧
      ∃ C, ∀ s, ‖f s‖ ≤ C * Real.exp (-w * s) := by
  have hπ := Real.pi_gt_three
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 0)
  have hre : ∀ s, |(h s).re| ≤ M * Real.exp (-w * s) := fun s =>
    (Complex.abs_re_le_norm _).trans (hM s)
  have him : ∀ s, |(h s).im| ≤ M * Real.exp (-w * s) := fun s =>
    (Complex.abs_im_le_norm _).trans (hM s)
  have hEc : Continuous (factor a) := ha.contDiff_factor.continuous
  have hEne : ∀ x, factor a x ≠ 0 := fun x => (factor_pos a x).ne'
  let φ : ℝ → ℝ := fun x => factor a x * (h x).re
  let ψ : ℝ → ℝ := fun x => (h x).im / factor a x
  have hφ : Continuous φ := hEc.mul (Complex.continuous_re.comp hh)
  have hψ : Continuous ψ := (Complex.continuous_im.comp hh).div hEc hEne
  -- bounds of the integrands
  set D := Real.exp (2 * Real.pi * L)
  have hD0 : 0 < D := Real.exp_pos _
  have hfac : ∀ s, 0 ≤ s → Real.exp (2 * Real.pi * s) ≤ D * factor a s ∧
      factor a s ≤ D * Real.exp (2 * Real.pi * s) := fun s hs => by
    simpa only [max_eq_left hs] using ha.factor_mem s
  have hfac' : ∀ s, s ≤ 0 → 1 ≤ D * factor a s ∧ factor a s ≤ D := fun s hs => by
    simpa only [max_eq_right hs, mul_zero, Real.exp_zero, mul_one] using ha.factor_mem s
  have hexpint : ∀ (r : ℝ) (a b : ℝ), r ≠ 0 →
      ∫ x in a..b, Real.exp (r * x) = (Real.exp (r * b) - Real.exp (r * a)) / r :=
    fun r a b hr => by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hr, integral_exp,
      smul_eq_mul]
    ring
  have hψb : ∀ x, 0 ≤ x → |ψ x| ≤ D * M * Real.exp (-(2 * Real.pi + w) * x) := fun x hx => by
    rw [abs_div, abs_of_pos (factor_pos a x), div_le_iff₀ (factor_pos a x)]
    refine (him x).trans ?_
    have e : D * M * Real.exp (-(2 * Real.pi + w) * x) * factor a x =
        M * Real.exp (-(2 * Real.pi + w) * x) * (D * factor a x) := by ring
    rw [e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hfac x hx).1 (by positivity))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hψi : IntegrableOn ψ (Ioi 0) :=
    Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul (D * M))
      hψ.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => hψb x (le_of_lt hx))
  set I := ∫ x in Ioi (0 : ℝ), ψ x
  let p : ℝ → ℝ := fun s => (factor a s)⁻¹ * ∫ x in (0 : ℝ)..s, φ x
  let q : ℝ → ℝ := fun s => factor a s * ((∫ x in (0 : ℝ)..s, ψ x) - I)
  have hp : ∀ s, HasDerivAt p (-(2 * Real.pi * a s) * p s + (h s).re) s := fun s => by
    refine (((ha.hasDerivAt_factor s).inv (hEne s)).mul
      (hφ.integral_hasStrictDerivAt 0 s).hasDerivAt).congr_deriv ?_
    have := hEne s
    simp only [p, φ, Pi.inv_apply]
    field_simp
  have hq : ∀ s, HasDerivAt q (2 * Real.pi * a s * q s + (h s).im) s := fun s => by
    refine ((ha.hasDerivAt_factor s).mul
      ((hψ.integral_hasStrictDerivAt 0 s).hasDerivAt.sub_const I)).congr_deriv ?_
    have := hEne s
    simp only [q, ψ]
    field_simp
  -- bounds of the solutions
  have hneg : ∀ s, s ≤ 0 → ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ x, x ≤ 0 → |θ x| ≤ D * M * Real.exp (-w * x)) →
      |∫ x in (0 : ℝ)..s, θ x| ≤ D * M / w * Real.exp (-w * s) := fun s hs θ hθc hθ => by
    rw [intervalIntegral.integral_symm, abs_neg]
    refine (intervalIntegral.abs_integral_le_integral_abs hs).trans
      ((intervalIntegral.integral_mono_on hs (hθc.abs.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => hθ x hx.2).trans ?_)
    rw [intervalIntegral.integral_const_mul, hexpint _ _ _ (by linarith), mul_zero,
      Real.exp_zero, div_mul_eq_mul_div, le_div_iff₀ hw, mul_assoc,
      div_neg, neg_mul, div_mul_cancel₀ _ hw.ne', neg_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpb : ∀ s, |p s| ≤ D * D * (M / w + M) * Real.exp (-w * s) := fun s => by
    rw [abs_mul, abs_of_pos (inv_pos.2 (factor_pos a s)), inv_mul_le_iff₀ (factor_pos a s)]
    rcases le_total s 0 with hs | hs
    · have h1 := hneg s hs φ hφ fun x hx => by
        rw [abs_mul, abs_of_pos (factor_pos a x), mul_assoc]
        exact mul_le_mul (hfac' x hx).2 (hre x) (abs_nonneg _) hD0.le
      refine h1.trans ?_
      rw [mul_div_assoc]
      calc D * (M / w) * Real.exp (-w * s)
          ≤ D * factor a s * (D * (M / w) * Real.exp (-w * s)) :=
            le_mul_of_one_le_left (by positivity) (hfac' s hs).1
        _ ≤ D * factor a s * (D * (M / w + M) * Real.exp (-w * s)) := by
            have := (factor_pos a s).le
            gcongr
            linarith
        _ = _ := by ring
    · have h1 : |∫ x in (0 : ℝ)..s, φ x| ≤
          D * M * ((Real.exp ((2 * Real.pi - w) * s) - 1) / (2 * Real.pi - w)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hs).trans
          ((intervalIntegral.integral_mono_on hs (hφ.abs.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (g := fun x => D * M * Real.exp ((2 * Real.pi - w) * x)) fun x hx => ?_).trans ?_)
        · rw [abs_mul, abs_of_pos (factor_pos a x)]
          refine (mul_le_mul (hfac x hx.1).2 (hre x) (abs_nonneg _) (by positivity)).trans_eq ?_
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring
        · rw [intervalIntegral.integral_const_mul, hexpint _ _ _ (by linarith), mul_zero,
            Real.exp_zero]
      have h3 : D * M * ((Real.exp ((2 * Real.pi - w) * s) - 1) / (2 * Real.pi - w)) ≤
          D * M * Real.exp ((2 * Real.pi - w) * s) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos ((2 * Real.pi - w) * s)]
      refine (h1.trans h3).trans ?_
      calc D * M * Real.exp ((2 * Real.pi - w) * s)
          = D * M * Real.exp (-w * s) * Real.exp (2 * Real.pi * s) := by
            rw [mul_assoc _ (Real.exp (-w * s)), ← Real.exp_add]; ring_nf
        _ ≤ D * M * Real.exp (-w * s) * (D * factor a s) :=
            mul_le_mul_of_nonneg_left (hfac s hs).1 (by positivity)
        _ = factor a s * (D * D * M * Real.exp (-w * s)) := by ring
        _ ≤ _ := by
            have := (factor_pos a s).le
            have : 0 ≤ M / w := by positivity
            gcongr
            linarith
  have hqb : ∀ s, |q s| ≤ D * (D * M / w + |I| + D * M) * Real.exp (-w * s) := fun s => by
    rw [abs_mul, abs_of_pos (factor_pos a s)]
    rcases le_total s 0 with hs | hs
    · have h1 := hneg s hs ψ hψ fun x hx => by
        rw [abs_div, abs_of_pos (factor_pos a x), div_le_iff₀ (factor_pos a x)]
        refine (him x).trans ?_
        nlinarith [mul_le_mul_of_nonneg_left (hfac' x hx).1
          (show 0 ≤ M * Real.exp (-w * x) by positivity)]
      have h2 : 1 ≤ Real.exp (-w * s) := Real.one_le_exp (by nlinarith)
      refine (mul_le_mul_of_nonneg_right (hfac' s hs).2 (abs_nonneg _)).trans ?_
      rw [mul_assoc D]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hD0.le
      nlinarith [abs_nonneg I, mul_nonneg hD0.le hM0]
    · have e : (∫ x in (0 : ℝ)..s, ψ x) - I = -∫ x in Ioi s, ψ x := by
        rw [show I = ∫ x in Ioi (0 : ℝ), ψ x from rfl,
          ← intervalIntegral.integral_interval_add_Ioi hψi (hψi.mono_set (Ioi_subset_Ioi hs))]
        ring
      rw [e, abs_neg]
      have h1 : |∫ x in Ioi s, ψ x| ≤ D * M * Real.exp (-(2 * Real.pi + w) * s) := by
        have hi := (exp_neg_integrableOn_Ioi s (show 0 < 2 * Real.pi + w by positivity)).const_mul
          (D * M)
        refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on
          (hψi.mono_set (Ioi_subset_Ioi hs)).abs hi measurableSet_Ioi
          fun x hx => hψb x (hs.trans (le_of_lt hx))).trans ?_)
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) s]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [neg_div_neg_eq, div_le_iff₀ (by linarith)]
        nlinarith [Real.exp_pos (-(2 * Real.pi + w) * s)]
      refine (mul_le_mul (hfac s hs).2 h1 (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_mul_mul_comm, ← Real.exp_add,
        show 2 * Real.pi * s + -(2 * Real.pi + w) * s = -w * s by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) hD0.le) (Real.exp_pos _).le
  refine ⟨fun s => (p s : ℂ) + Complex.I * (q s : ℂ), fun s => ?_,
    D * D * (M / w + M) + D * (D * M / w + |I| + D * M), fun s => ?_⟩
  · refine ((hp s).ofReal_comp.add ((hq s).ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    conv_rhs => rw [← Complex.re_add_im (h s)]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (hpb s) (hqb s)

end FarFloer.Taubes.Hyperbolic

end
