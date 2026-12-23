/-
The scalar equation whose potential depends on the axis alone is solvable up to finitely many
degrees.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftEnd
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Mathlib.Analysis.Calculus.DSlope

/-!
# A potential of the axis alone

Let `ρ` be `p` after time `0` and `m` before time `-1`, with `k = ⌊p / 2π⌋` and `l = ⌈m / 2π⌉`.
The solution of degree `n` of `∂ₛ + i ∂ₜ + ρ` is admitted exactly for `l ≤ n ≤ k`.  A right-hand
side is split in two; the solution for a constant potential on one side extends to the other by a
factor of the axis, and after removing the degrees between `k + 1` and `l - 1` it is admitted.

## Main results

* `GaugeAnalysis.axisMode_mem`, `exists_solution_add_axisMode`.
-/

open scoped ContDiff Topology
open Set Filter FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- A smooth periodic field with exponential decay far to the right and subexponential growth far
to the left is admitted. -/
theorem mem_cylinderFields_of_ends {f : CylinderField} (hf : IsPeriodicField f) (R : ℝ) {δ C : ℝ}
    (hδ : 0 < δ) (hr : ∀ s ≥ R, ∀ t, ‖f s t‖ ≤ C * Real.exp (-δ * s))
    (hl : ∀ η > 0, ∃ D : ℝ, ∀ s ≤ -R, ∀ t, ‖f s t‖ ≤ D * Real.exp (-η * s)) :
    f ∈ cylinderFields := by
  obtain ⟨B, hB⟩ := hf.exists_bound |R|
  refine ⟨hf.smooth, hf.periodic, ⟨δ, hδ, max (max C 0) (B * Real.exp (δ * |R|)), fun s hs t => ?_⟩,
    fun η hη => ?_⟩
  · rcases le_or_gt R s with h | h
    · exact (hr s h t).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_left _ _)) (Real.exp_pos _).le)
    · have hsR : |s| ≤ |R| := by rw [abs_of_nonneg hs]; exact h.le.trans (le_abs_self R)
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s t hsR)
      refine ((hB s t hsR).trans ?_).trans (mul_le_mul_of_nonneg_right
        (le_max_right (max C 0) (B * Real.exp (δ * |R|))) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hB0 (Real.one_le_exp (by
        rw [abs_of_nonneg hs] at hsR; nlinarith))
  · obtain ⟨D, hD⟩ := hl η hη
    refine ⟨max (max D 0) B, fun s hs t => ?_⟩
    rcases le_or_gt s (-R) with h | h
    · exact (hD s h t).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_left (le_max_left _ _)) (Real.exp_pos _).le)
    · have hsR : |s| ≤ |R| := by rw [abs_of_nonpos hs]; linarith [le_abs_self R]
      exact (hB s t hsR).trans ((le_max_right (max D 0) B).trans
        (le_mul_of_one_le_right (le_max_of_le_left (le_max_right _ _))
          (Real.one_le_exp (by nlinarith))))

/-- A bounded periodic field times an admitted one is admitted. -/
theorem mul_mem_cylinderFields {g f : CylinderField} (hg : IsPeriodicField g) {C : ℝ}
    (hC : ∀ s t, ‖g s t‖ ≤ C) (hf : f ∈ cylinderFields) :
    (fun s t => g s t * f s t) ∈ cylinderFields := by
  obtain ⟨h1, h2, ⟨δ, hδ, A, hA⟩, hη⟩ := hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  refine ⟨hg.smooth.mul h1, fun s t => by simp only [hg.periodic s t, h2 s t],
    ⟨δ, hδ, C * A, fun s hs t => ?_⟩, fun η hη' => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hC s t) (hA s hs t) (norm_nonneg _) hC0
  · obtain ⟨D, hD⟩ := hη η hη'
    refine ⟨C * D, fun s hs t => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hC s t) (hD s hs t) (norm_nonneg _) hC0

/-- A function of the axis is a periodic field. -/
theorem isPeriodicField_axis {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsPeriodicField fun s _ => (φ s : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_fst), fun _ _ => rfl⟩

/-- The product of a function of the axis and a periodic field. -/
theorem isPeriodicField_axis_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : CylinderField}
    (hf : IsPeriodicField f) : IsPeriodicField fun s t => (φ s : ℂ) * f s t :=
  ⟨(isPeriodicField_axis hφ).smooth.mul hf.smooth, fun s t => by simp only [hf.periodic s t]⟩

/-- The equation of such a product. -/
theorem dbarField_axis_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : CylinderField}
    (hf : IsPeriodicField f) (s t : ℝ) :
    dbarField (fun s t => (φ s : ℂ) * f s t) s t =
      ((deriv φ s : ℝ) : ℂ) * f s t + (φ s : ℂ) * dbarField f s t := by
  have h := ((hφ.differentiable (by simp) s).hasDerivAt.ofReal_comp)
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [(h.fun_mul (hf.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv, deriv_const_mul_field]
  ring

/-- The equation of a sum of periodic fields. -/
theorem dbarField_add {f g : CylinderField} (hf : IsPeriodicField f) (hg : IsPeriodicField g)
    (s t : ℝ) :
    dbarField (fun s t => f s t + g s t) s t = dbarField f s t + dbarField g s t := by
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [((hf.hasDerivAt_fst s t).differentiableAt.hasDerivAt.fun_add
      (hg.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv,
    ((hf.hasDerivAt_snd s t).differentiableAt.hasDerivAt.fun_add
      (hg.hasDerivAt_snd s t).differentiableAt.hasDerivAt).deriv]
  ring

/-- The solution of degree `n` of `∂ₛ + i ∂ₜ + ρ`. -/
def axisMode (ρ : ℝ → ℝ) (n : ℤ) : CylinderField := fun s t =>
  (Real.exp (-∫ x in (0 : ℝ)..s, ρ x) : ℂ) * discPoint s t ^ n

variable {ρ : ℝ → ℝ} {p m : ℝ}

/-- A solution of one degree is a periodic field. -/
theorem isPeriodicField_axisMode (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) :
    IsPeriodicField (axisMode ρ n) := by
  refine isPeriodicField_axis_mul (φ := fun s => Real.exp (-∫ x in (0 : ℝ)..s, ρ x))
    (Real.contDiff_exp.comp (contDiff_primitive hρ).neg) ⟨?_, fun s t => ?_⟩
  · simp only [discPoint_zpow]
    exact (contDiff_const.mul (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).cexp
  · show discPoint s (t + 1) ^ n = discPoint s t ^ n
    rw [periodic_discPoint s t]

/-- It solves the equation. -/
theorem dbarField_axisMode (hρ : ContDiff ℝ ∞ ρ) (n : ℤ) (s t : ℝ) :
    dbarField (axisMode ρ n) s t = -(ρ s : ℂ) * axisMode ρ n s t := by
  have hA : HasDerivAt (fun s => Real.exp (-∫ x in (0 : ℝ)..s, ρ x))
      (Real.exp (-∫ x in (0 : ℝ)..s, ρ x) * -ρ s) s :=
    (hρ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.fun_neg.exp
  have hz : DifferentiableAt ℂ (fun z : ℂ => z ^ n) (discPoint s t) :=
    differentiableAt_zpow.2 (Or.inl (discPoint_ne_zero s t))
  obtain ⟨h1, h2, h3⟩ := dbarField_comp_discPoint hz
  rw [show axisMode ρ n = fun s t => (Real.exp (-∫ x in (0 : ℝ)..s, ρ x) : ℂ) * discPoint s t ^ n
    from rfl, dbarField_mul (f := fun s _ => ((Real.exp (-∫ x in (0 : ℝ)..s, ρ x) : ℝ) : ℂ))
      (g := fun s t => discPoint s t ^ n) hA.ofReal_comp.differentiableAt
      (differentiableAt_const _) h1.differentiableAt h2.differentiableAt, h3]
  simp only [dbarField, timeDerivative, circleDerivative, hA.ofReal_comp.deriv, deriv_const]
  push_cast
  ring

/-- Its norm. -/
theorem norm_axisMode (n : ℤ) (s t : ℝ) :
    ‖axisMode ρ n s t‖ = Real.exp (2 * Real.pi * n * s - ∫ x in (0 : ℝ)..s, ρ x) := by
  rw [axisMode, norm_mul, norm_zpow, norm_discPoint, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- Degrees add. -/
theorem axisMode_add (n i : ℤ) (s t : ℝ) :
    axisMode ρ (n + i) s t = axisMode ρ n s t * discPoint s t ^ i := by
  simp only [axisMode, zpow_add₀ (discPoint_ne_zero s t), mul_assoc]

/-- The primitive after time `0`. -/
theorem primitive_of_nonneg (hp : ∀ s ≥ 0, ρ s = p) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, ρ x = p * s := by
  rw [intervalIntegral.integral_congr (g := fun _ => p) fun x hx => hp x (by
    rw [uIcc_of_le hs] at hx; exact hx.1), intervalIntegral.integral_const]
  simp [mul_comm]

/-- The primitive before time `-1`. -/
theorem primitive_of_le_neg_one (hρ : Continuous ρ) (hm : ∀ s ≤ -1, ρ s = m) {s : ℝ}
    (hs : s ≤ -1) :
    ∫ x in (0 : ℝ)..s, ρ x = (∫ x in (0 : ℝ)..-1, ρ x) + m * (s + 1) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hρ.intervalIntegrable 0 (-1))
    (hρ.intervalIntegrable (-1) s)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => m) fun x hx => hm x (by
    rw [uIcc_of_ge hs] at hx; exact hx.2), intervalIntegral.integral_const]
  simp
  ring

/-- On the left the degrees from `⌈m / 2π⌉` on are bounded. -/
theorem norm_axisMode_left_le (hρ : Continuous ρ) (hm : ∀ s ≤ -1, ρ s = m) {n : ℤ}
    (hn : ⌈m / (2 * Real.pi)⌉ ≤ n) {s : ℝ} (hs : s ≤ -1) (t : ℝ) :
    ‖axisMode ρ n s t‖ ≤ Real.exp (-(∫ x in (0 : ℝ)..-1, ρ x) - m) := by
  have h : m ≤ 2 * Real.pi * n := by
    have := Int.ceil_le.1 hn
    rw [div_le_iff₀ Real.two_pi_pos] at this
    linarith
  rw [norm_axisMode, primitive_of_le_neg_one hρ hm hs]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- On the right the degrees up to `⌊p / 2π⌋` decay. -/
theorem exists_norm_axisMode_right_le (hp : ∀ s ≥ 0, ρ s = p) (hn : ∀ n : ℤ, p ≠ 2 * Real.pi * n)
    {n : ℤ} (h : n ≤ ⌊p / (2 * Real.pi)⌋) :
    ∃ δ > 0, ∀ s ≥ 0, ∀ t, ‖axisMode ρ n s t‖ ≤ Real.exp (-δ * s) := by
  have h1 : 2 * Real.pi * n ≤ p := by
    have := Int.le_floor.1 h
    rw [le_div_iff₀ Real.two_pi_pos] at this
    linarith
  refine ⟨p - 2 * Real.pi * n, sub_pos.2 (lt_of_le_of_ne h1 (hn n).symm), fun s hs t => ?_⟩
  rw [norm_axisMode, primitive_of_nonneg hp hs]
  exact (Real.exp_le_exp.2 (by linarith)).trans' le_rfl

/-- The degrees between the two ends give admitted solutions. -/
theorem axisMode_mem (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ s ≥ 0, ρ s = p) (hm : ∀ s ≤ -1, ρ s = m)
    (hn : ∀ n : ℤ, p ≠ 2 * Real.pi * n) {n : ℤ} (h₁ : ⌈m / (2 * Real.pi)⌉ ≤ n)
    (h₂ : n ≤ ⌊p / (2 * Real.pi)⌋) : axisMode ρ n ∈ cylinderFields := by
  obtain ⟨δ, hδ, hd⟩ := exists_norm_axisMode_right_le hp hn h₂
  refine mem_cylinderFields_of_ends (isPeriodicField_axisMode hρ n) 1 hδ (C := 1)
    (fun s hs t => (one_mul (Real.exp (-δ * s))).symm ▸ hd s (le_trans zero_le_one hs) t)
    fun η hη => ⟨Real.exp (-(∫ x in (0 : ℝ)..-1, ρ x) - m), fun s hs t => ?_⟩
  exact (norm_axisMode_left_le hρ.continuous hm h₁ hs t).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by nlinarith)))

/-- The solution of one degree for a constant potential. -/
theorem leftMode_const (p : ℝ) (n : ℤ) (s t : ℝ) :
    leftMode (fun _ => p) n s t = (Real.exp (-p * s) : ℂ) * discPoint s t ^ n := by
  simp [leftMode, mean, Complex.ofReal_exp, mul_comm t p]

/-- A combination of solutions of several degrees solves the equation. -/
theorem sum_axisMode (hρ : ContDiff ℝ ∞ ρ) {a : ℕ} (c : Fin a → ℂ) (n : Fin a → ℤ) :
    IsPeriodicField (fun s t => ∑ j, c j * axisMode ρ (n j) s t) ∧
      ∀ s t, dbarField (fun s t => ∑ j, c j * axisMode ρ (n j) s t) s t =
        -(ρ s : ℂ) * ∑ j, c j * axisMode ρ (n j) s t := by
  refine ⟨⟨ContDiff.sum fun j _ => contDiff_const.mul (isPeriodicField_axisMode hρ _).smooth,
    fun s t => by simp only [(isPeriodicField_axisMode hρ _).periodic s t]⟩, fun s t => ?_⟩
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [deriv_fun_sum fun j _ =>
      ((isPeriodicField_axisMode hρ _).hasDerivAt_fst s t).differentiableAt.const_mul _,
    deriv_fun_sum fun j _ =>
      ((isPeriodicField_axisMode hρ _).hasDerivAt_snd s t).differentiableAt.const_mul _,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := dbarField_axisMode hρ (n j) s t
  simp only [dbarField, timeDerivative, circleDerivative] at this
  rw [deriv_const_mul_field, deriv_const_mul_field]
  linear_combination c j * this

/-- The first coefficients of a holomorphic function at zero. -/
theorem exists_poly_add_pow_mul {h : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hh : DifferentiableOn ℂ h U) (a : ℕ) :
    ∃ c : Fin a → ℂ, ∃ h₁ : ℂ → ℂ, DifferentiableOn ℂ h₁ U ∧
      ∀ z, h z = (∑ j, c j * z ^ (j : ℕ)) + z ^ a * h₁ z := by
  induction a generalizing h with
  | zero => exact ⟨Fin.elim0, h, hh, fun z => by simp⟩
  | succ a ih =>
    obtain ⟨c, h₁, hh₁, e⟩ := ih ((Complex.differentiableOn_dslope hU).2 hh)
    refine ⟨Fin.cons (h 0) c, h₁, hh₁, fun z => ?_⟩
    have e2 := sub_smul_dslope h 0 z
    rw [sub_zero, smul_eq_mul, e z] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    rw [show ∑ j : Fin a, c j * z ^ ((j : ℕ) + 1) = z * ∑ j, c j * z ^ (j : ℕ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    linear_combination -e2

/-- The part of a right-hand side on the right is solved up to the degrees that grow on the
left. -/
theorem exists_solution_right (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ s ≥ 0, ρ s = p)
    (hm : ∀ s ≤ -1, ρ s = m) (hn : ∀ n : ℤ, p ≠ 2 * Real.pi * n) {f : CylinderField}
    (hf : f ∈ cylinderFields) (hf0 : ∀ s ≤ -2, ∀ t, f s t = 0) :
    ∃ u ∈ cylinderFields, ∃ c : Fin (⌈m / (2 * Real.pi)⌉ - (⌊p / (2 * Real.pi)⌋ + 1)).toNat → ℂ,
      ∀ s t, dbarField u s t + (ρ s : ℂ) * u s t = f s t +
        ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) *
          ∑ j, c j * axisMode ρ (⌊p / (2 * Real.pi)⌋ + 1 + (j : ℕ)) s t := by
  set k := ⌊p / (2 * Real.pi)⌋
  set l := ⌈m / (2 * Real.pi)⌉
  set a := (l - (k + 1)).toNat
  have hfp := isPeriodicField_of_mem hf
  let φ : ℝ → ℝ := fun s => Real.exp (p * s - ∫ x in (0 : ℝ)..s, ρ x)
  have hφ : ContDiff ℝ ∞ φ :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_primitive hρ))
  have hφd : ∀ s, deriv φ s = φ s * (p - ρ s) := fun s =>
    ((((hasDerivAt_id s).const_mul p).fun_sub
      (hρ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt).exp.congr_deriv (by simp [φ])).deriv
  have hφ0 : ∀ s ≥ 0, φ s = 1 := fun s hs => by simp [φ, primitive_of_nonneg hp hs]
  have hφi : ContDiff ℝ ∞ fun s => (φ s)⁻¹ := hφ.inv fun s => (Real.exp_pos _).ne'
  let g : CylinderField := fun s t => (((φ s)⁻¹ : ℝ) : ℂ) * f s t
  have hg : g ∈ cylinderFields := by
    obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩ := id hf
    refine mem_cylinderFields_of_ends (isPeriodicField_axis_mul hφi hfp) 2 hδ (C := C)
      (fun s hs t => ?_) fun η _ => ⟨0, fun s hs t => ?_⟩
    · simp only [g, hφ0 s (by linarith), inv_one, Complex.ofReal_one, one_mul]
      exact hC s (by linarith) t
    · simp [g, hf0 s hs t]
  obtain ⟨w, ⟨hw, hwe⟩, -⟩ := existsUnique_cylinderFields p hg
  have hwp := isPeriodicField_of_mem hw
  have hweq : ∀ s t, dbarField w s t + (p : ℂ) * w s t = g s t := fun s t => by
    rw [dbarField, ← cylinderOperator_scalar, hwe]
  obtain ⟨h, hh, hwh⟩ := exists_disc_of_left (σ := fun _ => p) contDiff_const (fun _ => rfl) hwp
    (a := -2) (fun s hs t => by simpa [g, hf0 s hs.le t] using hweq s t) fun η hη => by
      obtain ⟨C, hC⟩ := hw.2.2.2 η hη
      exact ⟨C, fun s hs t => hC s (by linarith) t⟩
  have hmean : mean (fun _ => p) = p := by simp [mean]
  have hdeg : leftDegree (fun _ => p) = k + 1 := by
    rw [leftDegree, hmean]
    have h1 := Int.floor_le (p / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (p / (2 * Real.pi))
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast
    · refine lt_of_le_of_ne (by simpa using h1) fun e => hn k ?_
      rw [add_sub_cancel_right] at e
      field_simp at e
      linarith
    · exact h2.le
  set B : Set ℂ := Metric.ball 0 (Real.exp (2 * Real.pi * -2))
  obtain ⟨c, h₁, hh₁, he⟩ := exists_poly_add_pow_mul
    (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (2 * Real.pi * -2))) hh a
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (s + 3)
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  let W : CylinderField := fun s t => ∑ j : Fin a, c j * axisMode ρ (k + 1 + (j : ℕ)) s t
  obtain ⟨hWp, hWd⟩ : IsPeriodicField W ∧ ∀ s t, dbarField W s t = -(ρ s : ℂ) * W s t :=
    sum_axisMode hρ c fun j => k + 1 + (j : ℕ)
  let u : CylinderField := fun s t => (φ s : ℂ) * w s t + ((θ s - 1 : ℝ) : ℂ) * W s t
  have h1 := isPeriodicField_axis_mul hφ hwp
  have h2 := isPeriodicField_axis_mul (hθ.sub contDiff_const (g := fun _ => (1 : ℝ))) hWp
  have hu : IsPeriodicField u :=
    ⟨h1.smooth.add h2.smooth, fun s t => by simp only [u, hwp.periodic s t, hWp.periodic s t]⟩
  refine ⟨u, ?_, c, fun s t => ?_⟩
  · obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩ := id hw
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ)
      (Real.exp (2 * Real.pi * -3))).exists_bound_of_continuousOn (hh₁.continuousOn.mono
        (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))))
    refine mem_cylinderFields_of_ends hu 3 hδ (C := C) (fun s hs t => ?_)
      fun η hη => ⟨Real.exp (-(∫ x in (0 : ℝ)..-1, ρ x) - m) * K, fun s hs t => ?_⟩
    · simp only [u, θ, hφ0 s (by linarith), Real.smoothTransition.one_of_one_le
        (show (1 : ℝ) ≤ s + 3 by linarith), sub_self, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, one_mul, add_zero]
      exact hC s (by linarith) t
    · have hz : discPoint s t ∈ Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * -3)) := by
        rw [mem_closedBall_zero_iff, norm_discPoint]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs Real.two_pi_pos.le)
      have e : u s t = axisMode ρ (k + 1 + (a : ℕ)) s t * h₁ (discPoint s t) := by
        have hl : (φ s : ℂ) * leftMode (fun _ => p) (k + 1) s t = axisMode ρ (k + 1) s t := by
          rw [leftMode_const, axisMode, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
          congr 3
          ring
        simp only [u, θ, W, axisMode_add (k + 1), zpow_natCast,
          Real.smoothTransition.zero_of_nonpos (show s + 3 ≤ 0 by linarith),
          hwh s (by linarith) t, hdeg, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
          neg_one_mul, ← mul_assoc, hl, he]
        rw [mul_add, Finset.mul_sum, ← Finset.sum_congr rfl fun j _ => (by ring :
          axisMode ρ (k + 1) s t * (c j * discPoint s t ^ (j : ℕ)) =
            c j * axisMode ρ (k + 1) s t * discPoint s t ^ (j : ℕ))]
        ring
      rw [e, norm_mul]
      refine (mul_le_mul (norm_axisMode_left_le hρ.continuous hm (by omega) (by linarith) t)
        (hK _ hz) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le
        ((norm_nonneg _).trans (hK _ hz))) (Real.one_le_exp (by nlinarith))
  · have e := hweq s t
    rw [show (fun s' => Real.smoothTransition (s' + 3)) = θ from rfl]
    simp only [u]
    rw [dbarField_add h1 h2, dbarField_axis_mul hφ hwp,
      dbarField_axis_mul (hθ.sub contDiff_const (g := fun _ => (1 : ℝ))) hWp, hWd, hφd,
      deriv_sub_const]
    have hg' : (φ s : ℂ) * g s t = f s t := by
      simp only [g]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_pos _).ne',
        Complex.ofReal_one, one_mul]
    push_cast
    linear_combination (φ s : ℂ) * e + hg'

/-- The solution for a constant potential of a right-hand side on the left is, on the right, a
series of the degrees below `⌈m / 2π⌉`. -/
theorem exists_disc_of_right {w : CylinderField} (hw : w ∈ cylinderFields) (m : ℝ)
    (h : ∀ s > 0, ∀ t, dbarField w s t + (m : ℂ) * w s t = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧ ∀ s > 0, ∀ t,
      w s t = (Real.exp (-m * s) : ℂ) * discPoint s t ^ (⌈m / (2 * Real.pi)⌉ - 1) *
        g (discPoint s t)⁻¹ := by
  set l := ⌈m / (2 * Real.pi)⌉
  obtain ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩ := id hw
  have hwp := isPeriodicField_of_mem hw
  have h2 : 2 * Real.pi * ((l : ℝ) - 1) < m ∧ m ≤ 2 * Real.pi * l := by
    have e1 := Int.le_ceil (m / (2 * Real.pi))
    have e2 := Int.ceil_lt_add_one (m / (2 * Real.pi))
    rw [div_le_iff₀ Real.two_pi_pos] at e1
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at e2
    exact ⟨by linarith, by linarith⟩
  set ε := min δ (m - 2 * Real.pi * ((l : ℝ) - 1))
  have hε : 0 < ε := lt_min hδ (by linarith)
  let r : CylinderField := fun s t => w (-s) (-t)
  have hr : IsPeriodicField r := by
    refine ⟨hwp.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd.neg), fun s t => ?_⟩
    show w (-s) (-(t + 1)) = w (-s) (-t)
    rw [neg_add, ← sub_eq_add_neg]
    exact (hwp.periodic (-s)).sub_eq (-t)
  have hre : ∀ s t, dbarField r s t = -dbarField w (-s) (-t) := fun s t => by
    have e1 : timeDerivative r s t = -timeDerivative w (-s) (-t) :=
      deriv_comp_neg (f := fun x => w x (-t)) (x := s)
    have e2 : circleDerivative r s t = -circleDerivative w (-s) (-t) :=
      deriv_comp_neg (f := fun x => w (-s) x) (x := t)
    rw [dbarField, e1, e2, dbarField]
    ring
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Real.exp (-ε * s) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨g, hg, he⟩ := exists_disc_of_left (σ := fun _ => ε - m) contDiff_const (fun _ => rfl)
    (isPeriodicField_axis_mul hexp hr) (a := 0) (fun s hs t => by
      have e := h (-s) (by linarith) (-t)
      rw [dbarField_axis_mul hexp hr, hre,
        show deriv (fun s : ℝ => Real.exp (-ε * s)) s = Real.exp (-ε * s) * -ε from
          (((hasDerivAt_id s).const_mul (-ε)).exp.congr_deriv (by simp)).deriv]
      simp only [r, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
      linear_combination (-((Real.exp (-ε * s) : ℝ) : ℂ)) * e) fun η hη => by
    refine ⟨max C 0, fun s hs t => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hC (-s) (by linarith) (-t)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by nlinarith [min_le_left δ (m - 2 *
      Real.pi * ((l : ℝ) - 1))])) (Real.exp_pos _).le (le_max_right _ _)
  have hdeg : leftDegree (fun _ => ε - m) = 1 - l := by
    have hmean : mean (fun _ => ε - m) = ε - m := by simp [mean]
    rw [leftDegree, hmean]
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
    · rw [lt_div_iff₀ Real.two_pi_pos]; push_cast; linarith
    · rw [div_le_iff₀ Real.two_pi_pos]; push_cast
      linarith [min_le_right δ (m - 2 * Real.pi * ((l : ℝ) - 1))]
  refine ⟨g, by simpa using hg, fun s hs t => ?_⟩
  have e := he (-s) (by linarith) (-t)
  have hz : discPoint (-s) (-t) = (discPoint s t)⁻¹ := by
    rw [discPoint_eq_exp, discPoint_eq_exp, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [leftMode_const, hdeg, hz, inv_zpow', neg_sub] at e
  simp only [r, neg_neg] at e
  have h1 : ((Real.exp (-ε * -s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine mul_left_cancel₀ h1 (e.trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 4 <;> ring

/-- The part of a right-hand side on the left is solved up to the degrees that grow on the
right. -/
theorem exists_solution_left (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ s ≥ 0, ρ s = p)
    (hm : ∀ s ≤ -1, ρ s = m) (hn : ∀ n : ℤ, p ≠ 2 * Real.pi * n) {f : CylinderField}
    (hf : f ∈ cylinderFields) (hf0 : ∀ s ≥ -1, ∀ t, f s t = 0) :
    ∃ u ∈ cylinderFields, ∃ c : Fin (⌈m / (2 * Real.pi)⌉ - (⌊p / (2 * Real.pi)⌋ + 1)).toNat → ℂ,
      ∀ s t, dbarField u s t + (ρ s : ℂ) * u s t = f s t +
        ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) *
          ∑ j, c j * axisMode ρ (⌊p / (2 * Real.pi)⌋ + 1 + (j : ℕ)) s t := by
  set k := ⌊p / (2 * Real.pi)⌋
  set l := ⌈m / (2 * Real.pi)⌉
  set a := (l - (k + 1)).toNat with ha
  have hfp := isPeriodicField_of_mem hf
  let φ : ℝ → ℝ := fun s => Real.exp (m * s - ∫ x in (0 : ℝ)..s, ρ x)
  have hφ : ContDiff ℝ ∞ φ :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_primitive hρ))
  have hφd : ∀ s, deriv φ s = φ s * (m - ρ s) := fun s =>
    ((((hasDerivAt_id s).const_mul m).fun_sub
      (hρ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt).exp.congr_deriv (by simp [φ])).deriv
  set K := Real.exp (-(∫ x in (0 : ℝ)..-1, ρ x) - m) with hK
  have hφ0 : ∀ s ≤ -1, φ s = K := fun s hs => by
    simp only [φ, K, primitive_of_le_neg_one hρ.continuous hm hs]
    congr 1
    ring
  have hφi : ContDiff ℝ ∞ fun s => (φ s)⁻¹ := hφ.inv fun s => (Real.exp_pos _).ne'
  let g : CylinderField := fun s t => (((φ s)⁻¹ : ℝ) : ℂ) * f s t
  have hg : g ∈ cylinderFields := by
    refine mem_cylinderFields_of_ends (isPeriodicField_axis_mul hφi hfp) 1 one_pos (C := 0)
      (fun s hs t => by simp [g, hf0 s (by linarith) t]) fun η hη => ?_
    obtain ⟨C, hC⟩ := hf.2.2.2 η hη
    refine ⟨K⁻¹ * C, fun s hs t => ?_⟩
    rw [norm_mul, Complex.norm_real, hφ0 s hs, Real.norm_of_nonneg
      (inv_pos.2 (Real.exp_pos _)).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC s (by linarith) t) (inv_pos.2 (Real.exp_pos _)).le
  obtain ⟨w, ⟨hw, hwe⟩, -⟩ := existsUnique_cylinderFields m hg
  have hwp := isPeriodicField_of_mem hw
  have hweq : ∀ s t, dbarField w s t + (m : ℂ) * w s t = g s t := fun s t => by
    rw [dbarField, ← cylinderOperator_scalar, hwe]
  obtain ⟨h, hh, hwh⟩ := exists_disc_of_right hw m fun s hs t => by
    simpa [g, hf0 s (by linarith) t] using hweq s t
  obtain ⟨c, h₁, hh₁, he⟩ := exists_poly_add_pow_mul (Metric.ball_mem_nhds (0 : ℂ) one_pos) hh a
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (s + 3)
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  let W : CylinderField := fun s t => ∑ j : Fin a, -c (Fin.rev j) * axisMode ρ (k + 1 + (j : ℕ)) s t
  obtain ⟨hWp, hWd⟩ : IsPeriodicField W ∧ ∀ s t, dbarField W s t = -(ρ s : ℂ) * W s t :=
    sum_axisMode hρ (fun j => -c (Fin.rev j)) fun j => k + 1 + (j : ℕ)
  let u : CylinderField := fun s t => (φ s : ℂ) * w s t + (θ s : ℂ) * W s t
  have h1 := isPeriodicField_axis_mul hφ hwp
  have h2 := isPeriodicField_axis_mul hθ hWp
  have hu : IsPeriodicField u :=
    ⟨h1.smooth.add h2.smooth, fun s t => by simp only [u, hwp.periodic s t, hWp.periodic s t]⟩
  refine ⟨u, ?_, fun j => -c (Fin.rev j), fun s t => ?_⟩
  · have hdeg : l - 1 - (a : ℤ) ≤ k := by omega
    obtain ⟨δ, hδ, hd⟩ := exists_norm_axisMode_right_le hp hn hdeg
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ)
      (Real.exp (2 * Real.pi * -1))).exists_bound_of_continuousOn (hh₁.continuousOn.mono
        (Metric.closedBall_subset_ball (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))))
    refine mem_cylinderFields_of_ends hu 3 hδ (C := M) (fun s hs t => ?_)
      fun η hη => ?_
    · have hz : (discPoint s t)⁻¹ ∈ Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * -1)) := by
        rw [mem_closedBall_zero_iff, norm_inv, norm_discPoint, ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have e : u s t = axisMode ρ (l - 1 - (a : ℤ)) s t * h₁ (discPoint s t)⁻¹ := by
        have hl : (φ s : ℂ) * ((Real.exp (-m * s) : ℂ) * discPoint s t ^ (l - 1)) =
            axisMode ρ (l - 1) s t := by
          rw [axisMode, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
          congr 3
          ring
        have hW : W s t = -∑ i : Fin a, c i * axisMode ρ (l - 1 - (i : ℕ)) s t := by
          rw [← Finset.sum_neg_distrib]
          refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
          simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, neg_mul]
          congr 3
          have := i.2
          omega
        simp only [u, θ, hW, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s + 3 by linarith),
          Complex.ofReal_one, one_mul, hwh s (by linarith) t, ← mul_assoc, he]
        rw [mul_assoc (φ s : ℂ), hl]
        simp only [sub_eq_add_neg (l - 1), axisMode_add (l - 1), zpow_neg, zpow_natCast, inv_pow,
          mul_add, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib, add_right_comm, ← Finset.sum_add_distrib,
          Finset.sum_eq_zero fun i _ => by ring, zero_add]
        ring
      rw [e, norm_mul, mul_comm M]
      exact mul_le_mul (hd s (by linarith) t) (hM _ hz) (norm_nonneg _) (Real.exp_pos _).le
    · obtain ⟨D, hD⟩ := hw.2.2.2 η hη
      refine ⟨K * D, fun s hs t => ?_⟩
      simp only [u, θ, Real.smoothTransition.zero_of_nonpos (show s + 3 ≤ 0 by linarith),
        Complex.ofReal_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
        hφ0 s (by linarith), Real.norm_of_nonneg (Real.exp_pos (-(∫ x in (0 : ℝ)..-1, ρ x) - m)).le,
        hK, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD s (by linarith) t) (Real.exp_pos _).le
  · have e := hweq s t
    rw [show (fun s' => Real.smoothTransition (s' + 3)) = θ from rfl]
    simp only [u]
    rw [dbarField_add h1 h2, dbarField_axis_mul hφ hwp, dbarField_axis_mul hθ hWp, hWd, hφd]
    have hg' : (φ s : ℂ) * g s t = f s t := by
      simp only [g]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_pos _).ne',
        Complex.ofReal_one, one_mul]
    push_cast
    linear_combination (φ s : ℂ) * e + hg'

/-- Every right-hand side is solved up to the degrees that are admitted at neither end. -/
theorem exists_solution_add_axisMode (hρ : ContDiff ℝ ∞ ρ) (hp : ∀ s ≥ 0, ρ s = p)
    (hm : ∀ s ≤ -1, ρ s = m) (hn : ∀ n : ℤ, p ≠ 2 * Real.pi * n) {f : CylinderField}
    (hf : f ∈ cylinderFields) :
    ∃ u ∈ cylinderFields, ∃ c : Fin (⌈m / (2 * Real.pi)⌉ - (⌊p / (2 * Real.pi)⌋ + 1)).toNat → ℂ,
      ∀ s t, dbarField u s t + (ρ s : ℂ) * u s t = f s t +
        ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) *
          ∑ j, c j * axisMode ρ (⌊p / (2 * Real.pi)⌋ + 1 + (j : ℕ)) s t := by
  have hfp := isPeriodicField_of_mem hf
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (s + 2)
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hθb : ∀ s (_t : ℝ), ‖((θ s : ℝ) : ℂ)‖ ≤ 1 := fun s _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hθb' : ∀ s (_t : ℝ), ‖((1 - θ s : ℝ) : ℂ)‖ ≤ 1 := fun s _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
    exact sub_le_self _ (Real.smoothTransition.nonneg _)
  obtain ⟨u, hu, c, huc⟩ := exists_solution_right hρ hp hm hn
    (mul_mem_cylinderFields (isPeriodicField_axis hθ) hθb hf) fun s hs t => by
      simp [θ, Real.smoothTransition.zero_of_nonpos (show s + 2 ≤ 0 by linarith)]
  obtain ⟨v, hv, d, hvd⟩ := exists_solution_left hρ hp hm hn
    (mul_mem_cylinderFields (isPeriodicField_axis (contDiff_const.sub hθ (f := fun _ => (1 : ℝ))))
      hθb' hf) fun s hs t => by
      simp [θ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ s + 2 by linarith)]
  refine ⟨fun s t => u s t + v s t, cylinderSubmodule.add_mem hu hv, c + d, fun s t => ?_⟩
  rw [dbarField_add (isPeriodicField_of_mem hu) (isPeriodicField_of_mem hv)]
  have e1 := huc s t
  have e2 := hvd s t
  simp only [Complex.ofReal_sub, Complex.ofReal_one] at e2
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linear_combination e1 + e2

end GaugeAnalysis

end
