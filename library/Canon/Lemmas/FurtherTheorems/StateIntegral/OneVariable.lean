/-
State integrals in one variable: convergence, and the values that are known in closed form.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ContourValue
import Canon.Lemmas.StateIntegral.Band

/-!
# State integrals in one variable

## Main results

* `Supplements.StateIntegral.hasStateIntegral_unit_iff`: the state integral in one variable as an
  integral over one line whose ends may be turned up.
* `Supplements.StateIntegral.exists_hasStateIntegral_unit`: for `0 < A < B` it exists for all
  parameters.
* `FurtherTheorems.StateIntegral.hasStateIntegral_one_one`: the value for `A = B = 1`.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace Supplements.StateIntegral

open FurtherTheorems.StateIntegral

variable {A : ℝ} {B : ℕ} {b l m s ω : ℂ} {ε δ : ℝ}

/-- **The state integral in one variable** is the integral over any line, with its ends turned up or
not, over which the integral converges absolutely. -/
theorem hasStateIntegral_unit_iff (hω : l * b - m / b = ω) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b s ↔
      0 < b.re ∧ ∃ ε δ : ℝ, (0 < ε ∧ 0 ≤ δ ∧ δ * |b.im| < b.re ∧
        ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧
          Integrable (turnedIntegrand A B b ω ε δ) ∧ ∫ t, turnedIntegrand A B b ω ε δ t = s := by
  have hval (f : ℝ → ℂ) : ∫ t : Unit → ℝ, f (t ()) = ∫ t, f t :=
    (volume_preserving_funUnique Unit ℝ).integral_comp
      (MeasurableEquiv.funUnique Unit ℝ).measurableEmbedding f
  constructor
  · rintro ⟨hb, ⟨⟨ε, δ⟩, h, hi⟩, hs⟩
    have hs := hs (ε, δ) ⟨h, hi⟩
    change Integrable (contourIntegrand _ _ _ _ b ε δ) at hi
    change ∫ t, contourIntegrand _ _ _ _ b ε δ t = s at hs
    rw [contourIntegrand_unit hω] at hi hs
    exact ⟨hb, ε (), δ (), h (), integrable_unit_iff.1 hi, (hval _).symm.trans hs⟩
  · rintro ⟨hb, ε, δ, h, hi, rfl⟩
    have := hasStateIntegral_of_integrable (A := fun _ _ : Unit => A) (B := fun _ => B)
      (l := fun _ => l) (m := fun _ => m) (ε := fun _ => ε) (δ := fun _ => δ) hb (fun _ => h) (by
        refine (integrable_unit_iff.2 hi).congr (.of_forall fun t => ?_)
        exact (congrFun (contourIntegrand_unit hω (fun _ => ε) fun _ => δ) t).symm)
    rw [← hval]
    refine (congrArg _ (integral_congr_ae (.of_forall fun t => ?_))).mp this
    exact congrFun (contourIntegrand_unit hω (fun _ => ε) fun _ => δ) t

/-- **The integral over a horizontal line** is the state integral, if it converges absolutely. -/
theorem hasStateIntegral_line (hb : 0 < b.re) (hε : 0 < ε) (hε' : ε < width b / 2)
    (h : Integrable fun t : ℝ => faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I))) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
      (∫ t : ℝ, faddeevPhiC b (t + ε * I) ^ B *
        exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I))) := by
  have e : turnedIntegrand A B b (l * b - m / b) ε 0 = fun t : ℝ => faddeevPhiC b (t + ε * I) ^ B *
      exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I)) := by
    funext t
    simp [turnedIntegrand]
  exact (hasStateIntegral_unit_iff rfl).2
    ⟨hb, ε, 0, ⟨hε, le_rfl, by simpa, by simpa [width] using hε'⟩, e ▸ h, by rw [e]⟩

/-- There are lines with both ends turned up, at any small height. -/
theorem exists_turned_line (hb : 0 < b.re) {c : ℝ} (hc : 0 < c) : ∃ ε δ : ℝ, 0 < ε ∧ ε < c ∧
    0 < δ ∧ δ * |b.im| < b.re ∧ ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2 := by
  obtain ⟨ε, hε, h⟩ := exists_between (lt_min hc (half_pos (width_pos hb)))
  obtain ⟨h₁, h₂ : ε < (b + b⁻¹).re / 2⟩ := lt_min_iff.1 h
  have h : ∀ᶠ δ in nhds (0 : ℝ),
      δ * |b.im| < b.re ∧ ε + δ * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2 := by
    refine .and ?_ ?_ <;> refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    · simpa
    · rwa [zero_mul, add_zero]
  obtain ⟨δ, h', hδ⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, δ, hε, h₁, hδ, h'⟩

/-- **For `0 < A < B` the state integral in one variable exists for all parameters.** -/
theorem exists_hasStateIntegral_unit (hA : 0 < A) (hAB : A < B) (hb : 0 < b.re) (l m : ℂ) :
    ∃ s, HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
      s := by
  obtain ⟨ε, δ, h1, -, h2, h3, h4⟩ := exists_turned_line hb one_pos
  exact ⟨_, (hasStateIntegral_unit_iff rfl).2 ⟨hb, ε, δ, ⟨h1, h2.le, h3, h4⟩,
    (integrable_turnedIntegrand_iff hb h1.le h2.le h3 h4).2
      ⟨.inl (mul_neg_of_neg_of_pos (sub_neg.2 hAB) h2), .inl (mul_pos hA h2)⟩, rfl⟩⟩

/-- **Without parameters the state integral in one variable exists exactly for `0 < A < B`.** -/
theorem exists_hasStateIntegral_unit_iff (hb : 0 < b.re) :
    (∃ s, HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => 0) (fun _ => 0) b
      s) ↔ 0 < A ∧ A < B := by
  refine ⟨fun ⟨s, h⟩ => ?_, fun h => exists_hasStateIntegral_unit h.1 h.2 hb 0 0⟩
  obtain ⟨-, ε, δ, ⟨h1, h2, h3, h4⟩, h, -⟩ := (hasStateIntegral_unit_iff (ω := 0) (by simp)).1 h
  have h := (integrable_turnedIntegrand_iff hb h1.le h2 h3 h4).1 h
  simp only [zero_re, zero_im, mul_zero, add_zero, sub_zero] at h
  refine ⟨?_, sub_neg.1 ?_⟩
  · rcases h.2 with h | h
    · exact pos_of_mul_pos_left h h2
    · exact pos_of_mul_pos_left h.2 h1.le
  · rcases h.1 with h | h
    · exact neg_of_mul_neg_left h h2
    · exact neg_of_mul_neg_left h.2 h1.le

/-- **With a diagonal quadratic form** the state integral is the product of those in the single
variables. -/
theorem hasStateIntegral_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℝ} {B : ι → ℕ}
    {l m s : ι → ℂ} (hb : 0 < b.re) (h : ∀ j, HasStateIntegral (fun _ _ : Unit => (A j : ℂ))
      (fun _ => B j) (fun _ => l j) (fun _ => m j) b (s j)) :
    HasStateIntegral (Matrix.diagonal fun j => (A j : ℂ)) B l m b (∏ j, s j) := by
  choose ε δ h hi hs using fun j => ((hasStateIntegral_unit_iff rfl).1 (h j)).2
  have e : contourIntegrand ((Matrix.diagonal A).map ofReal) B l m b ε δ = fun t =>
      ∏ j, turnedIntegrand (A j) (B j) b (l j * b - m j / b) (ε j) (δ j) (t j) := by
    funext t
    rw [Matrix.diagonal_map ofReal_zero, contourIntegrand]
    simp only [turnedIntegrand, Finset.prod_mul_distrib, ← exp_sum, dotProduct,
      Matrix.mulVec_diagonal, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi := Integrable.fintype_prod hi
  have := hasStateIntegral_of_integrable (A := Matrix.diagonal A) hb h (e ▸ hi)
  rwa [e, integral_fintype_prod_volume_eq_prod (fun j => turnedIntegrand (A j) (B j) b
    (l j * b - m j / b) (ε j) (δ j)), Finset.prod_congr rfl fun j _ => hs j,
    Matrix.diagonal_map ofReal_zero] at this

end Supplements.StateIntegral

namespace FurtherTheorems.StateIntegral

open Supplements.StateIntegral

variable {A : ℝ} {B : ℕ} {b l m s ω : ℂ} {ε : ℝ}

/-- The heights of the lines over which a state integral in one variable converges absolutely. -/
def lineHeights (A : ℝ) (B : ℕ) (b ω : ℂ) : Set ℝ :=
  {ε | ε ∈ Set.Ioo 0 (width b / 2) ∧ A * ε + ω.re ∈ Set.Ioo 0 (B * ε)}

/-- The state integral in one variable as an integral over a line. -/
theorem hasStateIntegral_of_mem_lineHeights (hb : 0 < b.re)
    (hε : ε ∈ lineHeights A B b (l * b - m / b)) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => l) (fun _ => m) b
      (∫ t : ℝ, faddeevPhiC b (t + ε * I) ^ B *
        exp (-(π * I * A * (t + ε * I) ^ 2) + 2 * π * (l * b - m / b) * (t + ε * I))) := by
  refine hasStateIntegral_line hb hε.1.1 hε.1.2 ?_
  rw [integrable_line_iff hb (by rw [abs_of_pos hε.1.1]; exact hε.1.2)]
  exact hε.2

/-- The integral over a line for `A = B = 1`: a Fourier transform. -/
theorem integral_line_one_one (hb : 0 < b.re) (hε : ε ∈ lineHeights 1 1 b ω) :
    ∫ t : ℝ, faddeevPhiC b (t + ε * I) ^ 1 *
      exp (-(π * I * (1 : ℝ) * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I)) =
        exp (-(π * I * (ω ^ 2 + 1 / 4))) / faddeevPhiC b (-(I * (ω + (b + b⁻¹) / 2))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hε
  rw [one_mul] at h3 h4
  rw [Nat.cast_one, one_mul] at h4
  have key (t : ℝ) : faddeevPhiC b (t + ε * I) ^ 1 *
      exp (-(π * I * (1 : ℝ) * (t + ε * I) ^ 2) + 2 * π * ω * (t + ε * I)) =
        exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) *
          (exp (-(2 * π * I * (-(I * ω)) * ((-t : ℝ) + -(ε * I)))) /
            faddeevPhiC b ((-t : ℝ) + -(ε * I))) := by
    have hz : |((t : ℂ) + ε * I).im| < width b / 2 := by simpa [abs_of_pos h1] using h2
    have h0 : faddeevPhiC b (-(t + ε * I)) ≠ 0 := by
      rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by rwa [neg_im, abs_neg])]
      exact exp_ne_zero _
    rw [show ((-t : ℝ) : ℂ) + -(ε * I) = -(t + ε * I) by push_cast; ring, mul_div_assoc',
      eq_div_iff h0, pow_one, mul_right_comm, faddeevPhiC_mul_neg_of_abs_im_lt hb hz, ← exp_add,
      ← exp_add]
    congr 1
    push_cast
    linear_combination (2 * π * ω * (t + ε * I)) * I_sq
  simp only [key, integral_const_mul]
  rw [integral_neg_eq_self (fun t : ℝ => exp (-(2 * π * I * (-(I * ω)) * (t + -(ε * I)))) /
    faddeevPhiC b (t + -(ε * I))), integral_exp_div_faddeevPhiC hb (by simp; linarith)
      (by simp; linarith) (by simpa using h2), mul_div_assoc', ← exp_add]
  have hb0 : b ≠ 0 := Complex.ne_zero_of_re_pos hb
  congr 2
  · field_simp
    ring_nf
    simp only [I_sq]
    ring
  · ring

/-- **The state integral for `A = B = 1`** in closed form. -/
theorem hasStateIntegral_one_one (hb : 0 < b.re) (h₁ : -(width b / 2) < (l * b - m / b).re)
    (h₂ : (l * b - m / b).re < 0) :
    HasStateIntegral (fun _ _ : Unit => 1) (fun _ => 1) (fun _ => l) (fun _ => m) b
      (exp (-(π * I * ((l * b - m / b) ^ 2 + 1 / 4))) /
        faddeevPhiC b (-(I * (l * b - m / b + (b + b⁻¹) / 2)))) := by
  obtain ⟨ε, hε, hε'⟩ := exists_between (neg_lt.1 h₁)
  have h : ε ∈ lineHeights 1 1 b (l * b - m / b) := by
    refine ⟨⟨?_, hε'⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  have := hasStateIntegral_of_mem_lineHeights hb h
  rwa [integral_line_one_one hb h, ofReal_one] at this

/-- **For `0 < A < B`, without parameters and for real `b`**, the state integral is that of
Garoufalidis and Kashaev. -/
theorem hasStateIntegral_value {A B : ℕ} (hA : 0 < A) (hAB : A < B) {b : ℝ} (hb : 0 < b)
    (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) :
    HasStateIntegral (fun _ _ : Unit => (A : ℂ)) (fun _ => B) (fun _ => 0) (fun _ => 0) b
      (StateIntegral.value A B b ε) := by
  have h : ε ∈ lineHeights A B b (0 * b - 0 / b) := by
    rw [zero_mul, zero_div, sub_zero]
    refine ⟨⟨hε, by simpa [width, ← ofReal_inv]⟩, ?_, ?_⟩
    · simp only [zero_re, add_zero]
      positivity
    · simpa using mul_lt_mul_of_pos_right (Nat.cast_lt.2 hAB) hε
  refine (congrArg _ (integral_congr_ae (.of_forall fun t => ?_))).mp
    (hasStateIntegral_of_mem_lineHeights (by simpa) h)
  simp only [StateIntegral.integrand, faddeevPhiC_ofReal hb, mul_zero, zero_mul, zero_div, sub_zero,
    add_zero]
  push_cast
  ring_nf

end FurtherTheorems.StateIntegral

end
