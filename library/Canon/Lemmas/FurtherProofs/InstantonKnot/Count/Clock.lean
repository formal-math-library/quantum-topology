/-
Clocks, which tell when a sequence of solutions loses a trajectory at an end.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Clocks

A sequence of solutions on a manifold with ends converges, or a trajectory moves off to infinity at
one of the ends.  On the ends there is a function of the time which is zero near the limit and one
near all other critical points.  Its mean over a window far out is the clock of the end.

If at most one trajectory is lost, then for windows which are far out at most one clock is late at
a time, and the solutions at which no clock is late are compact.  This only uses the functions of
the time.

## Main definitions

* `FurtherProofs.InstantonKnot.window ρ`: a smooth weight for the times between `-ρ` and `ρ`.
* `FurtherProofs.InstantonKnot.clock ρ R f`: the mean of the function `f` over the window at the
  time `R`.

## Main results

* `FurtherProofs.InstantonKnot.exists_forall_clock`: clocks tell when a trajectory is lost.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth weight which is one between the times `1 - ρ` and `ρ - 1`, and zero before the time
`-ρ` and after the time `ρ`. -/
def window (ρ t : ℝ) : ℝ := Real.smoothTransition (ρ + t) * Real.smoothTransition (ρ - t)

variable {ρ : ℝ}

theorem contDiff_window : ContDiff ℝ ∞ (window ρ) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem window_nonneg (t : ℝ) : 0 ≤ window ρ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem window_eq_zero {t : ℝ} (h : ρ ≤ |t|) : window ρ t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [window, Real.smoothTransition.zero_of_nonpos (x := ρ - t) (by linarith), mul_zero]
  · rw [window, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem window_eq_one {t : ℝ} (h : |t| ≤ ρ - 1) : window ρ t = 1 := by
  have h := abs_le.1 h
  rw [window, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem hasCompactSupport_window : HasCompactSupport (window ρ) :=
  .intro (isCompact_Icc (a := -ρ) (b := ρ)) fun _ ht => window_eq_zero (not_lt.1 fun h =>
    ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)

/-- The window is at least as long as the time at which the weight is one. -/
theorem le_integral_window (hρ : 1 ≤ ρ) : 2 * (ρ - 1) ≤ ∫ t, window ρ t := by
  have hi : Integrable (window ρ) :=
    contDiff_window.continuous.integrable_of_hasCompactSupport hasCompactSupport_window
  have h1 : ∫ t in Icc (-(ρ - 1)) (ρ - 1), window ρ t = 2 * (ρ - 1) := by
    rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Icc fun t ht =>
      window_eq_one (abs_le.2 ht)]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le (show -(ρ - 1) ≤ ρ - 1 by linarith)]
    ring
  rw [← h1]
  exact setIntegral_le_integral hi (ae_of_all _ window_nonneg)

/-- The mean of the function `f` of the time over the window at the time `R`. -/
def clock (ρ R : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t, window ρ (t - R) * f t

variable {R : ℝ} {f : ℝ → ℝ}

theorem clock_eq_zero (h : ∀ t, R - ρ ≤ t → f t = 0) : clock ρ R f = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases ht : ρ ≤ |t - R|
  · exact (congrArg (· * f t) (window_eq_zero ht)).trans (zero_mul _)
  · exact (congrArg (_ * ·) (h t (by linarith [(abs_lt.1 (not_le.1 ht)).1]))).trans (mul_zero _)

theorem le_clock (hρ : 1 ≤ ρ) (h : ∀ t, R - ρ ≤ t → t ≤ R + ρ → f t = 1) :
    2 * (ρ - 1) ≤ clock ρ R f := by
  refine (le_integral_window hρ).trans_eq ?_
  rw [clock, ← integral_sub_right_eq_self (window ρ) R]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : ρ ≤ |t - R|
  · simp [window_eq_zero ht]
  · have ht := abs_lt.1 (not_le.1 ht)
    exact (mul_one _).symm.trans (congrArg (_ * ·) (h t (by linarith) (by linarith)).symm)

variable {Z ι : Type*} {f : ι → Z → ℝ → ℝ} {g : Z → ℝ} {C : (ℕ → Z) → Prop}

/-- **Clocks tell when a trajectory is lost.**  Each sequence has a subsequence which converges, so
that the functions vanish from some time on, or which loses one trajectory at an end `i`, where `g`
stays away from zero.  Then at most one clock is late at a time, and none where `g` is small; where
no clock is late the solutions are compact. -/
theorem exists_forall_clock (h : ∀ z : ℕ → Z, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((C (z ∘ ψ) ∧ ∃ r, ∀ᶠ n in atTop, ∀ i, ∀ t ≥ r, f i (z (ψ n)) t = 0) ∨
        ∃ i, ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ ∃ r, ∃ δ > 0, ∀ᶠ n in atTop,
          δ < g (z (ψ n)) ∧ (∀ j ≠ i, ∀ t ≥ r, f j (z (ψ n)) t = 0) ∧
            (∀ t ≥ τ n + r, f i (z (ψ n)) t = 0) ∧
              ∀ t, r ≤ t → t ≤ τ n - r → f i (z (ψ n)) t = 1)) (hρ : 2 < ρ) :
    ∃ R₀, ∃ δ > 0, ∀ R ≥ R₀,
      (∀ z i, ρ - 1 ≤ clock ρ R (f i z) → δ < g z ∧ ∀ j ≠ i, clock ρ R (f j z) < ρ - 1) ∧
        ∀ z : ℕ → Z, (∀ n i, clock ρ R (f i (z n)) ≤ ρ) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ C (z ∘ ψ) := by
  have h1 : ∃ R₀, ∃ δ > 0, ∀ R ≥ R₀, ∀ z i, ρ - 1 ≤ clock ρ R (f i z) →
      δ < g z ∧ ∀ j ≠ i, clock ρ R (f j z) < ρ - 1 := by
    by_contra! hc
    choose R hR z i hi hz using fun n : ℕ => hc n (1 / (n + 1)) (by positivity)
    obtain ⟨ψ, hψ, h2⟩ := h z
    have hR' : Tendsto (fun n => R (ψ n) - ρ) atTop atTop := tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_mono hR tendsto_natCast_atTop_atTop).comp hψ.tendsto_atTop)
    obtain ⟨-, r, hr⟩ | ⟨k, τ, hτ, r, δ, hδ, hr⟩ := h2
    · obtain ⟨n, hn, hn'⟩ := (hr.and (hR'.eventually_ge_atTop r)).exists
      have := hi (ψ n)
      rw [clock_eq_zero fun t ht => hn _ t (hn'.trans ht)] at this
      linarith
    · have h2 : ∀ᶠ n in atTop, 1 / ((ψ n : ℝ) + 1) < δ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually_lt_const hδ
      obtain ⟨n, ⟨h3, hn, -, -⟩, hn', h4⟩ :=
        (hr.and ((hR'.eventually_ge_atTop r).and h2)).exists
      have h5 {j : ι} (hj : j ≠ k) : clock ρ (R (ψ n)) (f j (z (ψ n))) = 0 :=
        clock_eq_zero fun t ht => hn j hj t (hn'.trans ht)
      obtain ⟨j, hj, hj'⟩ := hz (ψ n) (h4.trans h3)
      have hik : i (ψ n) = k := by
        by_contra hik
        have := hi (ψ n)
        rw [h5 hik] at this
        linarith
      rw [h5 (hik ▸ hj)] at hj'
      linarith
  have h2 : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ z : ℕ → Z, (∀ n i, clock ρ R (f i (z n)) ≤ ρ) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ C (z ∘ ψ) := by
    by_contra! hc
    choose R hR z hz hC using fun n : ℕ => hc n
    -- in each of the sequences there is a solution which is late
    have h3 (n : ℕ) : ∃ y i T, (∀ i, clock ρ (R n) (f i y) ≤ ρ) ∧ 2 * R n + n ≤ T ∧
        f i y T = 1 := by
      obtain ⟨ψ, hψ, ⟨h3, -⟩ | ⟨i, τ, hτ, r, δ, -, hr⟩⟩ := h (z n)
      · exact absurd h3 (hC n ψ hψ)
      · obtain ⟨m, ⟨-, -, -, hm⟩, hm'⟩ :=
          (hr.and (hτ.eventually_ge_atTop (max r (2 * R n + n) + r))).exists
        exact ⟨z n (ψ m), i, τ m - r, hz n (ψ m), by linarith [le_max_right r (2 * R n + n)],
          hm _ (by linarith [le_max_left r (2 * R n + n)]) le_rfl⟩
    choose y i T hy hT hT' using h3
    obtain ⟨ψ, hψ, h3⟩ := h y
    have h4 : Tendsto (fun n => R (ψ n)) atTop atTop :=
      (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop).comp hψ.tendsto_atTop
    have h5 (r : ℝ) : ∀ᶠ n in atTop, r ≤ T (ψ n) := by
      filter_upwards [h4.eventually_ge_atTop r, h4.eventually_ge_atTop 0] with n hn hn'
      linarith [hT (ψ n), (ψ n).cast_nonneg (α := ℝ)]
    obtain ⟨-, r, hr⟩ | ⟨k, τ, hτ, r, δ, hδ, hr⟩ := h3
    · obtain ⟨n, hn, hn'⟩ := (hr.and (h5 r)).exists
      exact zero_ne_one ((hn _ _ hn').symm.trans (hT' (ψ n)))
    · obtain ⟨n, ⟨⟨-, h6, h7, h8⟩, h5⟩, h9⟩ :=
        ((hr.and (h5 r)).and (h4.eventually_ge_atTop (max r (2 * r) + ρ))).exists
      have hik : i (ψ n) = k := by
        by_contra hik
        exact zero_ne_one ((h6 _ hik _ h5).symm.trans (hT' (ψ n)))
      have h10 : T (ψ n) < τ n + r := by
        by_contra! h10
        exact zero_ne_one ((hik ▸ h7 _ h10).symm.trans (hT' (ψ n)))
      have h11 : 2 * (ρ - 1) ≤ clock ρ (R (ψ n)) (f k (y (ψ n))) :=
        le_clock (by linarith) fun t ht ht' => h8 t (by linarith [le_max_left r (2 * r)]) (by
          linarith [le_max_right r (2 * r), hT (ψ n), (ψ n).cast_nonneg (α := ℝ)])
      linarith [hy (ψ n) k]
  obtain ⟨R₀, δ, hδ, h1⟩ := h1
  obtain ⟨R₁, h2⟩ := h2
  exact ⟨max R₀ R₁, δ, hδ, fun R hR => ⟨h1 R ((le_max_left _ _).trans hR),
    h2 R ((le_max_right _ _).trans hR)⟩⟩

end FurtherProofs.InstantonKnot
