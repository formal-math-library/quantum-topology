/-
A power of the complex coordinate changed to a function with simple zeros.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A function with simple zeros

In a small disc the power `z ^ n` is changed to a polynomial with `n` simple zeros.

## Main results

* `HeegaardFloer.SphereSplicing.exists_simpleZeros`: the function.
-/

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

/-- **Simple zeros.** The power `z ^ n` is changed in a small disc to a function with `n` simple
zeros, which is holomorphic near them. -/
theorem exists_simpleZeros (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (f : ℂ → ℂ) (a : Fin n → ℂ), ContDiff ℝ ∞ f ∧ Function.Injective a ∧ (∀ k, ‖a k‖ < r) ∧
      (∀ z, 2 * r ≤ ‖z‖ → f z = z ^ n) ∧ (∀ z, f z = 0 ↔ z ∈ range a) ∧
      DifferentiableOn ℂ f (ball 0 r) ∧ ∀ k, deriv f (a k) ≠ 0 := by
  -- the polynomial with the zeros `ε k`
  let P : ℝ → ℂ → ℂ := fun ε z => ∏ k : Fin n, (z - ε * (k : ℕ))
  have hPc : Continuous fun x : ℝ × ℂ => P x.1 x.2 := by fun_prop
  have hP0 : ∀ z, P 0 z = z ^ n := fun z => by simp [P]
  let K : Set ℂ := closedBall 0 (2 * r) \ ball 0 r
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, ‖P ε z - z ^ n‖ < ‖z ^ n‖ := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => hz.2 (h ▸ mem_ball_self hr)
    refine (ContinuousAt.eventually_lt (f := fun x : ℝ × ℂ => ‖P x.1 x.2 - x.2 ^ n‖)
      (g := fun x => ‖x.2 ^ n‖) ?_ ?_ ?_)
    · exact (hPc.sub (continuous_snd.pow n)).norm.continuousAt
    · exact (continuous_snd.pow n).norm.continuousAt
    · simp [hP0, hz0]
  have hev' : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * n < r :=
    ContinuousAt.eventually_lt (f := fun ε : ℝ => |ε| * n) (g := fun _ => r) (by fun_prop)
      continuousAt_const (by simpa using hr)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hev.and hev')).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε0 : (0 : ℝ) < ε := hε
  let χ : ContDiffBump (0 : ℂ) := ⟨r, 2 * r, hr, by linarith⟩
  let a : Fin n → ℂ := fun k => ε * (k : ℕ)
  have ha : Function.Injective a := fun k l h => by
    have h3 : ((k : ℕ) : ℂ) = (l : ℕ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε0.ne') h
    exact Fin.ext (by exact_mod_cast h3)
  have har : ∀ k, ‖a k‖ < r := fun k => by
    rw [norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h2
    exact_mod_cast k.2.le
  have hPa : ∀ z, P ε z = 0 ↔ z ∈ range a := fun z => by
    simp only [P, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, mem_range, a]
    exact exists_congr fun k => eq_comm
  let f : ℂ → ℂ := fun z => z ^ n + (χ z : ℂ) * (P ε z - z ^ n)
  have hf1 : ∀ z ∈ closedBall (0 : ℂ) r, f z = P ε z := fun z hz => by
    have h3 : χ z = 1 := χ.one_of_mem_closedBall hz
    simp [f, h3]
  have hf0 : ∀ z, 2 * r ≤ ‖z‖ → f z = z ^ n := fun z hz => by
    have h3 : χ z = 0 := χ.zero_of_le_dist (by simpa using hz)
    simp [f, h3]
  have hPd : Differentiable ℂ (P ε) := by fun_prop
  refine ⟨f, a, ?_, ha, har, hf0, fun z => ?_, ?_, fun k => ?_⟩
  · have hP : ContDiff ℝ ∞ (P ε) := by
      refine contDiff_prod fun k _ => by fun_prop
    exact (contDiff_id.pow n).add ((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul
      (hP.sub (contDiff_id.pow n)))
  · rcases lt_or_ge ‖z‖ r with hz | hz
    · rw [hf1 z (by simpa using hz.le), hPa]
    · have hzr : z ∉ range a := by
        rintro ⟨k, rfl⟩
        exact absurd (har k) hz.not_gt
      refine iff_of_false (fun h => ?_) hzr
      rcases le_or_gt (2 * r) ‖z‖ with hz' | hz'
      · rw [hf0 z hz'] at h
        have h3 := eq_zero_of_pow_eq_zero h
        rw [h3, norm_zero] at hz
        exact absurd hr hz.not_gt
      · have h3 := h1 z ⟨by simpa using hz'.le, by simpa using hz⟩
        have h4 : ‖z ^ n‖ = ‖(χ z : ℂ) * (P ε z - z ^ n)‖ :=
          (congrArg norm (eq_neg_of_add_eq_zero_left h)).trans (norm_neg _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg] at h4
        exact absurd h4 (ne_of_gt (lt_of_le_of_lt
          (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) h3))
  · exact hPd.differentiableOn.congr fun z hz => hf1 z (ball_subset_closedBall hz)
  · have h3 : f =ᶠ[𝓝 (a k)] P ε := by
      filter_upwards [isOpen_ball.mem_nhds (show a k ∈ ball (0 : ℂ) r by simpa using har k)]
        with z hz using hf1 z (ball_subset_closedBall hz)
    -- the other factors do not vanish at the zero
    let Q : ℂ → ℂ := fun z => ∏ l ∈ Finset.univ.erase k, (z - ε * ((l : Fin n) : ℕ))
    have hQ : HasDerivAt Q (deriv Q (a k)) (a k) :=
      (show Differentiable ℂ Q by fun_prop).differentiableAt.hasDerivAt
    have h4 := ((hasDerivAt_id (a k)).sub_const (a k)).mul hQ
    have h5 : P ε = (fun z => id z - a k) * Q := funext fun z =>
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    rw [h3.deriv_eq, h5, h4.deriv, one_mul, id, sub_self, zero_mul, add_zero]
    exact Finset.prod_ne_zero_iff.2 fun l hl =>
      sub_ne_zero.2 fun h => (Finset.mem_erase.1 hl).1 (ha h.symm)

end HeegaardFloer.SphereSplicing
