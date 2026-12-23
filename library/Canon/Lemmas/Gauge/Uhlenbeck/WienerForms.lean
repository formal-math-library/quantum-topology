/-
Smooth periodic forms as elements of the Wiener algebras, and the Leibniz rule there.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Slice
import Canon.Lemmas.Gauge.Uhlenbeck.TorusEnergy
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth periodic functions in the Wiener algebras

A smooth periodic function is an element of every Wiener algebra through its coefficients; for a
Coulomb form `Δ⁻¹ d⋆` of these elements vanishes, and conversely elements with all masses finite
and divergence free coefficients give Coulomb forms.

## Main results

* `Gauge.Uhlenbeck.Wiener.ofSmooth`, `Gauge.Uhlenbeck.Wiener.eval_ofSmooth`: the element of a
  smooth periodic function and its values.
* `Gauge.Uhlenbeck.Wiener.invDiv_ofSmooth_eq_zero`: Coulomb forms are in the kernel of `invDiv`.
* `Gauge.Uhlenbeck.Wiener.deriv_mul`: the Leibniz rule.
* `Gauge.Uhlenbeck.Wiener.sum_pd_series_eq_zero`: divergence free coefficients give divergence
  free series.
-/

noncomputable section

namespace Gauge.Uhlenbeck.Wiener

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- The Leibniz rule for the derivative in the Wiener algebras. -/
theorem deriv_mul {s : ℕ} (i : Fin 4) (f g : Wiener 𝔹 (s + 1)) :
    deriv i (f * g) = deriv i f * incl g + incl f * deriv i g := by
  refine eval_ext fun x => ?_
  have h := (hasDerivAt_eval_line i f x).mul (hasDerivAt_eval_line i g x)
  have h2 := (hasDerivAt_eval_line i (f * g) x).unique
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => eval_mul _ f g))
  rw [map_add, eval_mul, eval_mul, eval_incl, eval_incl, h2]
  simp

variable [FiniteDimensional ℂ 𝔹]

/-- A smooth periodic function as an element of the Wiener algebra of weight `s`. -/
def ofSmooth (s : ℕ) (f : (Fin 4 → ℝ) → 𝔹) (hf : SmoothPeriodic f) : Wiener 𝔹 s :=
  mk s (fcoeff f) (mass_fcoeff_ne_top hf s)

theorem coef_ofSmooth (s : ℕ) {f : (Fin 4 → ℝ) → 𝔹} (hf : SmoothPeriodic f) :
    coef (ofSmooth s f hf) = fcoeff f :=
  coef_mk _ _

/-- The element of a smooth periodic function has its values. -/
theorem eval_ofSmooth (s : ℕ) {f : (Fin 4 → ℝ) → 𝔹} (hf : SmoothPeriodic f) (x : Fin 4 → ℝ) :
    eval x (ofSmooth s f hf) = f x := by
  rw [eval_apply, coef_ofSmooth, series_fcoeff hf]

/-- `Δ⁻¹ d⋆` of a Coulomb form vanishes. -/
theorem invDiv_ofSmooth_eq_zero {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i))
    (hdiv : ∀ x, div a x = 0) :
    invDiv (fun i => incl (ofSmooth 1 (a i) (ha i))) = (0 : Wiener 𝔹 1) := by
  ext n
  simp only [coef_invDiv, coef_incl, coef_ofSmooth, coef_zero, Pi.zero_apply]
  have h : ∑ i, derivSymbol i n • fcoeff (a i) n = 0 := by
    calc ∑ i, derivSymbol i n • fcoeff (a i) n = ∑ i, fcoeff (pd i (a i)) n :=
          Finset.sum_congr rfl fun i _ => (fcoeff_pd (ha i) i n).symm
      _ = fcoeff (fun x => ∑ i, pd i (a i) x) n :=
          (fcoeff_sum _ (fun i => ((ha i).pd i).continuous) n).symm
      _ = 0 := by
          rw [show (fun x => ∑ i, pd i (a i) x) = fun _ => (0 : 𝔹) from funext hdiv, fcoeff_const]
          simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp [invDivSymbol]
  · set K : ℂ := -(1 / ((2 * Real.pi) ^ 2 * ∑ j, (n j : ℂ) ^ 2)) with hK
    have hsym : ∀ i, invDivSymbol i n = K * derivSymbol i n := fun i => by
      simp only [invDivSymbol, derivSymbol, hK]
      have hne : (∑ j, (n j : ℂ) ^ 2) ≠ 0 := by
        have hpos : (0 : ℝ) < ∑ j, (n j : ℝ) ^ 2 :=
          lt_of_lt_of_le (by positivity [norm_pos_iff.2 hn]) (sq_norm_le_sum_sq n)
        exact_mod_cast hpos.ne'
      push_cast
      field_simp [Real.pi_ne_zero]
    simp only [hsym, mul_smul, ← Finset.smul_sum, h, smul_zero]

/-- The partial derivative of the function of an element is the function of its derivative. -/
theorem pd_eval {s : ℕ} {u : Wiener 𝔹 (s + 1)} (hu : ∀ k : ℕ, mass k (coef u) ≠ ⊤) (i : Fin 4)
    (x : Fin 4 → ℝ) : pd i (fun y => eval y u) x = eval x (deriv i u) := by
  have h : (fun y => eval y u) = series (coef u) := rfl
  rw [h, pd_series hu, eval_apply, coef_deriv]
  rfl

/-- Divergence free coefficients give a divergence free series. -/
theorem sum_pd_series_eq_zero {c : Fin 4 → (Fin 4 → ℤ) → 𝔹}
    (hc : ∀ i (k : ℕ), mass k (c i) ≠ ⊤) (h : ∀ n, ∑ i, derivSymbol i n • c i n = 0)
    (x : Fin 4 → ℝ) : ∑ i, pd i (series (c i)) x = 0 := by
  have hsum : ∀ i, Summable fun n => FloerAnalysis.Beltrami.phase n x • derivSymbol i n • c i n := by
    intro i
    have hfin : mass ((0 : ℕ) : ℤ) (fun n => derivSymbol i n • c i n) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hc i 1))
        (mass_smul_le (C := 2 * NNReal.pi) (z := ((1 : ℕ) : ℤ)) (fun n => by
          rw [Nat.cast_zero, zpow_zero, one_mul, Nat.cast_one, zpow_one]
          exact nnnorm_derivSymbol_le i n) _)
    have hn : Summable fun n => ‖derivSymbol i n • c i n‖ :=
      summable_norm_of_mass_ne_top (z := ((0 : ℕ) : ℤ)) le_rfl hfin
    exact (summable_norm_smul_phase hn x).of_norm
  simp only [pd_series (hc _)]
  show ∑ i, ∑' n, FloerAnalysis.Beltrami.phase n x • derivSymbol i n • c i n = 0
  rw [← Summable.tsum_finsetSum fun i _ => hsum i]
  simp [← Finset.smul_sum, h]

end Gauge.Uhlenbeck.Wiener
