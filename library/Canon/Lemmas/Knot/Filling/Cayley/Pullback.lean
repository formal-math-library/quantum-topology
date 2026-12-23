/-
A polynomial on the ball pulled back to the Siegel domain.
-/
import Canon.Lemmas.Knot.Filling.Cayley.Chart
import Canon.Lemmas.Knot.Filling.Cayley.Rotation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Pullback under the Cayley map

For a polynomial `f` of degree `d` and a unit vector `p` with `f p ≠ 0` the function
`(i + η) ^ (d + 2) f (u (a, b))`, `u` the unitary map with `(0, -1) ↦ p`, is a polynomial in
`(ζ, η)` (`Knot.cayleyPullback`); on the closed domain it has the zeros of `f`, its `η`-derivative
at a zero is a multiple of the derivative of `f` towards `p`
(`Knot.fderiv_cayleyPullback_apply`), and it grows at least like `(1 + |η|) ^ 2` far out, slightly beyond it too
(`Knot.exists_lower_bound_cayleyPullback`).
-/

open scoped ComplexConjugate Topology ContDiff
open MvPolynomial Complex Filter Knot.TransverseCLink

noncomputable section

namespace Knot

/-- The polynomial `f` pulled back by the Cayley map followed by `unitary p`, times
`(i + η) ^ (deg f + 2)`. -/
def cayleyPullback (f : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) (x : ℂ × ℂ) : ℂ :=
  ∑ α ∈ f.support, coeff α f * (unitary p ![(√2 : ℂ) * I * x.1, I - x.2] 0) ^ α 0 *
    (unitary p ![(√2 : ℂ) * I * x.1, I - x.2] 1) ^ α 1 *
    (I + x.2) ^ (f.totalDegree + 2 - (α 0 + α 1))

variable {f : MvPolynomial (Fin 2) ℂ} {p : Fin 2 → ℂ}

/-- The pullback is the polynomial at the Cayley image, times a power of the denominator. -/
theorem cayleyPullback_eq {x : ℂ × ℂ} (hD : I + x.2 ≠ 0) :
    cayleyPullback f p x = (I + x.2) ^ (f.totalDegree + 2) * eval (unitary p (cayley x)) f := by
  have hc : cayley x = (I + x.2)⁻¹ • ![(√2 : ℂ) * I * x.1, I - x.2] := by
    funext j
    fin_cases j <;> simp [cayley, div_eq_inv_mul]
  rw [hc, unitary_smul, eval_eq', Finset.mul_sum, cayleyPullback]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α 0 + α 1 ≤ f.totalDegree := by
    refine le_trans (le_of_eq ?_) (le_totalDegree hα)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hle.trans (Nat.le_add_right _ 2))
  rw [Fin.prod_univ_two, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, he,
    Nat.add_sub_cancel_left]
  simp only [mul_pow, inv_pow, pow_add]
  field_simp

/-- The pullback is holomorphic. -/
theorem contDiff_cayleyPullback : ContDiff ℂ ∞ (cayleyPullback f p) := by
  unfold cayleyPullback unitary
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  fun_prop

/-- Zeros of the pullback are zeros of the polynomial. -/
theorem cayleyPullback_eq_zero_iff {x : ℂ × ℂ} (hD : I + x.2 ≠ 0) :
    cayleyPullback f p x = 0 ↔ eval (unitary p (cayley x)) f = 0 := by
  rw [cayleyPullback_eq hD, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]

/-- **Growth far out in the closed domain.** -/
theorem exists_lower_bound_cayleyPullback (hfp : eval p f ≠ 0) :
    ∃ c, 0 < c ∧ ∃ R, ∀ x : ℂ × ℂ, -1 / 2 ≤ halfspaceHeight x → R ≤ ‖x‖ →
      c * (1 + ‖x.2‖) ^ 2 ≤ ‖cayleyPullback f p x‖ := by
  have hcont : Continuous fun q : Fin 2 → ℂ => ‖eval (unitary p q) f‖ := by
    refine ((MvPolynomial.continuous_eval f).comp (continuous_pi fun j => ?_)).norm
    fin_cases j <;> simp [unitary] <;> fun_prop
  set c₀ := ‖eval p f‖ / 2
  have hc₀ : 0 < c₀ := half_pos (norm_pos_iff.2 hfp)
  have hev : ∀ᶠ q in 𝓝 (![0, -1] : Fin 2 → ℂ), c₀ < ‖eval (unitary p q) f‖ :=
    (hcont.tendsto _).eventually (eventually_gt_nhds (by
      show c₀ < ‖eval (unitary p ![0, -1]) f‖
      rw [unitary_apply_pole]
      exact half_lt_self (norm_pos_iff.2 hfp)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c₀ / 4, by positivity, 3 + 6 / δ ^ 2 + 2 / δ, fun x hx hR => ?_⟩
  have hh : ‖x.1‖ ^ 2 ≤ 2 * x.2.im + 1 := by
    rw [halfspaceHeight] at hx
    linarith
  have him : -1 / 2 ≤ x.2.im := by nlinarith [sq_nonneg ‖x.1‖]
  have hD : I + x.2 ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    simp at h1
    linarith
  have hη : ‖x.1‖ ^ 2 ≤ 2 * ‖x.2‖ + 1 := by
    linarith [(le_abs_self x.2.im).trans (abs_im_le_norm x.2)]
  have hnD : ‖I + x.2‖ ^ 2 = ‖x.2‖ ^ 2 + 2 * x.2.im + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring
  have hDη : ‖x.2‖ ≤ ‖I + x.2‖ := by nlinarith [norm_nonneg (I + x.2), norm_nonneg x.2]
  have hδ2 : 0 < 6 / δ ^ 2 := by positivity
  have hδ1 : 0 < 2 / δ := by positivity
  have hbig : 3 + 6 / δ ^ 2 + 2 / δ ≤ ‖x.2‖ := by
    rcases le_max_iff.1 (Prod.norm_def x ▸ hR) with h | h
    · nlinarith
    · exact h
  have hηpos : 0 < ‖x.2‖ := by linarith
  have hD1 : 1 ≤ ‖I + x.2‖ := by linarith
  have hb : ‖cayley x 1 - -1‖ < δ := by
    rw [sub_neg_eq_add, add_comm, one_add_cayley_one hD, norm_div, norm_mul, norm_I, mul_one,
      RCLike.norm_ofNat, div_lt_iff₀ (zero_lt_one.trans_le hD1)]
    have h1 : 2 < δ * ‖x.2‖ := by
      have : 2 / δ < ‖x.2‖ := by linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    nlinarith
  have ha : ‖cayley x 0‖ < δ := by
    have h1 : 6 < δ ^ 2 * ‖x.2‖ := by
      have : 6 / δ ^ 2 < ‖x.2‖ := by linarith
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have h2 : ‖cayley x 0‖ ^ 2 * ‖I + x.2‖ ^ 2 = 2 * ‖x.1‖ ^ 2 := by
      simp only [cayley, Matrix.cons_val_zero, norm_div, norm_mul, norm_I, mul_one, div_pow,
        mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
      rw [div_mul_cancel₀]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 hD)
    have h3 : ‖cayley x 0‖ ^ 2 * ‖x.2‖ < δ ^ 2 * ‖x.2‖ := by
      refine lt_of_mul_lt_mul_right ?_ hηpos.le
      calc ‖cayley x 0‖ ^ 2 * ‖x.2‖ * ‖x.2‖ ≤ ‖cayley x 0‖ ^ 2 * ‖I + x.2‖ ^ 2 := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hDη 2) (sq_nonneg _)
        _ ≤ 6 * ‖x.2‖ := by linarith
        _ < δ ^ 2 * ‖x.2‖ * ‖x.2‖ := mul_lt_mul_of_pos_right h1 hηpos
    exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).1 (lt_of_mul_lt_mul_right h3 hηpos.le)
  have hdist : dist (cayley x) ![0, -1] < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j
    fin_cases j
    · simpa [dist_eq_norm] using ha
    · simpa [dist_eq_norm] using hb
  rw [cayleyPullback_eq hD, norm_mul, norm_pow]
  calc c₀ / 4 * (1 + ‖x.2‖) ^ 2 ≤ c₀ / 4 * (2 * ‖I + x.2‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
    _ = ‖I + x.2‖ ^ 2 * c₀ := by ring
    _ ≤ ‖I + x.2‖ ^ (f.totalDegree + 2) * ‖eval (unitary p (cayley x)) f‖ :=
        mul_le_mul (pow_le_pow_right₀ hD1 (Nat.le_add_left 2 _)) (hball hdist).le hc₀.le
          (by positivity)

/-- **The `η`-derivative at a zero.** -/
theorem fderiv_cayleyPullback_apply {x : ℂ × ℂ} (hD : I + x.2 ≠ 0)
    (h0 : eval (unitary p (cayley x)) f = 0) :
    fderiv ℂ (cayleyPullback f p) x (0, 1) = -(I + x.2) ^ (f.totalDegree + 1) *
      differential f (unitary p (cayley x)) (unitary p (cayley x) - p) := by
  let c : ℝ → ℂ × ℂ := fun s => (x.1, x.2 + s)
  have hc0 : c 0 = x := by simp [c]
  have hs : HasDerivAt (fun s : ℝ => x.2 + (s : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add x.2)
  have hc : HasDerivAt c (0, 1) 0 := (hasDerivAt_const _ _).prodMk hs
  have hlhs : HasDerivAt (cayleyPullback f p ∘ c) (fderiv ℂ (cayleyPullback f p) x (0, 1)) 0 :=
    (((contDiff_cayleyPullback (f := f) (p := p)).differentiable (by simp) x).hasFDerivAt
      |>.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hD' : I + (c 0).2 ≠ 0 := by rwa [hc0]
  have hq : HasDerivAt (fun s => cayley (c s))
      ((-(I + x.2)⁻¹) • (cayley x - ![0, -1])) 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · refine ((hasDerivAt_const (0 : ℝ) ((√2 : ℂ) * I * x.1)).div (hs.const_add I)
        hD').congr_deriv ?_
      simp [cayley]
      field_simp
    · refine ((hs.const_sub I).div (hs.const_add I) hD').congr_deriv ?_
      simp [cayley]
      field_simp
      ring
  have hu : HasDerivAt (fun s => unitary p (cayley (c s)))
      ((-(I + x.2)⁻¹) • (unitary p (cayley x) - p)) 0 := by
    have hj := hasDerivAt_pi.1 hq
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · refine (((hj 0).const_mul (-conj (p 1))).sub ((hj 1).const_mul (p 0))).congr_deriv ?_
      simp [unitary, Matrix.vecHead, Matrix.vecTail]
      ring
    · refine (((hj 0).const_mul (conj (p 0))).sub ((hj 1).const_mul (p 1))).congr_deriv ?_
      simp [unitary, Matrix.vecHead, Matrix.vecTail]
      ring
  have hrhs := ((hs.const_add I).pow (f.totalDegree + 2)).mul (RootLink.hasDerivAt_eval f hu)
  rw [hc0, differential_smul, h0, mul_zero, zero_add] at hrhs
  simp only [Complex.ofReal_zero, add_zero, Pi.pow_apply] at hrhs
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), I + (c s).2 ≠ 0 :=
    (hs.const_add I).continuousAt.eventually_ne (by simpa using hD)
  rw [hlhs.unique (hrhs.congr_of_eventuallyEq (by
    filter_upwards [hne] with s hs' using cayleyPullback_eq hs'))]
  rw [pow_succ _ (f.totalDegree + 1)]
  field_simp

end Knot

end
