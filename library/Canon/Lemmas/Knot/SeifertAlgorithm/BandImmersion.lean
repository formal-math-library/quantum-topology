/-
The parametrisation of the band model is an immersion.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.BandFunctions

/-!
# The parametrisation of the band model is an immersion

The differential of the parametrisation `(u, t) ↦ (u ρ(t u) / ρ u, t u, Z u + t g u)` of the band
model is injective at every point with `|u| < 3/4`: in the middle part `|u| < 1/2` because
`u / ρ u` has a positive derivative and `g` is positive, and outside because the derivative of
`Z` does not vanish there.

## Main statements

* `Knot.SeifertAlgorithm.injective_fderiv_bandMap`.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm

/-- At every point `x` the function `expNegInvGlue` has the derivative `expNegInvGlue x / x²`. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The derivative `d` of the bump of the band model at `u` satisfies `u d ≤ 0`, and it vanishes
for `1/2 ≤ |u|`. -/
theorem exists_hasDerivAt_bandBump (u : ℝ) :
    ∃ d, HasDerivAt bandBump d u ∧ 0 ≤ -(u * d) ∧ (1 / 2 ≤ |u| → d = 0) := by
  have h1 : HasDerivAt (fun u : ℝ => 1 / 4 - u ^ 2) (-(2 * u)) u :=
    ((hasDerivAt_pow 2 u).const_sub (1 / 4)).congr_deriv (by norm_num)
  have h2 := ((hasDerivAt_expNegInvGlue (1 / 4 - u ^ 2)).comp u h1).div_const 4
  refine ⟨_, h2, ?_, fun hu => ?_⟩
  · have h3 := expNegInvGlue.nonneg (1 / 4 - u ^ 2)
    have h4 : 0 ≤ (1 / 4 - u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 / 4 - u ^ 2) := by positivity
    nlinarith [mul_nonneg h4 (sq_nonneg u)]
  · have h : 1 / 4 - u ^ 2 ≤ 0 := by
      have := abs_nonneg u
      nlinarith [sq_abs u]
    rw [expNegInvGlue.zero_of_nonpos h]
    simp

/-- The derivative of the mean height of the band model does not vanish for `0 < |u| < 3/4`. -/
theorem exists_hasDerivAt_bandHeight {u : ℝ} (h0 : u ≠ 0) (hu : |u| < 3 / 4) :
    ∃ d, HasDerivAt bandHeight d u ∧ d ≠ 0 := by
  have h1 : HasDerivAt (fun u : ℝ => 9 / 16 - u ^ 2) (-(2 * u)) u :=
    ((hasDerivAt_pow 2 u).const_sub (9 / 16)).congr_deriv (by norm_num)
  have h2 := ((hasDerivAt_expNegInvGlue (9 / 16 - u ^ 2)).comp u h1).div_const 2
  refine ⟨_, h2, ?_⟩
  have h : 0 < 9 / 16 - u ^ 2 := by
    have := abs_nonneg u
    nlinarith [sq_abs u]
  have h3 := expNegInvGlue.pos_of_pos h
  have h4 : 0 < (9 / 16 - u ^ 2)⁻¹ ^ 2 * expNegInvGlue (9 / 16 - u ^ 2) := by positivity
  have h5 : (9 / 16 - u ^ 2)⁻¹ ^ 2 * expNegInvGlue (9 / 16 - u ^ 2) * -(2 * u) ≠ 0 :=
    mul_ne_zero h4.ne' (by simpa using h0)
  exact div_ne_zero h5 (by norm_num)

/-- The derivative of `u / ρ u` is positive for `|u| < 1/2`. -/
theorem exists_hasDerivAt_div_bandRho (u : ℝ) :
    ∃ d, HasDerivAt (fun u => u / bandRho u) d u ∧ (|u| < 1 / 2 → 0 < d) := by
  obtain ⟨dg, hdg, hdg1, -⟩ := exists_hasDerivAt_bandBump u
  have hρ : HasDerivAt bandRho (deriv bandRho u) u :=
    (contDiff_bandRho.differentiable (by norm_num) u).hasDerivAt
  have hpos := bandRho_pos u
  have h1 := (hasDerivAt_id u).div hρ hpos.ne'
  refine ⟨_, h1, fun hu => ?_⟩
  have h2 : HasDerivAt (fun u => bandRho u ^ 2) (2 * bandRho u * deriv bandRho u) u :=
    (hρ.pow 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun u => bandRho u ^ 2) (2 * u + dg) u := by
    have h4 : (fun u => bandRho u ^ 2) = fun u => u ^ 2 + bandBump u := funext bandRho_sq
    rw [h4]
    exact ((hasDerivAt_pow 2 u).add hdg).congr_deriv (by norm_num)
  have h5 := h2.unique h3
  have h6 := bandBump_pos hu
  have h7 := bandRho_sq u
  refine div_pos ?_ (by positivity)
  simp only [id, one_mul]
  have h8 : bandRho u * (bandRho u - u * deriv bandRho u) = bandBump u - u * dg / 2 := by
    linear_combination h7 - (u / 2) * h5
  have h9 : 0 < bandRho u * (bandRho u - u * deriv bandRho u) := by
    rw [h8]
    linarith
  exact (mul_pos_iff_of_pos_left hpos).1 h9

/-- The differential of the parametrisation of the band model is injective off the two short
sides of the rectangle of parameters. -/
theorem injective_fderiv_bandMap {w : ℝ × ℝ} (hw : |w.1| < 3 / 4) :
    Function.Injective (fderiv ℝ bandMap w) := by
  obtain ⟨u, t⟩ := w
  have hu : |u| < 3 / 4 := hw
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hΦ : HasFDerivAt bandMap (fderiv ℝ bandMap (u, t)) (u, t) :=
    (contDiff_bandMap.differentiable (by norm_num) _).hasFDerivAt
  have hco : ∀ i : Fin 3, HasFDerivAt (fun w => bandMap w i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (fderiv ℝ bandMap (u, t))) (u, t) :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp (u, t) hΦ
  obtain ⟨dg, hdg, -, hdg2⟩ := exists_hasDerivAt_bandBump u
  obtain ⟨dX, hdX, hdX1⟩ := exists_hasDerivAt_div_bandRho u
  have hρ : HasDerivAt bandRho (deriv bandRho (t * u)) (t * u) :=
    (contDiff_bandRho.differentiable (by norm_num) _).hasDerivAt
  have hZ : HasDerivAt bandHeight (deriv bandHeight u) u :=
    (contDiff_bandHeight.differentiable (by norm_num) _).hasDerivAt
  have hfst : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.2 * w.1)
      (t • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, t) :=
    hsnd.mul hfst
  have hA : HasFDerivAt (fun w : ℝ × ℝ => w.1 / bandRho w.1)
      (dX • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) :=
    hdX.comp_hasFDerivAt (f := fun w : ℝ × ℝ => w.1) (u, t) hfst
  have hB : HasFDerivAt (fun w : ℝ × ℝ => bandRho (w.2 * w.1))
      (deriv bandRho (t * u) •
        (t • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, t) :=
    hρ.comp_hasFDerivAt (f := fun w : ℝ × ℝ => w.2 * w.1) (u, t) h1
  have hC : HasFDerivAt (fun w : ℝ × ℝ => bandHeight w.1)
      (deriv bandHeight u • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) :=
    hZ.comp_hasFDerivAt (f := fun w : ℝ × ℝ => w.1) (u, t) hfst
  have hD : HasFDerivAt (fun w : ℝ × ℝ => bandBump w.1)
      (dg • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, t) :=
    hdg.comp_hasFDerivAt (f := fun w : ℝ × ℝ => w.1) (u, t) hfst
  have h0 : HasFDerivAt (fun w : ℝ × ℝ => w.1 / bandRho w.1 * bandRho (w.2 * w.1))
      ((u / bandRho u) • (deriv bandRho (t * u) •
          (t • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        bandRho (t * u) • (dX • ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, t) :=
    hA.mul hB
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => bandHeight w.1 + w.2 * bandBump w.1)
      (deriv bandHeight u • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (t • (dg • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          bandBump u • ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, t) :=
    hC.add (hsnd.mul hD)
  have h0' : HasFDerivAt (fun w : ℝ × ℝ => bandMap w 0)
      ((u / bandRho u) • (deriv bandRho (t * u) •
          (t • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        bandRho (t * u) • (dX • ContinuousLinearMap.fst ℝ ℝ ℝ)) (u, t) := by
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    show bandMap w 0 = w.1 / bandRho w.1 * bandRho (w.2 * w.1)
    rw [bandMap_apply_zero]
    ring
  obtain ⟨a, b⟩ := v
  have e1 : t * a + u * b = 0 := by
    have h := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (a, b)) ((hco 1).unique h1)
    simp only [ContinuousLinearMap.comp_apply, hv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, map_zero] at h
    exact h.symm
  have e0 : u / bandRho u * (deriv bandRho (t * u) * (t * a + u * b)) +
      bandRho (t * u) * (dX * a) = 0 := by
    have h := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (a, b)) ((hco 0).unique h0')
    simp only [ContinuousLinearMap.comp_apply, hv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, map_zero] at h
    exact h.symm
  have e2 : deriv bandHeight u * a + (t * (dg * a) + bandBump u * b) = 0 := by
    have h := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (a, b)) ((hco 2).unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, map_zero] at h
    exact h.symm
  rw [e1, mul_zero, mul_zero, zero_add] at e0
  have e0' : dX * a = 0 := (mul_eq_zero.1 e0).resolve_left (bandRho_pos _).ne'
  have ha : a = 0 := by
    rcases lt_or_ge |u| (1 / 2) with h | h
    · exact (mul_eq_zero.1 e0').resolve_left (hdX1 h).ne'
    · have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at h
        norm_num at h
      obtain ⟨dZ, hdZ, hdZ0⟩ := exists_hasDerivAt_bandHeight hu0 hu
      rw [hZ.unique hdZ, hdg2 h, bandBump_eq_zero h] at e2
      simp only [zero_mul, mul_zero, add_zero] at e2
      exact (mul_eq_zero.1 e2).resolve_left hdZ0
  have hb : b = 0 := by
    rw [ha] at e1 e2
    rcases lt_or_ge |u| (1 / 2) with h | h
    · have h3 : bandBump u * b = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left (bandBump_pos h).ne'
    · have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at h
        norm_num at h
      have h3 : u * b = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hu0
  rw [ha, hb]
  rfl

end Knot.SeifertAlgorithm
