/-
The square integral of a function on a cylinder and of its derivatives is bounded by that of its
image under a nondegenerate operator.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedSolution
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus
import Canon.Lemmas.SpectralFlow.SimilarFamily

/-!
# The operator of a cylinder in square means

On functions with compact support on the cylinder the operator `∂ₛ + i ∂ₜ + A` is bounded below in
square means, if the loop `A` is nondegenerate. For the operator `L = -i ∂ₜ - A` of the circle is
symmetric and bounded below, and it does not depend on `s`, so that the product of `∂ₛ f` and `L f`
has mean zero.

## Main results

* `FarFloer.Taubes.exists_pos_le_norm_loopOperator`: the bound on the circle.
* `FarFloer.Taubes.exists_integral_sq_le`: the bound on the cylinder.
-/

open Complex EmbeddedContact.Ends Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

/-- The operator of a nondegenerate loop is bounded below. -/
theorem exists_pos_le_norm_loopOperator {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) : ∃ m, 0 < m ∧ ∀ f, m * ‖f‖ ≤ ‖loopOperator hA f‖ := by
  obtain ⟨m, hm, h⟩ := (regularOperator_loopOperator hA).exists_pos_le_norm_of_ker_le (U := ⊥)
    fun f hf => Subtype.ext (hn f (differentiable_loop f) (periodic_loop f) fun t => by
      have h := congrArg (fun g : loops => (g : ℝ → ℂ) t) hf
      rw [loopOperator_apply] at h
      have h : -I * deriv (f : ℝ → ℂ) t - A t ((f : ℝ → ℂ) t) = 0 := h
      linear_combination -h)
  exact ⟨m, hm, fun f => h f (by simp)⟩

/-- Along a path with compact support the derivative and the image under a symmetric operator are
orthogonal in the mean. -/
theorem integral_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗ[ℝ] E} (hL : L.IsSymmetric) {F F' : ℝ → E} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : Continuous F') (hc : Continuous fun s => L (F s)) (hs : HasCompactSupport F) :
    Integrable (fun s => ‖F' s‖ ^ 2 + ‖L (F s)‖ ^ 2) ∧
      ∫ s, ‖F' s - L (F s)‖ ^ 2 = ∫ s, ‖F' s‖ ^ 2 + ‖L (F s)‖ ^ 2 := by
  have hd (s : ℝ) : HasDerivAt (fun s => ⟪F s, L (F s)⟫) (2 * ⟪F' s, L (F s)⟫) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h := (hasDerivAt_iff_tendsto_slope.1 (hF s)).inner (𝕜 := ℝ) ((hc.tendsto s).mono_left
      (nhdsWithin_le_nhds (s := {s}ᶜ)) |>.add_const (L (F s)))
    rw [← two_smul ℝ (L (F s)), real_inner_smul_right] at h
    refine h.congr fun t => ?_
    rw [slope_def_module, slope_def_module, real_inner_smul_left, smul_eq_mul, inner_sub_left,
      inner_add_right, inner_add_right, ← hL (F s) (F t), real_inner_comm (F t) (L (F s))]
    ring
  have hcF : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have hsF' : HasCompactSupport F' := by
    rw [← funext fun s => (hF s).deriv]
    exact hs.deriv
  have hi : Integrable fun s => 2 * ⟪F' s, L (F s)⟫ :=
    (continuous_const.mul (hF'.inner hc)).integrable_of_hasCompactSupport
      (hsF'.mono fun s h h' => h (by simp [h']))
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hi
    ((hcF.inner hc).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun v => ⟪v, L v⟫) (inner_zero_left _)))
  have hi' : Integrable fun s => ‖F' s‖ ^ 2 + ‖L (F s)‖ ^ 2 :=
    ((hF'.memLp_of_hasCompactSupport (p := (2 : ℕ)) hsF').integrable_norm_pow two_ne_zero).add
      ((hc.memLp_of_hasCompactSupport (p := (2 : ℕ))
        (hs.comp_left (map_zero L))).integrable_norm_pow two_ne_zero)
  refine ⟨hi', ?_⟩
  rw [← sub_zero (∫ s, ‖F' s‖ ^ 2 + ‖L (F s)‖ ^ 2), ← h0, ← integral_sub hi' hi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [norm_sub_sq_real]
  ring

/-- The square integral of a function with compact support on a cylinder, and of its derivatives, is
bounded by that of its image under a nondegenerate operator. -/
theorem exists_integral_sq_le {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) :
    ∃ C : ℝ, ∀ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f → (∀ s t, f (s, t + 1) = f (s, t)) →
      (∃ R, ∀ s t, R ≤ |s| → f (s, t) = 0) →
        ∫ s : ℝ, ∫ t in (0 : ℝ)..1, ‖f (s, t)‖ ^ 2 + ‖fderiv ℝ f (s, t)‖ ^ 2 ≤
          C * ∫ s : ℝ, ∫ t in (0 : ℝ)..1,
            ‖fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + A t (f (s, t))‖ ^ 2 := by
  obtain ⟨m, hm, hmL⟩ := exists_pos_le_norm_loopOperator hA hn
  obtain ⟨K, hK, hKA⟩ := exists_norm_loopProd_le hA.contDiff hA.periodic
  refine ⟨2 + m⁻¹ ^ 2 + 2 * (1 + K * m⁻¹) ^ 2, fun f hf hp ⟨R, hR⟩ => ?_⟩
  have hu : IsPeriodicField fun s t => f (s, t) := ⟨hf, hp⟩
  have hFL (s : ℝ) := loop_timeDerivative hA hu s
  have hc {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) : Continuous hu.loop :=
    continuous_iff_continuousAt.2 fun s => (hu.hasDerivAt_loop s).continuousAt
  have hcL : Continuous fun s => loopOperator hA (hu.loop s) := by
    simp only [← sub_eq_iff_eq_add'.2 (hFL _)]
    exact (hc hu.timeDerivative).sub (hc (hu.cylinderOperator hA))
  have hs : HasCompactSupport hu.loop :=
    .of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun s hs =>
      abs_le.1 (le_of_not_ge fun h => hs (Subtype.ext (funext fun t => hR s t h)))
  obtain ⟨hi, h2⟩ := integral_norm_sub_sq_eq (isSymmetric_loopOperator hA) hu.hasDerivAt_loop
      (hc hu.timeDerivative) hcL hs
  have h1 (s : ℝ) : ∫ t in (0 : ℝ)..1, ‖f (s, t)‖ ^ 2 + ‖fderiv ℝ f (s, t)‖ ^ 2 ≤
      (2 + m⁻¹ ^ 2 + 2 * (1 + K * m⁻¹) ^ 2) *
        (‖hu.timeDerivative.loop s‖ ^ 2 + ‖loopOperator hA (hu.loop s)‖ ^ 2) := by
    have hint (g : loops) : IntervalIntegrable (fun t => ‖(g : ℝ → ℂ) t‖ ^ 2) volume 0 1 :=
      ((contDiff_loop g).continuous.norm.pow 2).intervalIntegrable 0 1
    have h2 : ‖hu.loop s‖ ≤ m⁻¹ * ‖loopOperator hA (hu.loop s)‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hm]
      exact hmL _
    have h3 : ‖loopDeriv (hu.loop s)‖ ≤ (1 + K * m⁻¹) * ‖loopOperator hA (hu.loop s)‖ := by
      have := norm_loopDeriv_le hA hKA (hu.loop s)
      have := mul_le_mul_of_nonneg_left h2 hK
      linarith
    refine (intervalIntegral.integral_mono_on zero_le_one ?_ (((hint (hu.loop s)).add
      ((hint (hu.timeDerivative.loop s)).const_mul 2)).add
        ((hint (loopDeriv (hu.loop s))).const_mul 2)) fun t _ => ?_).trans ?_
    · exact (((hf.continuous.comp (Continuous.prodMk_right s)).norm.pow 2).add
        (((hf.continuous_fderiv (by simp)).comp (Continuous.prodMk_right s)).norm.pow 2)
          ).intervalIntegrable 0 1
    · have h := FloerAnalysis.norm_clm_plane_le (fderiv ℝ f (s, t))
      rw [← (hu.hasDerivAt_fst s t).deriv, ← (hu.hasDerivAt_snd s t).deriv] at h
      have h' := sq_nonneg (‖deriv (fun s => f (s, t)) s‖ - ‖deriv (fun t => f (s, t)) t‖)
      have h'' := pow_le_pow_left₀ (norm_nonneg _) h 2
      change _ ≤ ‖f (s, t)‖ ^ 2 + 2 * ‖deriv (fun s => f (s, t)) s‖ ^ 2 +
        2 * ‖deriv (fun t => f (s, t)) t‖ ^ 2
      linarith
    · rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← norm_sq_eq_integral, ← norm_sq_eq_integral, ← norm_sq_eq_integral]
      · have h2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [mul_pow] at h2 h3
        nlinarith [sq_nonneg ‖hu.timeDerivative.loop s‖, sq_nonneg (m⁻¹), sq_nonneg (1 + K * m⁻¹),
          sq_nonneg ‖loopOperator hA (hu.loop s)‖]
      exacts [hint _, (hint _).const_mul 2, (hint _).add ((hint _).const_mul 2),
        (hint _).const_mul 2]
  have h3 (s : ℝ) : ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) + A t (f (s, t))‖ ^ 2 =
        ‖hu.timeDerivative.loop s - loopOperator hA (hu.loop s)‖ ^ 2 := by
    rw [hFL, add_sub_cancel_right, (hu.cylinderOperator hA).norm_loop_sq]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [cylinderOperator, (hu.hasDerivAt_fst s t).deriv, (hu.hasDerivAt_snd s t).deriv]
  simp only [h3]
  rw [h2, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun s => intervalIntegral.integral_nonneg zero_le_one
    fun t _ => by positivity) (hi.const_mul _) (.of_forall h1)

end FarFloer.Taubes
