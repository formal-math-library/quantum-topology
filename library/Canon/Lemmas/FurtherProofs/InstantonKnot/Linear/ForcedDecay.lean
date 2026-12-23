/-
Exponential decay of paths in an inner product space with a right side which decays.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathWeights
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential decay of paths with a right side

Square integrable paths which solve `u' = - D u` up to small multiples of `u` and a term which
decays exponentially decay in the mean.  The term is a multiple of the solution of a further
equation of this kind, so this follows from the decay without it.

## Main result

* `FurtherProofs.InstantonKnot.exists_integral_le_exp_of_add`
-/

open Module MeasureTheory Set

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A symmetric operator together with the multiplication by a number. -/
private theorem exists_isNormalPair {D : End ℝ S} (hD : D.IsSymmetric) {b : ℝ} (hb : 0 < b)
    (h : ∀ v, b * ‖v‖ ≤ ‖D v‖) : ∃ D' : End ℝ (WithLp 2 (S × ℝ)), IsNormalPair D' D' b ∧
      ∀ v x, D' (WithLp.toLp 2 (v, x)) = WithLp.toLp 2 (D v, b * x) := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (S × ℝ)).symm.toLinearMap ∘ₗ D.prodMap (b • LinearMap.id) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (S × ℝ)).toLinearMap, isNormalPair_of_isSymmetric ?_ ?_,
      fun _ _ => rfl⟩
  · intro v w
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    refine congrArg₂ (· + ·) (hD v.fst w.fst) ?_
    show inner ℝ (b • v.snd) w.snd = inner ℝ v.snd (b • w.snd)
    rw [real_inner_smul_left, real_inner_smul_right]
  · intro v
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (h v.fst) 2
    · show _ ≤ ‖b • v.snd‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg hb.le, mul_pow]

/-- **Exponential decay** of paths which solve `u' = - D u` up to small multiples of `u` and a term
which decays. -/
theorem exists_integral_le_exp_of_add {D : End ℝ S} (hD : D.IsSymmetric) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖D v‖) {u u' : ℝ → S} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : Continuous u') (hDu : Continuous fun t => D (u t)) (hi : Integrable fun t => ‖u t‖ ^ 2)
    {δ K : ℝ} (hδ : 0 < δ) (hle : ∀ η > 0, ∃ R, ∀ t > R,
      ‖u' t + D (u t)‖ ≤ η * ‖u t‖ + K * Real.exp (-δ * t)) :
    ∃ δ' > 0, ∃ C R : ℝ, ∀ t ≥ R, ∫ s in Ioi t, ‖u s‖ ^ 2 ≤ C * Real.exp (-δ' * t) := by
  obtain ⟨b, hb, hbc, hbδ⟩ : ∃ b > 0, b ≤ c ∧ b ≤ δ :=
    ⟨min c δ, lt_min hc hδ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨D', hD', hDv⟩ := exists_isNormalPair hD hb fun v =>
    (mul_le_mul_of_nonneg_right hbc (norm_nonneg v)).trans (h v)
  obtain ⟨C, hC⟩ := hD'.exists_integral_le_exp hb
  obtain ⟨R, hR⟩ := hle (b / 8) (by positivity)
  set L := 8 * |K| / b
  set v : ℝ → ℝ := fun t => L * Real.exp (-b * t)
  have hv (t : ℝ) : HasDerivAt v (-b * v t) t := by
    refine ((((hasDerivAt_id t).const_mul (-b)).exp).const_mul L).congr_deriv ?_
    simp only [v, id]
    ring
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hn (t : ℝ) : ‖WithLp.toLp 2 (u t, v t)‖ ^ 2 = ‖u t‖ ^ 2 + v t ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← sq_abs (v t)]
    rfl
  have hw : IntegrableOn (fun t => ‖WithLp.toLp 2 (u t, v t)‖ ^ 2) (Ioi (max R 0)) := by
    simp only [hn]
    refine hi.integrableOn.add ?_
    have h1 : (fun t => v t ^ 2) = fun t => L ^ 2 * Real.exp (-(2 * b) * t) := by
      funext t
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h1]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (mul_pos two_pos hb)) _).const_mul _
  have h1 := hC (fun t => WithLp.toLp 2 (u t, v t)) (fun t => WithLp.toLp 2 (u' t, -b * v t))
    (max R 0) (fun t => ?_) ?_ ?_ ?_ (fun t ht => ?_) hw
  · refine ⟨b / 2, by positivity, C * Real.exp (b / 2 * max R 0) *
      ∫ s in Ioi (max R 0), ‖WithLp.toLp 2 (u s, v s)‖ ^ 2, max R 0 + 1, fun t ht => ?_⟩
    have h2 : Real.exp (-(b / 2) * (t - max R 0)) =
        Real.exp (b / 2 * max R 0) * Real.exp (-(b / 2) * t) := by
      rw [← Real.exp_add]
      ring_nf
    refine (setIntegral_mono_on hi.integrableOn (hw.mono_set (Ioi_subset_Ioi ?_))
      measurableSet_Ioi fun s _ => ?_).trans ((h1 t ht).trans_eq ?_)
    · linarith
    · rw [hn]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [h2]
      ring
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ S ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      ((hu t).prodMk (hv t))
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ S ℝ).symm.continuous.comp
      (hu'.prodMk (continuous_const.mul hvc))
  · simp only [hDv]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ S ℝ).symm.continuous.comp
      (hDu.prodMk (continuous_const.mul hvc))
  · simp only [hDv]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ S ℝ).symm.continuous.comp
      (hDu.prodMk (continuous_const.mul hvc))
  · obtain ⟨ht, ht0⟩ := max_lt_iff.1 ht
    have h2 : WithLp.toLp 2 (u' t, -b * v t) + D' (WithLp.toLp 2 (u t, v t)) =
        WithLp.toLp 2 (u' t + D (u t), (0 : ℝ)) := by
      rw [hDv, ← WithLp.toLp_add, Prod.mk_add_mk, neg_mul, neg_add_cancel]
    have h3 : |K| * Real.exp (-δ * t) ≤ b / 8 * v t := by
      have h4 : b / 8 * v t = |K| * Real.exp (-b * t) := by
        simp only [v, L]
        field_simp
      rw [h4]
      gcongr
    have h4 : 0 ≤ v t := by positivity
    rw [h2, WithLp.norm_toLp_fst]
    have h5 : ‖u t‖ ≤ ‖WithLp.toLp 2 (u t, v t)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((hn t).symm ▸ le_add_of_nonneg_right (sq_nonneg _))
    have h6 : v t ≤ ‖WithLp.toLp 2 (u t, v t)‖ := (sq_le_sq₀ h4 (norm_nonneg _)).1
      ((hn t).symm ▸ le_add_of_nonneg_left (sq_nonneg _))
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos (-δ * t)).le
    nlinarith [hR t ht]

end FurtherProofs.InstantonKnot
