/-
Oscillatory integrals that vanish for small rational combinations of phases.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Frequencies

/-!
# Rational combinations of phases

An oscillatory integral is a continuous function of the coefficients of its phase, and an analytic
one of their common factor.  So it vanishes for all coefficients if it does so for small rational
ones.

## Main results

* `FurtherProofs.MonopoleKnot.integral_cos_sin_eq_zero_of_rational`
* `FurtherProofs.MonopoleKnot.integral_cos_eq_of_rational`: two sequences of phases.
-/

open scoped Topology
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- An oscillatory integral is a continuous function of the coefficients. -/
private theorem continuous_integral_cos_sin {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {y w : ℕ → S → ℝ} {m : S → ℝ} (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    (hw : ∀ n, Integrable (w n) μ) (hm : Integrable m μ) (F : Finset ℕ) (r : ℝ) :
    Continuous fun a : ℕ → ℝ => ∫ s, m s * Real.cos (∑ n ∈ F, a n * y n s + r) -
      (∑ n ∈ F, a n * w n s) * Real.sin (∑ n ∈ F, a n * y n s + r) ∂μ := by
  have hY (a : ℕ → ℝ) : AEStronglyMeasurable (fun s => ∑ n ∈ F, a n * y n s + r) μ :=
    (Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hy n).const_mul _).add_const _
  have hW (a : ℕ → ℝ) : Integrable (fun s => ∑ n ∈ F, a n * w n s) μ :=
    integrable_finsetSum _ fun n _ => (hw n).const_mul _
  refine continuous_iff_continuousAt.2 fun a => continuousAt_of_dominated
    (bound := fun s => |m s| + ∑ n ∈ F, (|a n| + 1) * |w n s|) (.of_forall fun b => ?_) ?_
      (hm.abs.add (integrable_finsetSum _ fun n _ => (hw n).abs.const_mul _))
        (ae_of_all _ fun s => ?_)
  · exact (hm.1.mul (Real.continuous_cos.comp_aestronglyMeasurable (hY b))).sub
      ((hW b).1.mul (Real.continuous_sin.comp_aestronglyMeasurable (hY b)))
  · have h : ∀ᶠ b in 𝓝 a, ∀ n ∈ F, |b n| ≤ |a n| + 1 := by
      refine (Finset.eventually_all F).2 fun n _ => ?_
      exact ((continuous_apply n).abs.continuousAt.eventually_lt continuousAt_const
        (lt_add_one _)).mono fun _ => le_of_lt
    filter_upwards [h] with b hb
    refine ae_of_all _ fun s => (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)).trans
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n hn) (abs_nonneg _)
  · fun_prop

/-- **Oscillatory integrals with bounded phases** vanish for all combinations of the phases if they
do so for small multiples of the rational combinations. -/
theorem integral_cos_sin_eq_zero_of_rational {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {y w : ℕ → S → ℝ} {m : S → ℝ} (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    (hR : ∀ n, ∃ R, ∀ s, |y n s| ≤ R) (hw : ∀ n, Integrable (w n) μ) (hm : Integrable m μ)
    (h : ∀ c : ℕ →₀ ℚ, ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, ∀ r, ∫ s,
      m s * Real.cos (τ * c.sum (fun n b => b * y n s) + r) -
        τ * c.sum (fun n b => b * w n s) * Real.sin (τ * c.sum (fun n b => b * y n s) + r) ∂μ = 0)
    (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ s, m s * Real.cos (c.sum (fun n b => b * y n s) + r) -
      c.sum (fun n b => b * w n s) * Real.sin (c.sum (fun n b => b * y n s) + r) ∂μ = 0 := by
  choose R hR using hR
  suffices hq : ∀ q : ℕ → ℚ, ∫ s, m s * Real.cos (∑ n ∈ c.support, q n * y n s + r) -
      (∑ n ∈ c.support, q n * w n s) * Real.sin (∑ n ∈ c.support, q n * y n s + r) ∂μ = 0 from
    congrFun ((DenseRange.piMap fun _ : ℕ => Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      (continuous_integral_cos_sin hy hw hm c.support r) (continuous_const (y := 0)) (funext hq)) c
  intro q
  have h0 (n : ℕ) (hn : (if n ∈ c.support then q n else 0) ≠ 0) : n ∈ c.support :=
    by_contra fun h => hn (if_neg h)
  obtain ⟨τ₀, hτ, h1⟩ := h (Finsupp.onFinset c.support _ h0)
  have h2 (x : ℕ → S → ℝ) (s : S) : (Finsupp.onFinset c.support _ h0).sum
      (fun n b => (b : ℝ) * x n s) = ∑ n ∈ c.support, (q n : ℝ) * x n s := by
    rw [Finsupp.onFinset_sum _ fun n => by simp]
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
  simp only [h2] at h1
  have h3 := integral_cos_sin_eq_zero (R := ∑ n ∈ c.support, |(q n : ℝ)| * R n)
    (Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hy n).const_mul _) (fun s =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hR n s) (abs_nonneg _))) hm
    (integrable_finsetSum _ fun n _ => (hw n).const_mul _) hτ (fun τ hτ => h1 τ hτ r) 1
  simpa using h3

/-- The means of the cosines of the combinations of two sequences of phases agree if they do so for
small multiples of the rational combinations. -/
theorem integral_cos_eq_of_rational {S : Type*} [MeasurableSpace S] {ν : Measure S}
    [IsFiniteMeasure ν] {y z : ℕ → S → ℝ} (hy : ∀ n, Measurable (y n)) (hz : ∀ n, Measurable (z n))
    (hyR : ∀ n, ∃ R, ∀ s, |y n s| ≤ R) (hzR : ∀ n, ∃ R, ∀ s, |z n s| ≤ R)
    (h : ∀ c : ℕ →₀ ℚ, ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, ∀ r,
      ∫ s, Real.cos (τ * c.sum (fun n b => b * y n s) + r) ∂ν =
        ∫ s, Real.cos (τ * c.sum (fun n b => b * z n s) + r) ∂ν) (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ s, Real.cos (c.sum (fun n b => b * y n s) + r) ∂ν =
      ∫ s, Real.cos (c.sum (fun n b => b * z n s) + r) ∂ν := by
  have hl : MeasurableEmbedding (Sum.inl : S → S ⊕ S) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ => measurableSet_inl_image.2⟩
  have hr : MeasurableEmbedding (Sum.inr : S → S ⊕ S) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ => measurableSet_inr_image.2⟩
  set m : S ⊕ S → ℝ := Sum.elim (fun _ => 1) fun _ => -1
  have h1 {φ : (ℕ → ℝ) → ℝ} (hφ : Measurable φ) :
      ∫ s, m s * Real.cos (φ fun n => Sum.elim (y n) (z n) s) ∂(ν.map Sum.inl + ν.map Sum.inr) =
        ∫ s, Real.cos (φ fun n => y n s) ∂ν - ∫ s, Real.cos (φ fun n => z n s) ∂ν := by
    have h2 {y : ℕ → S → ℝ} (hy : ∀ n, Measurable (y n)) :
        Integrable (fun s => Real.cos (φ fun n => y n s)) ν :=
      .of_bound (Real.measurable_cos.comp (hφ.comp (measurable_pi_iff.2 hy))).aestronglyMeasurable 1
        (ae_of_all _ fun s => Real.abs_cos_le_one _)
    rw [integral_add_measure (hl.integrable_map_iff.2 ?_) (hr.integrable_map_iff.2 ?_),
      hl.integral_map, hr.integral_map]
    · simp [m, integral_neg, sub_eq_add_neg]
    · simpa [m, Function.comp_def] using h2 hy
    · simpa [m, Function.comp_def] using h2 hz
  have h3 (c : ℕ →₀ ℝ) : Measurable fun v : ℕ → ℝ => c.sum fun n b => b * v n :=
    Finset.measurable_fun_sum _ fun n _ => (measurable_pi_apply n).const_mul _
  have h4 (c : ℕ →₀ ℚ) : Measurable fun v : ℕ → ℝ => c.sum fun n b => b * v n :=
    Finset.measurable_fun_sum _ fun n _ => (measurable_pi_apply n).const_mul _
  have key := integral_cos_sin_eq_zero_of_rational (μ := ν.map Sum.inl + ν.map Sum.inr)
    (y := fun n => Sum.elim (y n) (z n)) (w := fun _ _ => 0) (m := m)
    (fun n => ((hy n).sumElim (hz n)).aestronglyMeasurable) (fun n => by
      obtain ⟨R, hR⟩ := hyR n
      obtain ⟨R', hR'⟩ := hzR n
      exact ⟨max R R', Sum.rec (fun s => (hR s).trans (le_max_left _ _)) fun s =>
        (hR' s).trans (le_max_right _ _)⟩) (fun _ => integrable_zero _ _ _)
    (.of_bound (measurable_const.sumElim measurable_const).aestronglyMeasurable 1
      (ae_of_all _ (Sum.rec (by simp [m]) (by simp [m])))) (fun c => by
      obtain ⟨τ₀, h0, h⟩ := h c
      refine ⟨τ₀, h0, fun τ hτ r => ?_⟩
      simp only [mul_zero, Finsupp.sum_fun_zero, zero_mul, sub_zero]
      exact (h1 (((h4 c).const_mul τ).add_const r)).trans (sub_eq_zero.2 (h τ hτ r))) c r
  simp only [mul_zero, Finsupp.sum_fun_zero, zero_mul, sub_zero] at key
  exact sub_eq_zero.1 ((h1 ((h3 c).add_const r)).symm.trans key)

end FurtherProofs.MonopoleKnot
