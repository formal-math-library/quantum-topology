/-
The a priori inequality of the model system on the half-space.
-/
import Canon.Lemmas.Analysis.NahmPole.CollarEstimate
import Canon.Lemmas.FurtherTheorems.NahmPole.ModelAnnihilator

/-!
# The a priori inequality of the model system

For a system with constant coefficients the collar inequality extends to all test functions of
the half-space `t > 0` with the same constant, by a dilation that moves the support into the collar.

## Main results

* `FurtherTheorems.NahmPole.exists_model_estimate`: the inequality.
-/

open MeasureTheory Set Filter Topology NahmPole Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherTheorems.NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]
  {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → F →L[ℝ] F}

omit [InnerProductSpace ℝ F] in
/-- Weighted integrals of squares under a dilation. -/
theorem integral_weight_comp_smul {w : E → F} (hw : ∀ x, ¬0 < t x → w x = 0) (p : ℝ) {R : ℝ}
    (hR : 0 < R) : ∫ x, t x ^ p * ‖w (R • x)‖ ^ 2 ∂μ =
      R ^ (-p) * (R ^ Module.finrank ℝ E)⁻¹ * ∫ x, t x ^ p * ‖w x‖ ^ 2 ∂μ := by
  have h := Measure.integral_comp_smul μ (fun x => t x ^ p * ‖w x‖ ^ 2) R
  rw [abs_of_pos (by positivity), smul_eq_mul] at h
  rw [mul_assoc, ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : 0 < t x
  · simp only [map_smul, smul_eq_mul, Real.mul_rpow hR.le hx.le]
    rw [Real.rpow_neg hR.le, ← mul_assoc, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hR p).ne']
  · simp [hw (R • x) (by simpa [hR] using hx)]

variable {G : ι → ι → ℝ} {m : ℝ}

/-- **The a priori inequality of the model system** on the test functions of the half-space. -/
theorem exists_model_estimate (h : PoleData t e v A (fun i _ => a i) (fun i j _ => G i j) m)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → HasCompactSupport u →
      tsupport u ⊆ {x | 0 < t x} →
      (∫ x, t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2 ∂μ) +
          (∫ x, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x e‖ ^ 2 ∂μ) +
          ∑ i, (∫ x, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ) ≤
        C * ∫ x, t x ^ (-2 * lam + 1) * ‖poleSystem t e v A (fun i _ => a i) u x‖ ^ 2 ∂μ := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_collar_estimate (μ := μ)
    (isCompact_closedBall (0 : E) 1) hc (fun x _ => hpos) hlam
  refine ⟨C, hC, fun u hu hs hS => ?_⟩
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  -- the dilation that moves the support into the collar
  set ρ := min 1 (δ / (‖t‖ + 1))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  set R := (|r| + 1) / ρ
  have hR : 0 < R := by positivity
  set w : E → F := fun x => u (R • x)
  have hwS : tsupport w ⊆ {x | 0 < t x} := tsupport_comp_smul_subset hS hR
  have hwρ : ∀ x ∈ tsupport w, ‖x‖ ≤ ρ := fun x hx => by
    have h1 := mem_closedBall_zero_iff.1 (hr (tsupport_comp_subset_preimage u
      (continuous_const_smul R) hx : R • x ∈ tsupport u))
    rw [norm_smul, Real.norm_of_nonneg hR.le, div_mul_eq_mul_div, div_le_iff₀ hρ] at h1
    nlinarith [le_abs_self r, abs_nonneg r, norm_nonneg x]
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const_smul R)
  have key := hest w hw (fun x hx => mem_closedBall_zero_iff.2 ((hwρ x hx).trans (min_le_left _ _)))
    hwS (fun x hx => by
      calc t x ≤ ‖t‖ * ‖x‖ := (le_abs_self _).trans (t.le_opNorm x)
        _ ≤ (‖t‖ + 1) * (δ / (‖t‖ + 1)) := by
          gcongr
          · linarith
          · exact (hwρ x hx).trans (min_le_right _ _)
        _ = δ := mul_div_cancel₀ _ (by positivity))
    (poleSystem t e v A (fun i _ => a i) w)
    (fun x hx => continuousAt_poleSystem (hw.of_le one_le_two) (fun i => contDiff_const) hx)
    (fun x hx => poleSystem_eq_zero hx) fun x hx => by
      rw [sub_self, norm_zero]
      have : 0 < t x := hwS hx
      positivity
  set κ := R ^ (-(-2 * lam - 1)) * (R ^ Module.finrank ℝ E)⁻¹
  have hκ : 0 < κ := by positivity
  have hz : ∀ x, ¬0 < t x → x ∉ tsupport u := fun x hx hxs => hx (hS hxs)
  have hscale : ∀ g : E → F, (∀ x, ¬0 < t x → g x = 0) →
      ∫ x, t x ^ (-2 * lam + 1) * ‖R • g (R • x)‖ ^ 2 ∂μ =
        κ * ∫ x, t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2 ∂μ := fun g hg => by
    have h1 : R ^ (-(-2 * lam - 1)) = R ^ 2 * R ^ (-(-2 * lam + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      norm_num
      ring_nf
    simp only [norm_smul, mul_pow, Real.norm_of_nonneg hR.le, mul_left_comm _ (R ^ 2)]
    rw [integral_const_mul, integral_weight_comp_smul hg _ hR, ← mul_assoc, ← mul_assoc, ← h1]
  have hfd : ∀ y x, fderiv ℝ w x y = R • fderiv ℝ u (R • x) y := fun y x => by
    rw [show fderiv ℝ w x = R • fderiv ℝ u (R • x) from fderiv_comp_smul (f := u) R, smul_apply]
  have hfd0 : ∀ y x, ¬0 < t x → fderiv ℝ u x y = 0 := fun y x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (hz x hx)]
  simp only [hfd, w, poleSystem_comp_smul u hR.ne'] at key
  rw [integral_weight_comp_smul (fun x hx => image_eq_zero_of_notMem_tsupport (hz x hx)) _ hR,
    hscale (fun x => fderiv ℝ u x e) (hfd0 e), Finset.sum_congr rfl fun i _ =>
      hscale (fun x => fderiv ℝ u x (v i)) (hfd0 (v i)),
    hscale (poleSystem t e v A (fun i _ => a i) u) fun x hx => poleSystem_eq_zero (hz x hx),
    ← Finset.mul_sum, ← mul_add, ← mul_add, mul_left_comm] at key
  exact le_of_mul_le_mul_left key hκ

end FurtherTheorems.NahmPole
