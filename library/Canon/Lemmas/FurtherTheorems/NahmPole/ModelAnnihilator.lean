/-
The model system on the half-space annihilates no square integrable field.
-/
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorEstimate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Annihilators of the model system on a half-space

A system `∂ₑ + t⁻¹ A + ∑ i, a i ∂ᵢ` with constant coefficients is homogeneous under the dilations
of the half-space `t > 0`.  So a field that pairs to zero with the images of all test functions can
be moved into the collar where the collar inequality for annihilators holds: its square integral
over a half-ball is bounded by a multiple of that over the complement, with the same constant for
every radius.  Hence the field vanishes.

## Main results

* `FurtherTheorems.NahmPole.poleSystem_comp_smul`: the system under a dilation.
* `FurtherTheorems.NahmPole.ae_eq_zero_of_annihilates`: the images of the test functions have no
  annihilator.
-/

open MeasureTheory Set Filter Topology NahmPole Metric
open scoped RealInnerProductSpace ContDiff Pointwise

noncomputable section

namespace FurtherTheorems.NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]
  {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → F →L[ℝ] F}

/-- The model system is homogeneous of degree minus one under dilations. -/
theorem poleSystem_comp_smul (u : E → F) {R : ℝ} (hR : R ≠ 0) (x : E) :
    poleSystem t e v A (fun i _ => a i) (fun y => u (R • y)) x =
      R • poleSystem t e v A (fun i _ => a i) u (R • x) := by
  simp only [poleSystem, fderiv_comp_smul (f := u), smul_apply, map_smul, smul_add,
    Finset.smul_sum, smul_eq_mul, mul_inv, smul_smul, mul_inv_cancel_left₀ hR]

omit [InnerProductSpace ℝ F] in
/-- A dilation of a test function of the half-space is one. -/
theorem tsupport_comp_smul_subset {u : E → F} (hu : tsupport u ⊆ {x | 0 < t x}) {R : ℝ}
    (hR : 0 < R) : tsupport (fun y => u (R • y)) ⊆ {x | 0 < t x} := fun x hx => by
  have h := hu (tsupport_comp_subset_preimage u (continuous_const_smul R) hx : R • x ∈ tsupport u)
  simpa [hR] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ F] in
/-- Dilations keep square integrability on the half-space. -/
theorem memLp_comp_smul {k : E → F} (hk : MemLp k 2 (μ.restrict {x | 0 < t x})) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => k (R • x)) 2 (μ.restrict {x | 0 < t x}) := by
  have hS : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  have h1 := (memLp_indicator_iff_restrict hS).2 hk
  have h2 : MemLp ({x | 0 < t x}.indicator k) 2 (μ.map (R • ·)) := by
    rw [Measure.map_addHaar_smul μ hR.ne']
    exact h1.smul_measure ENNReal.ofReal_ne_top
  refine (memLp_congr_ae ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_))).1
    ((h2.comp_of_map (measurable_const_smul R).aemeasurable).restrict {x | 0 < t x})
  exact indicator_of_mem (show R • x ∈ {x | 0 < t x} by simpa [hR] using hx) k

variable [FiniteDimensional ℝ F] {G : ι → ι → ℝ} {m : ℝ}

/-- **The images of the test functions under the model system have no annihilator.** -/
theorem ae_eq_zero_of_annihilates
    (h : PoleData t e v A (fun i _ => a i) (fun i j _ => G i j) m)
    (bas : Module.Basis (Option ι) ℝ E) (hbn : bas none = e) (hbs : ∀ i, bas (some i) = v i)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) {k : E → F} (hk : MemLp k 2 (μ.restrict {x | 0 < t x}))
    (hweak : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {x | 0 < t x} →
      ∫ x, ⟪poleSystem t e v A (fun i _ => a i) ψ x, t x ^ (1 / 2 - lam) • k x⟫ ∂μ = 0) :
    k =ᵐ[μ.restrict {x | 0 < t x}] 0 := by
  set S : Set E := {x | 0 < t x} with hSdef
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  have hSm := hSo.measurableSet
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_annihilator_bound (μ := μ)
    (fun i => contDiff_const) (fun i j => contDiff_const) bas hbn hbs
    (isCompact_closedBall (0 : E) 1) hc (fun x _ => hpos) hlam
  -- a cut-off function in the collar
  set ρ := min (1 / 2) (δ / (‖t‖ + 1))
  have hρ : 0 < ρ := lt_min one_half_pos (by positivity)
  have hρt : ∀ x ∈ closedBall (0 : E) ρ, t x ≤ δ := fun x hx => by
    have h1 : ‖x‖ ≤ δ / (‖t‖ + 1) := (mem_closedBall_zero_iff.1 hx).trans (min_le_right _ _)
    calc t x ≤ ‖t‖ * ‖x‖ := (le_abs_self _).trans (t.le_opNorm x)
      _ ≤ (‖t‖ + 1) * (δ / (‖t‖ + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ _ (by positivity)
  let χ : ContDiffBump (0 : E) := ⟨ρ / 2, ρ, by positivity, half_lt_self hρ⟩
  have hχs : tsupport χ = closedBall 0 ρ := χ.tsupport_eq
  have hχ1 : ∀ x ∈ ball (0 : E) (ρ / 2), χ x = 1 ∧ ∀ w, fderiv ℝ χ x w = 0 := fun x hx => by
    have hev : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    exact ⟨hev.eq_of_nhds, fun w => by rw [hev.fderiv_eq]; simp⟩
  have hM : ∀ i, ∃ M : ℝ, ∀ x, ‖fderiv ℝ χ x (bas i) * t x‖ ≤ M := fun i =>
    (((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const |>.mul t.continuous).bounded_above_of_compact_support
      ((χ.hasCompactSupport.fderiv_apply ℝ (bas i)).mul_right)
  choose M hM using hM
  set D := C * ∑ i, M i ^ 2
  set q : E → ℝ := fun x => ‖k x‖ ^ 2
  have hq : IntegrableOn q S μ := hk.norm.integrable_sq
  have key : ∀ R : ℝ, 0 < R →
      ∫ x in S ∩ ball 0 (R * (ρ / 2)), q x ∂μ ≤ D * ∫ x in S \ ball 0 (R * (ρ / 2)), q x ∂μ := by
    intro R hR
    set kR : E → F := fun x => k (R • x)
    have hkR : MemLp kR 2 (μ.restrict S) := memLp_comp_smul hk hR
    have hqR : IntegrableOn (fun x => ‖kR x‖ ^ 2) S μ := hkR.norm.integrable_sq
    have hRR : R ^ (lam + 1 / 2) * R ^ (1 / 2 - lam) * R⁻¹ = 1 := by
      rw [← Real.rpow_add hR, show lam + 1 / 2 + (1 / 2 - lam) = 1 by ring, Real.rpow_one,
        mul_inv_cancel₀ hR.ne']
    -- the dilated field annihilates the same images
    have hweakR : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball (0 : E) 1 ∩ S →
        ∫ x, ⟪poleSystem t e v A (fun i _ => a i) ψ x + (0 : F →L[ℝ] F) (ψ x),
          t x ^ (1 / 2 - lam) • kR x⟫ ∂μ = 0 := by
      intro ψ hψ hψs hψS
      have hz := hweak (fun y => ψ (R⁻¹ • y)) (hψ.comp (contDiff_const_smul R⁻¹))
        (hψs.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')))
        (tsupport_comp_smul_subset (hψS.trans inter_subset_right) (inv_pos.2 hR))
      have hs := Measure.integral_comp_smul μ (fun y => ⟪poleSystem t e v A (fun i _ => a i)
        (fun y => ψ (R⁻¹ • y)) y, t y ^ (1 / 2 - lam) • k y⟫) R
      rw [hz, smul_zero] at hs
      rw [← mul_zero (R ^ (lam + 1 / 2)), ← hs, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport ψ
      · have hx0 : 0 < t x := (hψS hx).2
        simp only [poleSystem_comp_smul ψ (inv_ne_zero hR.ne'), inv_smul_smul₀ hR.ne', map_smul,
          smul_eq_mul, Real.mul_rpow hR.le hx0.le, real_inner_smul_left, real_inner_smul_right]
        rw [zero_apply, add_zero]
        linear_combination (-(t x ^ (1 / 2 - lam)) *
          ⟪poleSystem t e v A (fun i _ => a i) ψ x, k (R • x)⟫) * hRR
      · have h0 : R⁻¹ • R • x ∉ tsupport ψ := by rwa [inv_smul_smul₀ hR.ne']
        simp [poleSystem_eq_zero hx, image_eq_zero_of_notMem_tsupport hx,
          poleSystem_comp_smul ψ (inv_ne_zero hR.ne'), poleSystem_eq_zero h0]
    have h1 := hest (ball 0 1) χ 0 kR isOpen_ball ball_subset_closedBall χ.contDiff
      (hχs.trans_subset (closedBall_subset_ball
        ((min_le_left _ _).trans_lt one_half_lt_one)))
      (fun x hx => hρt x (hχs ▸ hx)) contDiffOn_const (fun x hx => by
        simpa using mul_nonneg hη.le (inv_nonneg.2 (le_of_lt hx.2)))
      (hkR.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) hweakR
    -- the cut-off is one on the smaller ball
    have hb : ball (0 : E) (ρ / 2) ⊆ ball 0 1 := ball_subset_ball (by
      linarith [min_le_left (1 / 2) (δ / (‖t‖ + 1))])
    have h2 : ∫ x in S ∩ ball 0 (ρ / 2), ‖kR x‖ ^ 2 ∂μ ≤
        ∫ x in ball 0 1 ∩ S, ‖χ x • kR x‖ ^ 2 ∂μ := by
      rw [setIntegral_congr_fun (g := fun x => ‖χ x • kR x‖ ^ 2) (hSm.inter measurableSet_ball)
        fun x hx => by simp only [(hχ1 x hx.2).1, one_smul]]
      exact setIntegral_mono_set (integrable_norm_sq_smul χ.continuous χ.hasCompactSupport
        (hkR.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))).norm.integrable_sq
        (ae_of_all _ fun x => sq_nonneg _)
        (ae_of_all _ fun x hx => ⟨hb hx.2, hx.1⟩)
    have h3 : ∀ i, ∫ x in ball 0 1 ∩ S, ‖(fderiv ℝ χ x (bas i) * t x) • kR x‖ ^ 2 ∂μ ≤
        M i ^ 2 * ∫ x in S \ ball 0 (ρ / 2), ‖kR x‖ ^ 2 ∂μ := by
      intro i
      have hg : IntegrableOn (fun x => ‖(fderiv ℝ χ x (bas i) * t x) • kR x‖ ^ 2) S μ := by
        refine (integrable_norm_sq_smul (((χ.contDiff (n := 1)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const |>.mul t.continuous)
          ((χ.hasCompactSupport.fderiv_apply ℝ (bas i)).mul_right) hkR).norm.integrable_sq
      calc ∫ x in ball 0 1 ∩ S, ‖(fderiv ℝ χ x (bas i) * t x) • kR x‖ ^ 2 ∂μ
          ≤ ∫ x in S, ‖(fderiv ℝ χ x (bas i) * t x) • kR x‖ ^ 2 ∂μ :=
            setIntegral_mono_set hg (ae_of_all _ fun x => sq_nonneg _)
              (ae_of_all _ inter_subset_right)
        _ = ∫ x in S \ ball 0 (ρ / 2), ‖(fderiv ℝ χ x (bas i) * t x) • kR x‖ ^ 2 ∂μ :=
            setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm sdiff_subset fun x hx => by
              simp [(hχ1 x (by_contra fun h' => hx.2 ⟨hx.1, h'⟩)).2]
        _ ≤ ∫ x in S \ ball 0 (ρ / 2), M i ^ 2 * ‖kR x‖ ^ 2 ∂μ :=
            setIntegral_mono (hg.mono_set sdiff_subset)
              ((hqR.mono_set sdiff_subset).const_mul _) fun x => by
                rw [norm_smul, mul_pow]
                gcongr
                exact hM i x
        _ = _ := integral_const_mul _ _
    have h4 : ∫ x in S ∩ ball 0 (ρ / 2), ‖kR x‖ ^ 2 ∂μ ≤
        D * ∫ x in S \ ball 0 (ρ / 2), ‖kR x‖ ^ 2 ∂μ := by
      refine h2.trans (h1.trans ?_)
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i) hC
    have hsmulS : R • S = S := by
      ext x
      simp [mem_smul_set_iff_inv_smul_mem₀ hR.ne', hSdef, hR]
    have hs1 : R • (S ∩ ball (0 : E) (ρ / 2)) = S ∩ ball 0 (R * (ρ / 2)) := by
      rw [smul_set_inter₀ hR.ne', hsmulS, _root_.smul_ball hR.ne', smul_zero,
        Real.norm_of_nonneg hR.le]
    have hs2 : R • (S \ ball (0 : E) (ρ / 2)) = S \ ball 0 (R * (ρ / 2)) := by
      rw [smul_set_sdiff₀ hR.ne', hsmulS, _root_.smul_ball hR.ne', smul_zero,
        Real.norm_of_nonneg hR.le]
    have e1 := Measure.setIntegral_comp_smul_of_pos μ q (S ∩ ball 0 (ρ / 2)) hR
    have e2 := Measure.setIntegral_comp_smul_of_pos μ q (S \ ball 0 (ρ / 2)) hR
    rw [hs1, smul_eq_mul] at e1
    rw [hs2, smul_eq_mul] at e2
    simp only [q, kR] at e1 e2 h4 ⊢
    rw [e1, e2, mul_left_comm] at h4
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hD : 0 ≤ D := mul_nonneg hC (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set B : ℕ → Set E := fun n => S \ ball 0 (((n : ℝ) + 1) * (ρ / 2))
  have hlim := tendsto_setIntegral_of_antitone (μ := μ) (f := q) (s := B)
    (fun n => hSm.diff measurableSet_ball) (fun i j hij => sdiff_subset_sdiff_right
      (ball_subset_ball (by gcongr))) ⟨0, hq.mono_set sdiff_subset⟩
  have hB : ⋂ n, B n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / (ρ / 2))
    refine (mem_iInter.1 hx n).2 (mem_ball_zero_iff.2 ?_)
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  rw [hB, Measure.restrict_empty, integral_zero_measure] at hlim
  have hle : ∫ x in S, q x ∂μ ≤ 0 := by
    refine ge_of_tendsto (by simpa using hlim.const_mul (D + 1)) (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← integral_inter_add_sdiff (s := S) (measurableSet_ball (x := (0 : E))
      (ε := ((n : ℝ) + 1) * (ρ / 2))) hq]
    linarith [key _ hn]
  have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hq).1
    (le_antisymm hle (integral_nonneg fun x => sq_nonneg _))
  filter_upwards [h0] with x hx
  simpa [q] using hx

end FurtherTheorems.NahmPole
