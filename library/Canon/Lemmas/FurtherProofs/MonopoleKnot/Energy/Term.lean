/-
The size of the term of the equation which a tame perturbation gives on a neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice

/-!
# The term of a tame perturbation

On a neck of a four-manifold the tame perturbation of the slices is a term of the equation.  It
grows at most linearly in the spinor, in square mean over each slice, so also over the neck with
weights which are constant on the slices.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_integral_perturbation_le`: the perturbation.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.integral_term_slice_le`: the bound over a slice.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_integral_mul_term_sq_le`: the bound over the
  neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The values of a tame perturbation in square mean. -/
theorem SliceDatum.exists_integral_perturbation_le (D : SliceDatum) [Nonempty D.Slice] :
    ∃ C, 0 ≤ C ∧ ∀ x, IsSmoothField x →
      ∫ y, (‖(D.perturbation x).2 y‖ ^ 2 + ∑ i, (D.perturbation x).1 y i ^ 2) ∂frameVolume D.frame ≤
        C * ∫ y, (1 + ‖x.2 y‖ ^ 2) ∂frameVolume D.frame := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := isOpenPosMeasure_frameVolume D.isLocalFrameOn
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  set V := (frameVolume D.frame).real univ
  have hV : 0 < V := measureReal_univ_pos
  refine ⟨2 * B ^ 2 * (1 + V⁻¹), by positivity, fun x hx => ?_⟩
  have h1 : fieldNorm D.frame 0 (D.perturbation x) ^ 2 ≤ _ :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB x hx) 2
  rw [fieldNorm_zero_sq] at h1
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have h2 : ∫ y, (1 + ‖x.2 y‖ ^ 2) ∂frameVolume D.frame = V + N := by
    have h3 : Integrable (fun y => ‖x.2 y‖ ^ 2) (frameVolume D.frame) :=
      integrable_frameVolume D.isLocalFrameOn (hx.2.continuous.norm.pow 2)
    rw [integral_add (integrable_const _) h3, integral_const, smul_eq_mul, mul_one]
  rw [h2]
  refine h1.trans ?_
  have h3 : (√N + 1) ^ 2 ≤ 2 * (1 + N) := by
    nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
  have h4 : (1 + V⁻¹) * (V + N) = 1 + N + (V + V⁻¹ * N) := by
    field_simp
    ring
  have h5 : 0 ≤ V + V⁻¹ * N := by positivity
  calc (B * (√N + 1)) ^ 2 = B ^ 2 * (√N + 1) ^ 2 := mul_pow _ _ _
    _ ≤ B ^ 2 * (2 * (1 + N)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ ≤ B ^ 2 * (2 * ((1 + V⁻¹) * (V + N))) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 2 * B ^ 2 * (1 + V⁻¹) * (V + N) := by ring

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The bound on a slice. -/
theorem integral_term_slice_le {N : S.Neck} [Nonempty N.datum.Slice] {C : ℝ}
    (hC : ∀ x, IsSmoothField x → ∫ y, (‖(N.datum.perturbation x).2 y‖ ^ 2 +
      ∑ i, (N.datum.perturbation x).1 y i ^ 2) ∂frameVolume N.datum.frame ≤
        C * ∫ y, (1 + ‖x.2 y‖ ^ 2) ∂frameVolume N.datum.frame) {χ : M → ℝ} {β : ℝ → ℝ}
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {t : ℝ} (ht : t ∈ N.times) (hβ : ∀ t, |β t| ≤ 1)
    (hc : ∀ y y', χ (N.map (t, y)) = χ (N.map (t, y'))) :
    ∫ y, χ (N.map (t, y)) ^ 4 * ‖N.term β v (N.map (t, y))‖ ^ 2 ∂frameVolume N.datum.frame ≤
      C * ∫ y, χ (N.map (t, y)) ^ 4 * (1 + ‖(v (N.map (t, y))).snd‖ ^ 2)
        ∂frameVolume N.datum.frame := by
  obtain ⟨y₀⟩ := ‹Nonempty N.datum.Slice›
  set x := N.slice v t
  have hx : IsSmoothField x := isSmoothField_slice hv ht
  have hq : IsSmoothField (N.datum.perturbation x) := isSmoothField_apply N.datum.isTame.smooth hx
  have h1 (y : N.datum.Slice) : ‖(v (N.map (t, y))).snd‖ = ‖x.2 y‖ :=
    (congrArg (fun p : PairSpace => ‖p.snd‖) (N.toPath_time_slice v (t, y)).symm).trans
      (norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero)
  have h2 (y : N.datum.Slice) : ‖N.term β v (N.map (t, y))‖ ^ 2 ≤
      ‖(N.datum.perturbation x).2 y‖ ^ 2 + ∑ i, (N.datum.perturbation x).1 y i ^ 2 := by
    have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
    set w := toPath N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero 0
      (fun t => N.datum.perturbation (N.slice v t)) (t, y)
    have h3 : N.term β v (N.map (t, y)) = β t • w := by
      rw [term, if_pos (N.map.map_source hy), N.map.left_inv hy]
      rfl
    have h4 : ‖β t • w‖ ≤ ‖w‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβ t)
    have h5 : ‖w.snd‖ = ‖(N.datum.perturbation x).2 y‖ :=
      norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
    have h6 : ‖w.fst‖ ^ 2 ≤ ∑ i, (N.datum.perturbation x).1 y i ^ 2 := by
      have h7 (i : Fin 3) : w.fst i.succ = (N.datum.perturbation x).1 y i / 2 := rfl
      have h8 : w.fst 0 = 0 := rfl
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, h8, norm_zero, zero_pow two_ne_zero, zero_add]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [h7, Real.norm_eq_abs, sq_abs, div_pow]
      exact div_le_self (sq_nonneg _) (by norm_num)
    rw [h3]
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, h5, add_comm]
    exact add_le_add_right h6 _
  simp only [hc _ y₀, h1, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (integrable_frameVolume N.datum.isLocalFrameOn ?_) (ae_of_all _ h2)).trans (hC x hx))
      (by positivity)).trans_eq (mul_left_comm _ _ _)
  exact (hq.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hq.1.continuous).pow 2)

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M]

/-- **The size of the term of a tame perturbation** on a neck. -/
theorem exists_integral_mul_term_sq_le (N : S.Neck) : ∃ C, ∀ (χ : M → ℝ) (β : ℝ → ℝ)
    (v : M → PairSpace), Continuous χ → HasCompactSupport χ → S.pairs.IsSmooth v →
      (∀ t, |β t| ≤ 1) →
      (∀ t ∈ N.times, β t ≠ 0 → ∀ y y', χ (N.map (t, y)) = χ (N.map (t, y'))) →
      ∫ x, χ x ^ 4 * ‖N.term β v x‖ ^ 2 ∂T.volume ≤
        C * ∫ x, χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2) ∂T.volume := by
  have h0 (β : ℝ → ℝ) (v : M → PairSpace) (x : M) (hx : x ∉ N.map.target) : N.term β v x = 0 :=
    if_neg hx
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · refine ⟨0, fun χ β v _ _ _ _ _ => ?_⟩
    have h1 (x : M) : N.term β v x = 0 := h0 β v x fun hx => hY.elim (N.map.symm x).2
    simp [h1]
  obtain ⟨C, hC0, hC⟩ := N.datum.exists_integral_perturbation_le
  refine ⟨C, fun χ β v hχ hχc hv hβ hc => ?_⟩
  set f : M → ℝ := fun x => χ x ^ 4 * ‖N.term β v x‖ ^ 2
  set g : M → ℝ := fun x => χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2)
  have hg0 (x : M) : 0 ≤ g x := by positivity
  have hg : Integrable g T.volume := by
    have h1 : Continuous fun x => ‖(v x).snd‖ := continuous_iff_continuousAt.2 fun x =>
      ((MetricBundle.isSmooth_prod.1 hv).2.isSmoothAt x).continuousAt_norm
    have h2 : Continuous g := (hχ.pow 4).mul (continuous_const.add (h1.pow 2))
    refine h2.integrable_of_hasCompactSupport (hχc.mono fun x hx h3 => hx ?_)
    simp only [g, h3]
    ring
  by_cases hf : Integrable f T.volume
  swap
  · rw [integral_undef hf]
    exact mul_nonneg hC0 (integral_nonneg hg0)
  obtain ⟨hf1, hf2⟩ := N.setIntegral_target hf
  obtain ⟨hg1, hg2⟩ := N.setIntegral_target hg
  set ν := frameVolume N.datum.frame
  calc ∫ x, f x ∂T.volume = ∫ x in N.map.target, f x ∂T.volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [f, h0 β v x hx]).symm
    _ = ∫ t in N.times, ∫ y, f (N.map (t, y)) ∂ν := hf2.symm
    _ ≤ ∫ t in N.times, C * ∫ y, g (N.map (t, y)) ∂ν := by
        refine setIntegral_mono_on hf1 (hg1.const_mul C)
          N.isOpen_times.measurableSet fun t ht => ?_
        by_cases hβt : β t = 0
        · have h1 (y : N.datum.Slice) : f (N.map (t, y)) = 0 := by
            have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
            simp [f, term, N.map.map_source hy, N.map.left_inv hy, hβt]
          simp only [h1, integral_zero]
          exact mul_nonneg hC0 (integral_nonneg fun y => hg0 _)
        exact integral_term_slice_le hC hv ht hβ (hc t ht hβt)
    _ = C * ∫ x in N.map.target, g x ∂T.volume := by rw [integral_const_mul, hg2]
    _ ≤ C * ∫ x, g x ∂T.volume :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (ae_of_all _ hg0)) hC0

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
