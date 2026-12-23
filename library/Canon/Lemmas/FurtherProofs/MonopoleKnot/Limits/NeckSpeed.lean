/-
The speed of monopoles on a neck is bounded by the energy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Covariant

/-!
# The speed of monopoles on necks

On a neck of a four-manifold the energy of a monopole bounds the speed of its slices, also for the
equations with a term which is given by tame perturbations of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.setIntegral_image`: integrals over compact parts.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_integral_speed_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {N : S.Neck}
  {a b : ℝ} {p : ℕ → ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}

/-- The term of a perturbation on a slice. -/
private theorem exists_integral_slice_le (hN : Icc a b ⊆ N.times)
    (hp : IsTameFamily N.datum.isLocalFrameOn N.datum.field ⊤ p) :
    ∃ C, 0 ≤ C ∧ ∀ n v, S.pairs.IsSmooth v → ∀ t ∈ Icc a b,
      ∫ y, ‖N.datum.pathEquiv (0, fun t => p n t (N.slice v t)) (t, y)‖ ^ 2
          ∂frameVolume N.datum.frame ≤
        C * (1 + ∫ y, ‖(v (N.map (t, y))).snd‖ ^ 2 ∂frameVolume N.datum.frame) := by
  obtain ⟨B, hB⟩ := hp.linear_bound
  refine ⟨2 * B ^ 2, by positivity, fun n v hv t ht => ?_⟩
  have hx := isSmoothField_slice hv (hN ht)
  have hq : IsSmoothField (p n t (N.slice v t)) := MonopoleKnot.isSmoothField_slice
    (hp.smooth n (fun _ => N.slice v t) ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩) t
  have h1 (y : N.datum.Slice) : ‖(v (N.map (t, y))).snd‖ = ‖(N.slice v t).2 y‖ :=
    (congrArg (fun p : PairSpace => ‖p.snd‖) (N.toPath_time_slice v (t, y)).symm).trans
      (norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero)
  have h2 (y : N.datum.Slice) : ‖N.datum.pathEquiv (0, fun t => p n t (N.slice v t)) (t, y)‖ ^ 2 ≤
      ‖(p n t (N.slice v t)).2 y‖ ^ 2 + ∑ i, (p n t (N.slice v t)).1 y i ^ 2 := by
    set w := N.datum.pathEquiv (0, fun t => p n t (N.slice v t)) (t, y)
    have h5 : ‖w.snd‖ = ‖(p n t (N.slice v t)).2 y‖ :=
      norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
    rw [WithLp.prod_norm_sq_eq_of_L2, h5, add_comm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    refine add_le_add_right ?_ _
    have h8 : w.fst 0 = 0 := rfl
    rw [h8, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_le_sum fun i _ => ?_
    have h7 : w.fst i.succ = (p n t (N.slice v t)).1 y i / 2 := rfl
    rw [h7, Real.norm_eq_abs, sq_abs, div_pow]
    exact div_le_self (sq_nonneg _) (by norm_num)
  simp only [h1]
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (integrable_frameVolume N.datum.isLocalFrameOn ?_) (ae_of_all _ h2)).trans ?_
  · exact (hq.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hq.1.continuous).pow 2)
  · rw [← fieldNorm_zero_sq]
    set K := ∫ y, ‖(N.slice v t).2 y‖ ^ 2 ∂frameVolume N.datum.frame
    have hK : 0 ≤ K := integral_nonneg fun y => sq_nonneg _
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB n t _ hx) 2).trans ?_
    nlinarith [Real.sq_sqrt hK, sq_nonneg (√K - 1), sq_nonneg (B * (√K - 1))]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M]

/-- **Integrals over compact parts of a neck** are integrals over the times and the slices. -/
theorem setIntegral_image (N : S.Neck) {J : Set ℝ} (hJ : IsCompact J) (hJN : J ⊆ N.times)
    {f : M → ℝ} (hf : ContinuousOn f (N.map '' (J ×ˢ univ))) :
    IntegrableOn (fun t => ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame) J ∧
      ∫ t in J, ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame =
        ∫ x in N.map '' (J ×ˢ univ), f x ∂T.volume := by
  have hs : J ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono hJN subset_rfl
  set Q := N.map '' (J ×ˢ univ)
  have hQ : IsCompact Q :=
    (hJ.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono hs)
  obtain ⟨h1, h2⟩ := N.setIntegral_target
    ((hf.integrableOn_compact hQ).integrable_indicator hQ.measurableSet)
  have h3 : EqOn (fun t => ∫ y, Q.indicator f (N.map (t, y)) ∂frameVolume N.datum.frame)
      (J.indicator fun t => ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame) N.times := by
    intro t ht
    by_cases hJt : t ∈ J
    · rw [indicator_of_mem hJt]
      exact integral_congr_ae (ae_of_all _ fun y => indicator_of_mem
        (mem_image_of_mem N.map (mk_mem_prod hJt (mem_univ y))) f)
    · have h4 (y : N.datum.Slice) : N.map (t, y) ∉ Q := fun ⟨q, hq, h⟩ => by
        rw [N.map.injOn (hs hq) (N.source_map ▸ mk_mem_prod ht (mem_univ y)) h] at hq
        exact hJt hq.1
      simp [indicator_of_notMem hJt, indicator_of_notMem (h4 _)]
  have hm := N.isOpen_times.measurableSet
  have hQt : Q ⊆ N.map.target := (image_mono hs).trans N.map.image_source_eq_target.subset
  rw [integrableOn_congr_fun h3 hm, integrableOn_indicator_iff hJ.measurableSet,
    inter_eq_self_of_subset_left hJN] at h1
  rw [setIntegral_congr_fun hm h3, setIntegral_indicator hJ.measurableSet,
    inter_eq_self_of_subset_right hJN, setIntegral_indicator hQ.measurableSet,
    inter_eq_self_of_subset_right hQt] at h2
  exact ⟨h1, h2⟩

variable [SigmaCompactSpace M]

/-- **The speed of monopoles on a neck** is bounded by their energy. -/
theorem exists_integral_speed_le (hN : Icc a b ⊆ N.times)
    (hp : IsTameFamily N.datum.isLocalFrameOn N.datum.field ⊤ p) {a' b' : ℝ} (ha : a < a')
    (hb : b' < b) (B : ℝ) : ∃ C, ∀ n v, S.pairs.IsSmooth v →
      (∀ t ∈ Icc a b, ∀ y, S.equation v (N.map (t, y)) +
        N.datum.pathEquiv (0, fun t => p n t (N.slice v t)) (t, y) = 0) →
      ∫ x in N.map '' (Icc a b ×ˢ univ),
        (S.energyDensity (fun y => (v y).fst) x + ‖(v x).snd‖ ^ 4) ∂T.volume ≤ B →
      ∫ t in a'..b', fieldNorm N.datum.frame 0 (gaugeVelocity N.datum.isLocalFrameOn N.datum.field
        (fun t y => 2 * N.time v t y) (N.slice v) t) ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := N.exists_integral_gaugeVelocity_le hN ha hb
  obtain ⟨D, hD0, hD⟩ := exists_integral_slice_le hN hp
  have hs : Icc a b ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono hN subset_rfl
  set Q := N.map '' (Icc a b ×ˢ univ)
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (N.map.continuousOn.mono hs)
  set V := T.volume.real Q
  set L := (volume : Measure ℝ).real (Icc a b)
  refine ⟨|C| * (V + D * (L + (V + B)) + B), fun n v hv heq hB => ?_⟩
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hv
  set F := S.energyDensity fun y => (v y).fst
  have hF : Continuous F := continuous_energyDensity ha
  have hF0 (x : M) : 0 ≤ F x := Finset.sum_nonneg fun i _ => by positivity
  have c1 := (S.isSmooth_equation hv).continuous_norm
  have c2 := hφ.continuous_norm
  have hi {f : M → ℝ} (hf : Continuous f) : IntegrableOn f Q T.volume :=
    hf.continuousOn.integrableOn_compact hQ
  have h1 : ∫ x in Q, ‖(v x).snd‖ ^ 2 ∂T.volume ≤ V + B := by
    have h2 : ∫ x in Q, (1 + (F x + ‖(v x).snd‖ ^ 4)) ∂T.volume =
        V + ∫ x in Q, (F x + ‖(v x).snd‖ ^ 4) ∂T.volume := by
      rw [integral_add (hi continuous_const) (hi (by fun_prop)), setIntegral_const, smul_eq_mul,
        mul_one]
    refine le_trans ?_ (h2.trans_le (add_le_add_right hB V))
    refine setIntegral_mono_on (hi (by fun_prop)) (hi (by fun_prop)) hQ.measurableSet fun x _ => ?_
    nlinarith [hF0 x, sq_nonneg (‖(v x).snd‖ ^ 2 - 1)]
  have h2 : ∫ x in Q, ‖S.equation v x‖ ^ 2 ∂T.volume ≤ D * (L + (V + B)) := by
    obtain ⟨i1, h3⟩ := N.setIntegral_image isCompact_Icc hN (f := fun x => ‖S.equation v x‖ ^ 2)
      (c1.pow 2).continuousOn
    obtain ⟨i2, h4⟩ := N.setIntegral_image isCompact_Icc hN (f := fun x => ‖(v x).snd‖ ^ 2)
      (c2.pow 2).continuousOn
    rw [← h3]
    have i3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    refine (setIntegral_mono_on i1 ((i3.add i2).const_mul D) measurableSet_Icc
      fun t ht => ?_).trans ?_
    · refine le_trans (integral_congr_ae (ae_of_all _ fun y => ?_)).le (hD n v hv t ht)
      simp only [eq_neg_of_add_eq_zero_left (heq t ht y), norm_neg]
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hD0
      refine (integral_add i3 i2).trans_le ?_
      rw [setIntegral_const, smul_eq_mul, mul_one, h4]
      exact add_le_add_right h1 L
  have h3 : ∫ x in Q, (1 + ‖S.equation v x‖ ^ 2 + F x + ‖(v x).snd‖ ^ 4) ∂T.volume ≤
      V + D * (L + (V + B)) + B := by
    have h4 (x : M) : 1 + ‖S.equation v x‖ ^ 2 + F x + ‖(v x).snd‖ ^ 4 =
        1 + ‖S.equation v x‖ ^ 2 + (F x + ‖(v x).snd‖ ^ 4) := add_assoc _ _ _
    simp only [h4]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi continuous_const)
      (hi (f := fun x => ‖S.equation v x‖ ^ 2) (c1.pow 2)), setIntegral_const, smul_eq_mul, mul_one]
    exact add_le_add (add_le_add_right h2 V) hB
  refine (hC v hv).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) ?_).trans
    (mul_le_mul_of_nonneg_left h3 (abs_nonneg C)))
  exact integral_nonneg fun x => by
    have := hF0 x
    positivity

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
