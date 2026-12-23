/-
Averages over the loops of immersed solid tori improve integrability.
-/
import Canon.Lemmas.Analysis.BallCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Kato
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathSobolev

/-!
# Averages over loops and integrability

The loops of an immersed solid torus in a manifold `N` of dimension three are parametrised by a
disc.  The average over these loops of the size of a section on the cylinder `ℝ × N` is a function
on `ℝ × D²`, of dimension three.  By the inequalities of Minkowski and Sobolev it belongs to `L⁶` if
the section and its derivatives are square integrable.

## Main results

* `FurtherProofs.InstantonKnot.lintegral_loops_le`: integrals over all loops at all times.
* `FurtherProofs.InstantonKnot.exists_eLpNorm_six_section_le`: the average over one torus.
* `FurtherProofs.InstantonKnot.eLpNorm_six_average_le`: the averages over finitely many tori.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a function on the cylinder along the loops at one time of the loop. -/
theorem norm_fderiv_slice_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (T : MetricFrame I N n) {q : ℝ × Y → N} (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {ρ : ℝ × N → ℝ}
    {s : ℝ} {y : ℝ × Y}
    (hρ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ρ (y.1, q (s, y.2))) {A C : ℝ}
    (hA : ∀ i, |frameDeriv T.cylinder.frame i ρ (y.1, q (s, y.2))| ≤ A) (hC : 0 ≤ C)
    (hqC : ∀ v : ℝ × Y, ∃ c : Fin n → ℝ, mfderiv 𝓘(ℝ, ℝ × Y) I q (s, y.2) v =
      ∑ i, c i • T.frame i (q (s, y.2)) ∧ ∀ i, |c i| ≤ C * ‖v‖) :
    ‖fderiv ℝ (fun y : ℝ × Y => ρ (y.1, q (s, y.2))) y‖ ≤ (1 + n * C) * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨c, hc, hcC⟩ := hqC (0, v.2)
  have h1 : fderiv ℝ (fun y : ℝ × Y => ρ (y.1, q (s, y.2))) y v =
      v.1 * frameDeriv T.cylinder.frame 0 ρ (y.1, q (s, y.2)) +
        ∑ i, c i * frameDeriv T.cylinder.frame i.succ ρ (y.1, q (s, y.2)) := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × Y) I (fun y : ℝ × Y => q (s, y.2)) y :=
      ((hq.comp (contDiff_const.prodMk contDiff_snd).contMDiff).mdifferentiable (by simp)) y
    have h3 : mfderiv 𝓘(ℝ, ℝ × Y) I (fun y : ℝ × Y => q (s, y.2)) y v =
        mfderiv 𝓘(ℝ, ℝ × Y) I q (s, y.2) (0, v.2) := by
      have h4 : HasFDerivAt (fun y : ℝ × Y => (s, y.2))
          ((0 : ℝ × Y →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Y)) y :=
        (hasFDerivAt_const s y).prodMk hasFDerivAt_snd
      exact congrArg (fun L : ℝ × Y →L[ℝ] E => L v)
        ((hq.mdifferentiable (by simp) (s, y.2)).hasMFDerivAt.comp y h4.hasMFDerivAt).mfderiv
    have h4 : mfderiv 𝓘(ℝ, ℝ × Y) (𝓘(ℝ, ℝ).prod I) (fun y : ℝ × Y => (y.1, q (s, y.2))) y v =
        ∑ i, (Fin.cons v.1 c : Fin (n + 1) → ℝ) i • T.cylinder.frame i (y.1, q (s, y.2)) := by
      refine Eq.trans ?_ (sum_smul_cylinderFrame (Fin.cons v.1 c : Fin (n + 1) → ℝ)
        (y.1, q (s, y.2))).symm
      refine (congrArg (fun L : ℝ × Y →L[ℝ] ℝ × E => L v)
        (mfderiv_prodMk (f := fun y : ℝ × Y => y.1) (I' := 𝓘(ℝ, ℝ))
          differentiableAt_fst.mdifferentiableAt h2)).trans (Prod.ext ?_ (h3.trans hc))
      show mfderiv 𝓘(ℝ, ℝ × Y) 𝓘(ℝ, ℝ) (fun y : ℝ × Y => y.1) y v = v.1
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : ℝ × Y →L[ℝ] ℝ => L v) fderiv_fst
    have h5 := mfderiv_comp (I' := 𝓘(ℝ, ℝ).prod I) (f := fun y : ℝ × Y => (y.1, q (s, y.2))) y hρ
      (differentiableAt_fst.mdifferentiableAt.prodMk h2)
    rw [mfderiv_eq_fderiv] at h5
    refine (congrArg (fun L : ℝ × Y →L[ℝ] ℝ => L v) h5).trans ?_
    refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ρ (y.1, q (s, y.2))) h4).trans ?_
    rw [map_sum, Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) (map_smul _ _ _) (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  have h6 : ‖((0 : ℝ), v.2)‖ ≤ ‖v‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact norm_snd_le v
  rw [h1, add_mul, add_mul, one_mul, mul_comm A]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_fst_le v) (hA 0) (abs_nonneg _) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C * ‖v‖ * A) fun i _ => ?_).trans
      (le_of_eq (by simp; ring)))
    rw [norm_mul]
    exact mul_le_mul ((hcC i).trans (mul_le_mul_of_nonneg_left h6 hC)) (hA i.succ) (abs_nonneg _)
      (by positivity)

variable [MeasurableSpace N] [BorelSpace N]

/-- Integrals over the loops through all points, at all times. -/
theorem lintegral_loops_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y]
    [BorelSpace Y] [SFinite (volume : Measure Y)] [BoundarylessManifold I N]
    [SecondCountableTopology N] {n : ℕ} {T : MetricFrame I N n} {q : ℝ × Y → N}
    (hq : Continuous q) {S : Set ℝ} {D : Set Y} {C : ℝ≥0∞}
    (hC : (volume.restrict (S ×ˢ D)).map q ≤ C • T.volume) {F : ℝ × N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s in S, ∫⁻ y in univ ×ˢ D, F (y.1, q (s, y.2)) ≤ C * ∫⁻ p, F p ∂T.cylinder.volume := by
  have h0 : Measurable fun z : ℝ × ℝ × Y => F (z.2.1, q (z.1, z.2.2)) :=
    hF.comp ((measurable_fst.comp measurable_snd).prodMk (hq.measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have h1 : Measurable fun z : ℝ × ℝ => ∫⁻ x in D, F (z.2, q (z.1, x)) := by
    have : Measurable fun z : (ℝ × ℝ) × Y => F (z.1.2, q (z.1.1, z.2)) :=
      hF.comp ((measurable_snd.comp measurable_fst).prodMk (hq.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact this.lintegral_prod_right'
  calc ∫⁻ s in S, ∫⁻ y in univ ×ˢ D, F (y.1, q (s, y.2))
      = ∫⁻ s in S, ∫⁻ t : ℝ, ∫⁻ x in D, F (t, q (s, x)) := by
        refine lintegral_congr fun s => ?_
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact lintegral_prod _ (h0.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ t : ℝ, ∫⁻ s in S, ∫⁻ x in D, F (t, q (s, x)) :=
        lintegral_lintegral_swap h1.aemeasurable
    _ = ∫⁻ t : ℝ, ∫⁻ p in S ×ˢ D, F (t, q p) := by
        refine lintegral_congr fun t => ?_
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (lintegral_prod _ ((hF.comp measurable_prodMk_left).comp
          hq.measurable).aemeasurable).symm
    _ ≤ ∫⁻ t : ℝ, C * ∫⁻ x, F (t, x) ∂T.volume := by
        refine lintegral_mono fun t => ?_
        have h2 : Measurable fun x => F (t, x) := hF.comp measurable_prodMk_left
        rw [← lintegral_map h2 hq.measurable, ← smul_eq_mul, ← lintegral_smul_measure]
        exact lintegral_mono' hC le_rfl
    _ = C * ∫⁻ p, F p ∂T.cylinder.volume := by
        rw [lintegral_const_mul _ hF.lintegral_prod_right', T.volume_cylinder,
          lintegral_prod _ hF.aemeasurable]

/-- The inequality of Cauchy and Schwarz for a function on an interval. -/
theorem setLIntegral_Icc_le (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s in Icc 0 c, f s ≤
      ENNReal.ofReal c ^ (1 / 2 : ℝ) * (∫⁻ s in Icc 0 c, f s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc 0 c))
    Real.HolderConjugate.two_two (f := 1) (g := f) aemeasurable_const hf.aemeasurable
  simpa using h

/-- The norm of `L²` as an integral. -/
private theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp

/-- Bounds in `L⁶` pass to pointwise limits. -/
private theorem eLpNorm_six_le_of_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} (hG : ∀ m, Measurable (G m))
    (h : ∀ x, Filter.Tendsto (fun m => G m x) Filter.atTop (nhds (g x))) {C : ℝ≥0∞}
    (hC : ∀ m, eLpNorm (G m) 6 μ ≤ C) : eLpNorm g 6 μ ≤ C := by
  have h0 (f : X → ℝ≥0∞) : eLpNorm f 6 μ ≤ C ↔ ∫⁻ x, f x ^ (6 : ℝ) ∂μ ≤ C ^ (6 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), one_div,
      ENNReal.rpow_inv_le_iff (by norm_num)]
    simp
  rw [h0]
  have h1 (x : X) : Filter.liminf (fun m => G m x ^ (6 : ℝ)) Filter.atTop = g x ^ (6 : ℝ) :=
    ((ENNReal.continuous_rpow_const.tendsto _).comp (h x)).liminf_eq
  calc ∫⁻ x, g x ^ (6 : ℝ) ∂μ
      = ∫⁻ x, Filter.liminf (fun m => G m x ^ (6 : ℝ)) Filter.atTop ∂μ := by simp only [h1]
    _ ≤ Filter.liminf (fun m => ∫⁻ x, G m x ^ (6 : ℝ) ∂μ) Filter.atTop :=
        lintegral_liminf_le fun m => (hG m).pow_const _
    _ ≤ Filter.liminf (fun _ : ℕ => C ^ (6 : ℝ)) Filter.atTop :=
        Filter.liminf_le_liminf (Filter.Eventually.of_forall fun m => (h0 _).1 (hC m))
    _ = C ^ (6 : ℝ) := Filter.liminf_const _

/-- The average over the loops of one torus of a smooth real function that vanishes at large
times. -/
theorem exists_eLpNorm_six_real_le [BoundarylessManifold I N] [SecondCountableTopology N]
    (T : MetricFrame I N 3) (c : ℝ) :
    ∃ S : ℝ≥0, ∀ {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {B C : ℝ≥0} {r : ℝ},
      HasLoopBound T q c C → 0 ≤ r → 1 ≤ B * (1 - r) → ∀ {ρ w : ℝ × N → ℝ} {M : ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ρ → (∀ p, M < |p.1| → ρ p = 0) → Measurable w →
      (∀ p, |ρ p| ≤ w p) → (∀ i p, |frameDeriv T.cylinder.frame i ρ p| ≤ w p) →
      eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => ∫⁻ s in Icc 0 c, ‖ρ (y.1, q (s, y.2))‖ₑ) 6
        (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) ≤
          (S * (B + C) * C : ℝ≥0) * eLpNorm w 2 T.cylinder.volume := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  set D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) 2
  refine ⟨S * 4 * c.toNNReal ^ (1 / 2 : ℝ), fun {q B C r} hq hr0 hB {ρ w M} hρ hρM hw hρw hρd => ?_⟩
  have hr : r < 1 := by
    by_contra! h
    exact absurd (hB.trans (mul_nonpos_of_nonneg_of_nonpos B.2 (sub_nonpos.2 h))) (by norm_num)
  obtain ⟨η, hηs, hηD, hη01, hη1, hηd⟩ := BallCutoff.exists_cutoff (EuclideanSpace ℝ (Fin 2)) hr0 hr
  have hηB (y : EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ η y‖ ≤ 4 * B := by
    have h1 : ‖fderiv ℝ η y‖ * 1 ≤ ‖fderiv ℝ η y‖ * (B * (1 - r)) := by gcongr
    have h2 : (B : ℝ) * (‖fderiv ℝ η y‖ * (1 - r)) ≤ B * 4 := by
      gcongr
      exact hηd y
    linarith
  set K : ℝ := 4 * B + (1 + 3 * C)
  have hK : 0 ≤ K := by positivity
  set u : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun s y => η y.2 * ρ (y.1, q (s, y.2))
  have hg (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod I) ∞
      fun y : ℝ × EuclideanSpace ℝ (Fin 2) => (y.1, q (s, y.2)) :=
    contDiff_fst.contMDiff.prodMk (hq.contMDiff.comp (contDiff_const.prodMk contDiff_snd).contMDiff)
  have hρg (s : ℝ) : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ (Fin 2) => ρ (y.1, q (s, y.2)) :=
    (hρ.comp (hg s)).contDiff
  have hη : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ (Fin 2) => η y.2 := hηs.comp contDiff_snd
  have hu (s : ℝ) : ContDiff ℝ ∞ (u s) := hη.mul (hρg s)
  set K₀ := Metric.closedBall (0 : ℝ) M ×ˢ D
  have hK₀ : IsCompact K₀ := (isCompact_closedBall 0 M).prod (isCompact_closedBall 0 1)
  have hu0 (s : ℝ) (y : ℝ × EuclideanSpace ℝ (Fin 2)) (hy : y ∉ K₀) : u s y = 0 := by
    rw [mem_prod, not_and_or] at hy
    rcases hy with hy | hy
    · exact mul_eq_zero_of_right _ (hρM _ (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)))
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hy (hηD h)) _
  have huc (s : ℝ) : HasCompactSupport (u s) := HasCompactSupport.intro hK₀ (hu0 s)
  have hud (s : ℝ) (hs : s ∈ Icc 0 c) (y : ℝ × EuclideanSpace ℝ (Fin 2)) : ‖fderiv ℝ (u s) y‖ ≤
      ‖K * (univ ×ˢ D).indicator (fun y => w (y.1, q (s, y.2))) y‖ := by
    by_cases hy : y ∈ (univ : Set ℝ) ×ˢ D
    · have hw0 : 0 ≤ w (y.1, q (s, y.2)) := (abs_nonneg _).trans (hρw _)
      rw [indicator_of_mem hy, Real.norm_of_nonneg (mul_nonneg hK hw0)]
      have h1 := ((hη.differentiable (by simp) y).hasFDerivAt.mul
        ((hρg s).differentiable (by simp) y).hasFDerivAt).fderiv
      have h2 : ‖fderiv ℝ (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => η y.2) y‖ ≤ 4 * B := by
        have h3 : fderiv ℝ (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => η y.2) y =
            (fderiv ℝ η y.2).comp (ContinuousLinearMap.snd ℝ ℝ _) :=
          (hηs.differentiable (by simp) y.2).hasFDerivAt.comp y hasFDerivAt_snd |>.fderiv
        rw [h3]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
          (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (hηB _))
      have h4 := norm_fderiv_slice_le T hq.contMDiff (s := s) (y := y)
        (hρ.mdifferentiable (by simp) _) (fun i => hρd i _) C.2 fun v =>
          hq.exists_mfderiv_eq (s, y.2) ⟨hs, hy.2⟩ v
      rw [show fderiv ℝ (u s) y = _ from h1, add_mul, add_comm (4 * (B : ℝ) * _)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hη01 _).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hη01 _).2).trans (by exact_mod_cast h4)
      · rw [norm_smul, mul_comm]
        exact mul_le_mul h2 (hρw _) (norm_nonneg _) (by positivity)
    · have h1 : y ∉ tsupport (u s) := fun h => hy ⟨mem_univ _, ?_⟩
      · rw [image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h), norm_zero]
        exact norm_nonneg _
      · exact closure_minimal (t := Prod.snd ⁻¹' D)
          (fun z hz => hηD (subset_tsupport η (left_ne_zero_of_mul hz)))
          (Metric.isClosed_closedBall.preimage continuous_snd) h
  have hUc : Continuous fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => u z.1 z.2 :=
    (hηs.continuous.comp (continuous_snd.comp continuous_snd)).mul (hρ.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (hq.contMDiff.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  have hfin : eLpNorm (fun y => ∫⁻ s in Icc 0 c, ‖u s y‖ₑ) 6 volume ≠ ⊤ := by
    obtain ⟨M', hM'⟩ := (isCompact_Icc.prod hK₀).exists_bound_of_continuousOn hUc.continuousOn
      (s := Icc 0 c ×ˢ K₀)
    have h1 (y : ℝ × EuclideanSpace ℝ (Fin 2)) : ‖∫⁻ s in Icc 0 c, ‖u s y‖ₑ‖ₑ ≤
        ‖K₀.indicator (fun _ => |M'| * c) y‖ₑ := by
      by_cases hy : y ∈ K₀
      · rw [indicator_of_mem hy, enorm_eq_self]
        refine (setLIntegral_mono' measurableSet_Icc fun s hs => (ofReal_norm (u s y)).symm.trans_le
          (ENNReal.ofReal_le_ofReal ((hM' (s, y) ⟨hs, hy⟩).trans (le_abs_self M')))).trans ?_
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (abs_nonneg M')]
        exact Real.ofReal_le_enorm _
      · simp [hu0 _ y hy]
    refine ((eLpNorm_mono_enorm h1).trans_lt ?_).ne
    refine (eLpNorm_indicator_const_le _ _).trans_lt (ENNReal.mul_lt_top enorm_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK₀.measure_lt_top.ne
  have hD : MeasurableSet ((univ : Set ℝ) ×ˢ D) :=
    MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  set W : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) =>
    w (y.1, q (s, y.2))) 2 (volume.restrict (univ ×ˢ D))
  have hws (s : ℝ) (hs : s ∈ Icc 0 c) : eLpNorm (u s) 6 volume ≤ S * (K.toNNReal * W s) := by
    refine (eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume ((hu s).of_le (by simp)) (huc s)
      (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)).trans ?_
    refine mul_le_mul_right ((eLpNorm_mono (hud s hs)).trans_eq ?_) _
    have h1 := eLpNorm_const_smul K ((univ ×ˢ D).indicator
      fun y : ℝ × EuclideanSpace ℝ (Fin 2) => w (y.1, q (s, y.2))) 2 volume
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hD, Real.enorm_of_nonneg hK] at h1
    exact h1
  have hw2 : Measurable fun p => ‖w p‖ₑ ^ (2 : ℝ) := hw.enorm.pow_const _
  have hW : Measurable W := by
    simp only [W, eLpNorm_two_eq]
    have h3 : Measurable fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
        ‖w (z.2.1, q (z.1, z.2.2))‖ₑ ^ (2 : ℝ) :=
      hw2.comp ((measurable_fst.comp measurable_snd).prodMk (hq.contMDiff.continuous.measurable.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    exact h3.lintegral_prod_right'.pow_const _
  calc eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => ∫⁻ s in Icc 0 c, ‖ρ (y.1, q (s, y.2))‖ₑ) 6
        (volume.restrict (univ ×ˢ Metric.closedBall 0 r))
      = eLpNorm (fun y => ∫⁻ s in Icc 0 c, ‖u s y‖ₑ) 6
          (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod
          Metric.isClosed_closedBall.measurableSet)] with y hy
        refine lintegral_congr fun s => ?_
        rw [show u s y = η y.2 * ρ (y.1, q (s, y.2)) from rfl,
          hη1 _ (mem_closedBall_zero_iff.1 hy.2), one_mul]
    _ ≤ eLpNorm (fun y => ∫⁻ s in Icc 0 c, ‖u s y‖ₑ) 6 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∫⁻ s in Icc 0 c, eLpNorm (u s) 6 volume := by
        refine (PropertyP.eLpNorm_lintegral_le_lintegral hUc.enorm.measurable hfin).trans_eq ?_
        simp only [eLpNorm_enorm]
    _ ≤ ∫⁻ s in Icc 0 c, S * (K.toNNReal * W s) := setLIntegral_mono' measurableSet_Icc hws
    _ = S * (K.toNNReal * ∫⁻ s in Icc 0 c, W s) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ S * (K.toNNReal * (ENNReal.ofReal c ^ (1 / 2 : ℝ) *
          (∫⁻ s in Icc 0 c, W s ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) := by
        gcongr
        exact setLIntegral_Icc_le c hW
    _ ≤ S * (K.toNNReal * (ENNReal.ofReal c ^ (1 / 2 : ℝ) *
          ((C : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm w 2 T.cylinder.volume))) := by
        gcongr
        rw [eLpNorm_two_eq w, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine ENNReal.rpow_le_rpow (le_of_eq_of_le (lintegral_congr fun s => ?_)
          (lintegral_loops_le hq.contMDiff.continuous hq.map_le hw2)) (by norm_num)
        rw [show W s = _ from eLpNorm_two_eq _, ← ENNReal.rpow_mul]
        norm_num [D]
    _ ≤ S * ((4 * (B + C) : ℝ≥0) * (ENNReal.ofReal c ^ (1 / 2 : ℝ) *
          (C * eLpNorm w 2 T.cylinder.volume))) := by
        gcongr
        · refine Real.toNNReal_le_iff_le_coe.2 ?_
          have h1 : (1 : ℝ) ≤ C := hq.one_le
          push_cast
          linarith
        · exact (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 hq.one_le)
            (by norm_num)).trans_eq (ENNReal.rpow_one _)
    _ = _ := by
        rw [show ENNReal.ofReal c ^ (1 / 2 : ℝ) = (c.toNNReal ^ (1 / 2 : ℝ) : ℝ≥0) from
          (ENNReal.coe_rpow_of_nonneg _ (by norm_num)).symm]
        push_cast
        ring

/-- **The average over the loops of one torus** of the size of a section. -/
theorem exists_eLpNorm_six_section_le [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N]
    [SecondCountableTopology N] {T : MetricFrame I N 3} (c : ℝ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T.cylinder V) :
    ∃ S : ℝ≥0, ∀ {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {B C : ℝ≥0} {r : ℝ},
      HasLoopBound T q c C → 0 ≤ r → 1 ≤ B * (1 - r) → ∀ {a : ℝ × N → V}, F.IsSmooth a →
      eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => ∫⁻ s in Icc 0 c, ‖a (y.1, q (s, y.2))‖ₑ) 6
        (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) ≤
          (S * (B + C) * C : ℝ≥0) * (eLpNorm a 2 T.cylinder.volume +
            ∑ i, eLpNorm (F.deriv i a) 2 T.cylinder.volume) := by
  obtain ⟨S, hS⟩ := exists_eLpNorm_six_real_le T c
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨B, hB⟩ := ((β.contDiff (n := 1)).continuous_deriv
    le_rfl).bounded_above_of_compact_support β.hasCompactSupport.deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨S * (B + 1).toNNReal, fun {q B' C r} hq hr hB' {a} ha => ?_⟩
  obtain ⟨f, hf, hfa, hfd, hfl⟩ := ha.exists_seq_tendsto_norm
    (g := fun i x => ‖F.deriv i a x‖) fun i x => by
      rw [abs_norm]
      exact abs_real_inner_le_norm _ _
  set w : ℝ × N → ℝ := fun p => (B + 1) * (‖a p‖ + ∑ i, ‖F.deriv i a p‖)
  set χ : ℕ → ℝ → ℝ := fun m t => β ((m + 1 : ℝ)⁻¹ * t)
  have hχ (m : ℕ) : ContDiff ℝ ∞ (χ m) := β.contDiff.comp (contDiff_const.mul contDiff_id)
  have hχd (m : ℕ) (t : ℝ) : |deriv (χ m) t| ≤ B := by
    have h1 : deriv (χ m) t = (m + 1 : ℝ)⁻¹ * deriv β ((m + 1 : ℝ)⁻¹ * t) :=
      deriv_comp_mul_left _ _ _
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans (hB _)
  set ρ : ℕ → ℝ × N → ℝ := fun m p => χ m p.1 * f m p
  have hρ (m : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (ρ m) :=
    ((hχ m).contMDiff.comp contMDiff_fst).mul (hf m)
  have hρM (m : ℕ) (p : ℝ × N) (hp : 2 * ((m : ℝ) + 1) < |p.1|) : ρ m p = 0 := by
    refine mul_eq_zero_of_left (β.zero_of_le_dist ?_) _
    rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hp.le
  have hsum (p : ℝ × N) : 0 ≤ ∑ i, ‖F.deriv i a p‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw : Measurable w :=
    (ha.continuous_norm.measurable.add (Finset.measurable_sum _ fun i _ =>
      (ha.stronglyMeasurable_deriv i).norm.measurable)).const_mul _
  have hρa (m : ℕ) (p : ℝ × N) : |ρ m p| ≤ ‖a p‖ := by
    rw [abs_mul, abs_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans (hfa m p)
  have hρw (m : ℕ) (p : ℝ × N) : |ρ m p| ≤ w p :=
    (hρa m p).trans ((le_add_of_nonneg_right (hsum p)).trans
      (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (hsum p)) (le_add_of_nonneg_left hB0)))
  have hρd (m : ℕ) (i : Fin 4) (p : ℝ × N) : |frameDeriv T.cylinder.frame i (ρ m) p| ≤ w p := by
    have h1 : |frameDeriv T.cylinder.frame i (fun p : ℝ × N => χ m p.1) p| ≤ B := by
      have h2 := ((hχ m).contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (M := ℝ)
        (N := N))).mdifferentiable (by simp) p
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (congrArg abs (frameDeriv_cylinderFrame_zero h2)).trans_le (hχd m p.1)
      · exact (congrArg abs ((frameDeriv_cylinderFrame_succ h2 i).trans
          (frameDeriv_fun_const T.frame i (χ m p.1) p.2))).trans_le (abs_zero.trans_le hB0)
    have h2 := ((hχ m).contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I) (M := ℝ)
      (N := N))).mdifferentiable (by simp) p
    have h3 := frameDeriv_fun_mul (e := T.cylinder.frame) (i := i) h2
      ((hf m).mdifferentiable (by simp) p)
    rw [show frameDeriv T.cylinder.frame i (ρ m) p = _ from h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, Function.comp_apply, abs_of_nonneg β.nonneg]
    have h4 : |frameDeriv T.cylinder.frame i (f m) p| ≤ ∑ i, ‖F.deriv i a p‖ := by
      refine ((hfd m i p).trans_eq (abs_norm _)).trans ?_
      exact Finset.single_le_sum (f := fun i => ‖F.deriv i a p‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    calc _ ≤ 1 * (∑ i, ‖F.deriv i a p‖) + B * ‖a p‖ :=
          add_le_add (mul_le_mul β.le_one h4 (abs_nonneg _) zero_le_one)
            (mul_le_mul h1 (hfa m p) (abs_nonneg _) hB0)
      _ ≤ w p := by
          simp only [w]
          nlinarith [hsum p, norm_nonneg (a p), mul_nonneg hB0 (hsum p)]
  have hX : eLpNorm w 2 T.cylinder.volume ≤ (B + 1).toNNReal * (eLpNorm a 2 T.cylinder.volume +
      ∑ i, eLpNorm (F.deriv i a) 2 T.cylinder.volume) := by
    have h1 (i : Fin 4) : AEStronglyMeasurable (fun p => ‖F.deriv i a p‖)
        T.cylinder.volume := (ha.stronglyMeasurable_deriv i).norm.aestronglyMeasurable
    have h2 := eLpNorm_const_smul (B + 1) (fun p => ‖a p‖ + ∑ i, ‖F.deriv i a p‖) 2
      T.cylinder.volume
    rw [Real.enorm_of_nonneg (by positivity)] at h2
    refine h2.trans_le (mul_le_mul_right ?_ _)
    refine (eLpNorm_add_le ha.continuous_norm.measurable.aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => h1 i) one_le_two).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_norm]
    · have h3 := eLpNorm_sum_le (s := Finset.univ) (fun i _ => h1 i) one_le_two
      simp only [eLpNorm_norm] at h3
      refine le_of_eq_of_le (congrArg (eLpNorm · 2 T.cylinder.volume) ?_) h3
      exact funext fun p => by simp
  have h1 (m : ℕ) := hS hq hr hB' (hρ m) (hρM m) hw (hρw m) (hρd m)
  rw [show S * (B + 1).toNNReal * (B' + C) * C = S * (B' + C) * C * (B + 1).toNNReal by ring,
    ENNReal.coe_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hX _)
  have hqc := hq.contMDiff.continuous
  have hqs (y : ℝ × EuclideanSpace ℝ (Fin 2)) : Continuous fun s : ℝ => (y.1, q (s, y.2)) :=
    continuous_const.prodMk (hqc.comp (continuous_id.prodMk continuous_const))
  refine eLpNorm_six_le_of_tendsto (fun m => ?_) (fun y => ?_) h1
  · have h2 : Continuous fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => ρ m (z.2.1, q (z.1, z.2.2)) :=
      (hρ m).continuous.comp ((continuous_fst.comp continuous_snd).prodMk (hqc.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    exact h2.enorm.measurable.lintegral_prod_left'
  · refine tendsto_lintegral_of_dominated_convergence (fun s => ‖a (y.1, q (s, y.2))‖ₑ)
      (fun m => ((hρ m).continuous.comp (hqs y)).enorm.measurable)
      (fun m => ae_of_all _ fun s => ?_) ?_ (ae_of_all _ fun s => ?_)
    · show ‖ρ m (y.1, q (s, y.2))‖ₑ ≤ ‖a (y.1, q (s, y.2))‖ₑ
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hρa m _)
    · have h2 := ((ha.continuous_norm.comp (hqs y)).continuousOn.integrableOn_Icc
        (μ := volume) (a := 0) (b := c)).2
      simpa [HasFiniteIntegral] using h2.ne
    · set p := (y.1, q (s, y.2))
      have h2 : Filter.Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹ * y.1) Filter.atTop (nhds (0 * y.1)) :=
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
          Filter.Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) Filter.atTop (nhds 0)).mul_const _
      have h3 := ((β.continuous.tendsto _).comp h2).mul (hfl p)
      rw [zero_mul, β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul] at h3
      have h4 := h3.enorm
      rw [enorm_norm] at h4
      exact h4

variable {ι : Type*} [Fintype ι]

/-- From the discs of parameters to a part of one of the tori. -/
theorem eLpNorm_six_average_le [BoundarylessManifold I N] [SecondCountableTopology N]
    {T : MetricFrame I N 3} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T.cylinder V}
    {q : ι → ℝ × EuclideanSpace ℝ (Fin 2) → N} (hq : ∀ j, Continuous (q j)) {k : ι}
    (b : Box T (q k)) {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hqK : MeasurableSet (q k '' K))
    {y : N → EuclideanSpace ℝ (Fin 2)} (hy : Measurable y)
    (hyb : ∀ x ∈ q k '' K, y x = (b.map.invFun x).2) {A : ℝ≥0} (hA : 1 ≤ A) {r : ℝ}
    (hle : (T.volume.restrict (q k '' K)).map y ≤
      (A : ℝ≥0∞) • volume.restrict (Metric.closedBall 0 r)) {c : ℝ} {a : ℝ × N → V}
    (ha : F.IsSmooth a) {X : ℝ≥0∞} (hX : ∀ j, eLpNorm (fun y : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ∫⁻ s in Icc 0 c, ‖a (y.1, q j (s, y.2))‖ₑ) 6
        (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) ≤ X) :
    eLpNorm (fun p : ℝ × N => (q k '' K).indicator
      (fun x => ∑ j, ∫⁻ s in Icc 0 c, ‖a (p.1, q j (s, (b.map.invFun x).2))‖ₑ) p.2) 6
      T.cylinder.volume ≤ A * (Fintype.card ι * X) := by
  have hmap : (T.cylinder.volume.restrict (univ ×ˢ (q k '' K))).map (Prod.map id y) ≤
      (A : ℝ≥0∞) • volume.restrict (univ ×ˢ Metric.closedBall 0 r) := by
    rw [T.volume_cylinder, ← Measure.prod_restrict, ← Measure.map_prod_map _ _ measurable_id hy,
      Measure.map_id, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hle
  set G : ι → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun j z =>
    ∫⁻ s in Icc 0 c, ‖a (z.1, q j (s, z.2))‖ₑ
  have hG (j : ι) : Measurable (G j) := by
    have h2 : Continuous fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
        ‖a (z.2.1, q j (z.1, z.2.2))‖ :=
      ha.continuous_norm.comp ((continuous_fst.comp continuous_snd).prodMk ((hq j).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have h3 : Measurable fun z : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
        ‖a (z.2.1, q j (z.1, z.2.2))‖ₑ := by
      simpa using h2.enorm.measurable
    exact h3.lintegral_prod_left'
  have hGs : Measurable (∑ j, G j) := by
    rw [show ∑ j, G j = fun z => ∑ j, G j z from funext fun z => Finset.sum_apply _ _ _]
    exact Finset.measurable_sum _ fun j _ => hG j
  have h1 : (fun p : ℝ × N => (q k '' K).indicator
        (fun x => ∑ j, ∫⁻ s in Icc 0 c, ‖a (p.1, q j (s, (b.map.invFun x).2))‖ₑ) p.2) =
      (univ ×ˢ (q k '' K)).indicator ((∑ j, G j) ∘ Prod.map id y) := by
    refine funext fun p => ?_
    by_cases hp : p.2 ∈ q k '' K
    · rw [indicator_of_mem hp, indicator_of_mem (mk_mem_prod (mem_univ _) hp), ← hyb _ hp]
      simp [G]
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp h.2]
  calc _ = eLpNorm ((∑ j, G j) ∘ Prod.map id y) 6
          (T.cylinder.volume.restrict (univ ×ˢ (q k '' K))) := by
        rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict (MeasurableSet.univ.prod hqK)]
    _ = eLpNorm (∑ j, G j) 6
          ((T.cylinder.volume.restrict (univ ×ˢ (q k '' K))).map (Prod.map id y)) := by
        rw [eLpNorm_map_measure hGs.aestronglyMeasurable (measurable_id.prodMap hy).aemeasurable]
    _ ≤ A * eLpNorm (∑ j, G j) 6 (volume.restrict (univ ×ˢ Metric.closedBall 0 r)) :=
        PropertyP.eLpNorm_le_mul_of_le_smul hmap hA (by norm_num) _
    _ ≤ A * (Fintype.card ι * X) := by
        gcongr
        refine (eLpNorm_sum_le (fun j _ => (hG j).aestronglyMeasurable) (by norm_num)).trans
          ((Finset.sum_le_card_nsmul _ _ X fun j _ => hX j).trans_eq ?_)
        rw [Finset.card_univ, nsmul_eq_mul]

end FurtherProofs.InstantonKnot
