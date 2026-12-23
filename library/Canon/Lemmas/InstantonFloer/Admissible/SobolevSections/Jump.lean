/-
Sections over the cylinder with a jump in time are square integrable and have no square integrable
derivative.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareIntegrable

/-!
# Sections with a jump

A pair that is switched on at the time `0` and off at the time `1` lies in `exp (-ε t) L²`, but not
in `exp (-ε t) L²₁`.

## Main results

* `InstantonFloer.Admissible.mk_jump_mem_sobolevSpace`,
  `InstantonFloer.Admissible.mk_jump_notMem_sobolevSpace`: these two facts.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

open Classical in
/-- The pair `w` between the times `0` and `1`. -/
def jump (w : FramePair A) (t : ℝ) : FramePair A := if t ∈ Ioo (0 : ℝ) 1 then w else 0

/-- Sections with a jump are not in `exp (-ε t) L²_k` for `k ≥ 1`. -/
theorem mk_jump_notMem_sobolevSpace {w : FramePair A} (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2)
    (h0 : w ≠ 0) (ε : ℝ) (k : ℕ) :
    (Submodule.Quotient.mk (jump w) : SectionClass A) ∉ sobolevSpace P ε (k + 1) := by
  intro hm
  obtain ⟨i, x, r, hr, hrA, c, hc, hcw⟩ := exists_le_norm_of_ne_zero hw h0
  obtain ⟨K, hK, h⟩ :=
    exists_lintegral_sub_le_of_mem_sobolevSpace hm (isCompact_closedBall x r) hrA
  set V := volume (Metric.closedBall x r)
  have hV : V ≠ 0 := (Metric.measure_closedBall_pos _ _ hr).ne'
  set d := ENNReal.ofReal (Real.exp (-|ε|) * c) ^ 2
  have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have key (h' : ℝ) (h1 : h' ∈ Ioo (0 : ℝ) 1) : d * V ≤ ENNReal.ofReal h' * K := by
    have h2 : d * (ENNReal.ofReal h' * V) ≤ ENNReal.ofReal h' ^ 2 * K := by
      refine le_trans ?_ (h h' h1.1.le)
      have hv : volume (Ioc (-h') 0 ×ˢ Metric.closedBall x r) = ENNReal.ofReal h' * V := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_neg_eq_add, zero_add]
      rw [← hv, ← setLIntegral_const]
      refine setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_closedBall) fun p hp =>
        pow_le_pow_left' ?_ 2
      have e1 : valueAt (jump w) i p = 0 := by
        rw [valueAt, jump, if_neg fun h => absurd h.1 (not_lt.2 hp.1.2)]
        rfl
      have e2 : valueAt (jump w) i (p + (h', 0)) = (w.1 i p.2, w.2 i p.2) := by
        have h3 : p.1 + h' ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [hp.1.1], by linarith [hp.1.2, h1.2]⟩
        rw [valueAt, jump, if_pos (by simpa using h3)]
        simp
      rw [e1, e2, smul_zero, sub_zero, ← ofReal_norm, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.exp_le_exp.2 ?_) (hcw _ hp.2) hc.le
        (Real.exp_pos _).le)
      have h4 : |p.1 + h'| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.1], by
        linarith [hp.1.2, h1.2]⟩
      have h5 := neg_abs_le (ε * (p.1 + h'))
      rw [abs_mul] at h5
      nlinarith [abs_nonneg ε]
    have h3 : ENNReal.ofReal h' ≠ 0 := (ENNReal.ofReal_pos.2 h1.1).ne'
    refine (ENNReal.mul_le_mul_iff_right h3 ENNReal.ofReal_ne_top).1 ?_
    calc ENNReal.ofReal h' * (d * V) = d * (ENNReal.ofReal h' * V) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have hlim : Tendsto (fun h' : ℝ => ENNReal.ofReal h' * K) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := K)
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (.inr hK)
    simpa using h1
  have h2 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h' h1 using key h' h1)
  exact mul_ne_zero hd hV (le_antisymm h2 zero_le)

/-- A smooth function of the time that vanishes outside the times between `0` and `1` and tends to
`1` between them. -/
def plateau (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (n * t) * Real.smoothTransition (n * (1 - t))

theorem contDiff_plateau (n : ℕ) : ContDiff ℝ ∞ (plateau n) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem plateau_of_notMem {n : ℕ} {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : plateau n t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg h), zero_mul]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (x := n * (1 - t))
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 h)), mul_zero]

theorem plateau_mem_Icc (n : ℕ) (t : ℝ) : plateau n t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem eventually_plateau_eq_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, plateau n t = 1 := by
  have h1 := tendsto_natCast_atTop_atTop (R := ℝ).atTop_mul_const ht.1
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ).atTop_mul_const (sub_pos.2 ht.2)
  filter_upwards [h1.eventually_ge_atTop 1, h2.eventually_ge_atTop 1] with n h h'
  rw [plateau, Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le h',
    one_mul]

/-- These functions form a Cauchy sequence in `L²`. -/
theorem tendsto_lintegral_plateau {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set (Coord 3)} (hC : IsCompact C) {f : ℝ × Coord 3 → F} (hf : ContinuousOn f (univ ×ˢ C)) :
    Tendsto (fun n : ℕ × ℕ => ∫⁻ p in univ ×ˢ C,
      ‖(plateau n.1 p.1 - plateau n.2 p.1) • f p‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hC).exists_bound_of_continuousOn
    (hf.mono (prod_mono_left (subset_univ _)))
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ C) := MeasurableSet.univ.prod hC.measurableSet
  have hc (n : ℕ) : Continuous fun p : ℝ × Coord 3 => plateau n p.1 :=
    (contDiff_plateau n).continuous.comp continuous_fst
  have hlim := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := volume.restrict ((univ : Set ℝ) ×ˢ C)) (l := (atTop : Filter (ℕ × ℕ)))
    (F := fun n p => ‖(plateau n.1 p.1 - plateau n.2 p.1) • f p‖ₑ ^ 2) (f := fun _ => 0)
    ((Icc 0 1 ×ˢ C).indicator fun _ => ENNReal.ofReal B ^ 2) ?_ ?_ ?_ ?_
  · rwa [lintegral_zero] at hlim
  · exact .of_forall fun n => ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn
        (((hc n.1).sub (hc n.2)).continuousOn.smul hf))).aemeasurable hS
  · refine .of_forall fun n => (ae_restrict_iff' hS).2 (.of_forall fun p hp => ?_)
    by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ C := ⟨Ioo_subset_Icc_self h, hp.2⟩
      have h1 := plateau_mem_Icc n.1 p.1
      have h2 := plateau_mem_Icc n.2 p.1
      rw [indicator_of_mem hp', ← ofReal_norm, norm_smul]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)).trans (hB p hp'))) 2
    · rw [plateau_of_notMem h, plateau_of_notMem h, sub_self, zero_smul, enorm_zero]
      simp
  · rw [lintegral_indicator_const (measurableSet_Icc.prod hC.measurableSet)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ((Measure.restrict_apply_le _ _).trans_lt (isCompact_Icc.prod hC).measure_lt_top).ne
  · refine .of_forall fun p => tendsto_const_nhds.congr' ?_
    by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · have h1 := eventually_plateau_eq_one h
      rw [← prod_atTop_atTop_eq]
      filter_upwards [h1.prod_mk h1] with n hn
      rw [hn.1, hn.2, sub_self, zero_smul, enorm_zero]
      simp
    · refine .of_forall fun n => ?_
      beta_reduce
      rw [plateau_of_notMem h, plateau_of_notMem h, sub_self, zero_smul, enorm_zero]
      simp

/-- Sections with a jump are in `exp (-ε t) L²`. -/
theorem mk_jump_mem_sobolevSpace [CompactSpace M] {w : FramePair A}
    (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2) (ε : ℝ) :
    (Submodule.Quotient.mk (jump w) : SectionClass A) ∈ sobolevSpace P ε 0 := by
  have hW (i) : ContDiffOn ℝ ∞ (valueAt (fun _ => w) i) (univ ×ˢ A.domain i) :=
    ((hw.1.1 i).prodMk (contDiffOn_pi.2 fun μ => hw.2.1 i μ)).comp contDiffOn_snd fun p hp => hp.2
  refine ⟨jump w, fun n t => plateau n t • w, rfl, fun n => ⟨fun t =>
    (GaugeAnalysis.pairForms P).smul_mem _ hw, fun i =>
      ((contDiff_plateau n).comp contDiff_fst).contDiffOn.smul (hW i), 1, fun t ht => ?_⟩,
    tendsToIn_iff.2 ⟨fun i => .of_forall fun p => ?_, fun i C hC hCA => ?_⟩⟩
  · have h : t ∉ Ioo (0 : ℝ) 1 := fun h =>
      absurd ht (not_lt.2 (abs_le.2 ⟨by linarith [h.1], h.2.le⟩))
    exact (congrArg (· • w) (plateau_of_notMem h)).trans (zero_smul _ _)
  · by_cases h : p.1 ∈ Ioo (0 : ℝ) 1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_plateau_eq_one h] with n hn
      have e : jump w p.1 = plateau n p.1 • w := by rw [jump, if_pos h, hn, one_smul]
      rw [valueAt, valueAt, e]
    · refine tendsto_const_nhds.congr fun n => ?_
      have e : jump w p.1 = plateau n p.1 • w := by
        rw [jump, if_neg h, plateau_of_notMem h]
        exact (zero_smul ℝ w).symm
      rw [valueAt, valueAt, e]
  · have hlim := tendsto_lintegral_plateau hC (f := fun p => Real.exp (ε * p.1) •
      valueAt (fun _ => w) i p) ((ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1))
        (by fun_prop) (hW i)).continuousOn.mono (prod_mono_right hCA))
    refine hlim.congr fun n => ?_
    rw [normSq, Finset.sum_range_one]
    refine lintegral_congr fun p => ?_
    rw [enorm_iteratedFDeriv_zero, smul_comm, sub_smul]
    rfl

end InstantonFloer.Admissible
