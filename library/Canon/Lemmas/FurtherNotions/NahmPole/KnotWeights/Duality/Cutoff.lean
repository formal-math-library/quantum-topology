/-
Solutions of the system of a model with a finite weighted norm.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic

/-!
# Solutions with a finite weighted norm

A smooth solution on the half space with a finite norm at the weight `1` in the height vanishes if
the bound holds there: cut it off at `y = 1 / n`, at `R = 1 / n` and at `|z| = n`.  The derivative
of the cut-off is at most a multiple of `y⁻¹`, so the image of the product tends to zero by
dominated convergence.

## Main definitions

* `KapustinWitten.KnotEstimate.fullCutoff`: the cut-off.

## Main results

* `KapustinWitten.KnotEstimate.System.HasBound.eq_zero`: such a solution vanishes.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The cut-off in the height, off the knot and at infinity. -/
def fullCutoff (n : ℕ) (z : Coord) : ℝ := heightCutoff (1 / (n + 1)) z * knotCutoff (n + 1) z

/-- It is smooth. -/
theorem contDiff_fullCutoff (n : ℕ) : ContDiff ℝ ∞ (fullCutoff n) :=
  (contDiff_cutoffs _ 1).1.mul (contDiff_cutoffs 1 _).2

/-- Its derivative is at most `76 / y`. -/
theorem norm_fderiv_fullCutoff_le (n : ℕ) {z : Coord} (hz : 0 < z 3) :
    ‖fderiv ℝ (fullCutoff n) z‖ ≤ 76 / z 3 := by
  have hd : ∀ {φ : Coord → ℝ}, ContDiff ℝ ∞ φ → DifferentiableAt ℝ φ z :=
    fun h => h.differentiable (by simp) z
  have h1 := (norm_fderiv_heightCutoff (δ := 1 / (n + 1)) (by positivity) hz).1
  have h2 := (norm_fderiv_knotCutoff (N := n + 1) (by positivity) hz).1
  have h3 : 72 / axisDist z ≤ 72 / z 3 :=
    div_le_div_of_nonneg_left (by norm_num) hz (axisDist_pos hz).2
  have a1 : |heightCutoff (1 / (n + 1)) z| ≤ 1 := by
    rw [heightCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have a2 : |knotCutoff (n + 1) z| ≤ 1 := by
    rw [knotCutoff, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  rw [show fullCutoff n = fun w => heightCutoff (1 / (n + 1)) w * knotCutoff (n + 1) w from rfl,
    fderiv_fun_mul (hd (contDiff_cutoffs _ 1).1) (hd (contDiff_cutoffs 1 _).2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ 1 * (72 / z 3) + 1 * (4 / z 3) := by gcongr; exact h2.trans h3
    _ = _ := by ring

/-- At each point of the half space it is one near the point from some number on. -/
theorem eventually_fullCutoff {z : Coord} (hz : 0 < z 3) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ w in 𝓝 z, fullCutoff n w = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / z 3),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑ i, z i ^ 2)] with n h1 h2
  have hc : Continuous fun w : Coord => ∑ i, w i ^ 2 := by fun_prop
  filter_upwards [(continuous_apply 3).continuousAt.eventually_const_lt (half_lt_self hz),
    hc.continuousAt.eventually_lt_const (lt_add_one _)] with w h3 h4
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h5 : 2 ≤ (n + 1) * w 3 := by
    rw [div_le_iff₀ hz] at h1
    nlinarith
  have h6 : 2 ^ 2 ≤ ((n + 1) * w 3) ^ 2 := pow_le_pow_left₀ zero_le_two h5 2
  rw [fullCutoff, heightCutoff, knotCutoff, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul, one_mul]
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) + 1))
      (add_nonneg (sq_nonneg (w 1)) (sq_nonneg (w 2)))]
  · rw [div_div_eq_mul_div, div_one]
    linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A field smooth on the half space is a test field after the cut-off. -/
theorem isTestFour_fullCutoff {v : Coord → F} (hv : ContDiffOn ℝ ∞ v upperFour) (n : ℕ) :
    IsTestFour fun z => fullCutoff n z • v z := by
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨K, hK, hKs, -⟩ := exists_support_knotCutoff (N := n + 1) (by positivity)
  have hK' := hK.inter_right (isClosed_le continuous_const
    (continuous_apply (3 : Fin 4)) : IsClosed {z : Coord | 1 / (n + 1) / 2 ≤ z 3})
  have hs : tsupport (fullCutoff n) ⊆ K ∩ {z | 1 / (n + 1) / 2 ≤ z 3} :=
    closure_minimal (fun z hz => ⟨hKs (subset_tsupport _ (right_ne_zero_of_mul hz)), by
      have h := left_ne_zero_of_mul hz
      rw [heightCutoff, Ne, Real.smoothTransition.zero_iff_nonpos, not_le, sub_pos,
        one_lt_div hn] at h
      exact (div_le_iff₀' two_pos).2 h.le⟩) hK'.isClosed
  have hs' := (tsupport_smul_subset_left (fullCutoff n) v).trans hs
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hK'.of_isClosed_subset (isClosed_tsupport _) hs',
    hs'.trans fun z hz => (half_pos hn).trans_le hz.2⟩
  by_cases hz : z ∈ tsupport (fullCutoff n)
  · exact (contDiff_fullCutoff n).contDiffAt.smul (hv.contDiffAt
      (isOpen_upperFour.mem_nhds ((half_pos hn).trans_le (hs hz).2)))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    simp [hw]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : System F}

/-- **A solution with a finite norm vanishes.** -/
theorem HasBound.eq_zero {μ : ℝ} (h : S.HasBound μ 1) {v : Coord → F}
    (hv : ContDiffOn ℝ ∞ v upperFour) (heq : ∀ z ∈ upperFour, S.op v z = 0)
    (hfin : weightMass μ 1 v ≠ ⊤) {z : Coord} (hz : 0 < z 3) : v z = 0 := by
  have hU := isOpen_upperFour.measurableSet
  obtain ⟨C, hC⟩ := h
  let u (n : ℕ) (z : Coord) : F := fullCutoff n z • v z
  have hu (n) : IsTestFour (u n) := isTestFour_fullCutoff hv n
  have hm {α β : ℝ} {g : Coord → F} (hg : ContinuousOn g upperFour) :
      AEMeasurable (fun z => ENNReal.ofReal ((axisWeight α β z * ‖g z‖) ^ 2))
        (volume.restrict upperFour) :=
    ((((contDiffOn_axisWeight α β).continuousOn.mul hg.norm).pow 2).aemeasurable hU).ennreal_ofReal
  -- the images of the cut solutions
  have e (n) (z) (hz : z ∈ upperFour) : S.op (u n) z =
      ∑ i, fderiv ℝ (fullCutoff n) z (Pi.single i 1) • S.allSymbol i (v z) := by
    rw [S.op_smul ((contDiff_fullCutoff n).differentiable (by simp) z)
      ((hv.contDiffAt (isOpen_upperFour.mem_nhds hz)).differentiableAt (by simp)), heq z hz,
      smul_zero, zero_add]
  have hlim : Tendsto (fun n => weightMass (μ - 1) (1 - 1) (S.op (u n))) atTop (𝓝 0) := by
    refine (tendsto_lintegral_of_dominated_convergence' (f := 0)
      (fun z => ENNReal.ofReal (304 ^ 2) *
        ENNReal.ofReal ((axisWeight (1 - μ) (-1) z * ‖v z‖) ^ 2))
      (fun n => hm (S.continuousOn_op (hu n).1.contDiffOn)) (fun n => ?_) ?_ ?_).trans_eq (by simp)
    · filter_upwards [ae_restrict_mem hU] with z hz
      have hz3 : 0 < z 3 := hz
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (axisWeight_pos _ _ hz).le
        (norm_nonneg _)) ?_ 2)
      rw [e n z hz]
      refine (mul_le_mul_of_nonneg_left ((S.norm_sum_allSymbol_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_fderiv_fullCutoff_le n hz)
          zero_le_four) (norm_nonneg _))) (axisWeight_pos _ _ hz).le).trans_eq ?_
      simp only [axisWeight, sub_self, neg_zero, Real.rpow_zero, Real.rpow_neg_one]
      ring_nf
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    · filter_upwards [ae_restrict_mem hU] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_fullCutoff hz] with n hn
      have : fderiv ℝ (fullCutoff n) z = 0 :=
        (EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) hn).trans (fderiv_const_apply 1)
      simp [e n z hz, this]
  have h0 : weightMass μ 1 v = 0 := by
    refine le_antisymm ?_ zero_le
    calc weightMass μ 1 v
        = ∫⁻ z in upperFour, liminf (fun n => ENNReal.ofReal
            ((axisWeight (1 - μ) (-1) z * ‖u n z‖) ^ 2)) atTop := by
          refine setLIntegral_congr_fun hU fun z hz => (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_fullCutoff hz] with n hn
          simp [u, hn.self_of_nhds]
      _ ≤ liminf (fun n => weightMass μ 1 (u n)) atTop :=
          lintegral_liminf_le' fun n => hm (hu n).1.continuous.continuousOn
      _ ≤ liminf (fun n => C * weightMass (μ - 1) (1 - 1) (S.op (u n))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => hC _ (hu n))
      _ = 0 := by
          simpa using (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.coe_ne_top)).liminf_eq
  have hae : v =ᵐ[volume.restrict upperFour] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' (hm hv.continuousOn)).1 h0, ae_restrict_mem hU]
      with z h1 hz
    have h2 := (ENNReal.ofReal_eq_zero.1 h1).antisymm (sq_nonneg _)
    exact norm_eq_zero.1 ((mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).resolve_left
      (axisWeight_pos _ _ hz).ne')
  exact Measure.eqOn_open_of_ae_eq hae isOpen_upperFour hv.continuousOn continuousOn_const hz

end KapustinWitten.KnotEstimate.System

end
