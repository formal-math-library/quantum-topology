/-
Integration by parts up to the boundary for weak gradients.
-/
import Canon.Lemmas.Gauge.NahmPole.WeakChain
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Cutoff

/-!
# Integration by parts against singular functions

A weak gradient on an open set over the boundary may be tested against smooth functions that grow
like `1/y` at the boundary, if the function and its gradient are small enough there.

## Main results

* `KapustinWitten.IsWeakGradientOn.integral_singular`: this statement.
-/

open Set MeasureTheory Filter KapustinWitten.KnotEstimate
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten.IsWeakGradientOn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O K : Set Coord} {f : Coord → V}
  {g : Fin 4 → Coord → V} {k : Coord → ℝ} {C : ℝ} {μ : Fin 4}

/-- **Integration by parts** against functions that grow like `1/y`. -/
theorem integral_singular (h : IsWeakGradientOn O f g) (hO : IsOpen O) (hO3 : ∀ z ∈ O, 0 < z 3)
    (hk : ContDiffOn ℝ ∞ k O) (hK : IsCompact K) (hKO : K ∩ {z | 0 < z 3} ⊆ O)
    (hk0 : ∀ z ∈ O, z ∉ K → k z = 0) (hC : ∀ z ∈ O, ‖k z‖ ≤ C / z 3)
    (hC' : ∀ z ∈ O, ‖fderiv ℝ k z (Pi.single μ 1)‖ ≤ C / z 3 ^ 2)
    (hfm : AEStronglyMeasurable f (volume.restrict O))
    (hgm : AEStronglyMeasurable (g μ) (volume.restrict O))
    (hf : IntegrableOn (fun z => ‖f z‖ / z 3 ^ 2) O)
    (hg : IntegrableOn (fun z => ‖g μ z‖ / z 3) O) :
    IntegrableOn (fun z => fderiv ℝ k z (Pi.single μ 1) • f z + k z • g μ z) O ∧
      ∫ z in O, (fderiv ℝ k z (Pi.single μ 1) • f z + k z • g μ z) = 0 := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  let κ : ℕ → Coord → ℝ := fun n z => heightCutoff (δ n) z * k z
  have hκ : ∀ n, ContDiffOn ℝ ∞ (κ n) O := fun n => (contDiff_cutoffs (δ n) 1).1.contDiffOn.mul hk
  have hc1 : ∀ n z, ‖heightCutoff (δ n) z‖ ≤ 1 := fun n z => by
    rw [heightCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hone : ∀ n, ∀ z : Coord, δ n ≤ z 3 → heightCutoff (δ n) z = 1 := fun n z hz =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ (hδ n)]
      linarith)
  have hfd : ∀ n, ∀ z ∈ O, fderiv ℝ (κ n) z (Pi.single μ 1) =
      heightCutoff (δ n) z * fderiv ℝ k z (Pi.single μ 1) +
        k z * fderiv ℝ (heightCutoff (δ n)) z (Pi.single μ 1) := fun n z hz => by
    have h1 := ((contDiff_cutoffs (δ n) 1).1.differentiable (by simp) z).hasFDerivAt
    have h2 := ((hk.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ (κ n) z = _ from (h1.mul h2).fderiv]
    simp
  -- the identity for the functions that are cut off
  have hn : ∀ n, ∫ z in O, fderiv ℝ (κ n) z (Pi.single μ 1) • f z = -∫ z in O, κ n z • g μ z :=
    fun n => by
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_test_eq hO (k := κ n)
      (hK.inter_right (isClosed_le continuous_const (continuous_apply (3 : Fin 4)) :
        IsClosed {z : Coord | δ n / 2 ≤ z 3}))
      (fun z hz => hKO ⟨hz.1, (half_pos (hδ n)).trans_le hz.2⟩) (hκ n) fun z hz hzK => by
        by_cases hzK' : z ∈ K
        · have : z 3 < δ n / 2 := not_le.1 fun h => hzK ⟨hzK', h⟩
          refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
          rw [sub_nonpos, div_le_one (hδ n)]
          linarith
        · exact mul_eq_zero_of_right _ (hk0 z hz hzK')
    have h5 := h χ h1 h2 h3 μ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun z hz => by
        simp [fderiv_of_notMem_tsupport ℝ fun hm => hz (h3 hm)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (f := fun z => χ z • g μ z)
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport fun hm => hz (h3 hm)]] at h5
    refine (setIntegral_congr_fun hO.measurableSet fun z hz => ?_).trans (h5.trans
      (congrArg Neg.neg (setIntegral_congr_fun hO.measurableSet fun z hz => ?_)))
    · show fderiv ℝ (κ n) z (Pi.single μ 1) • f z = fderiv ℝ χ z (Pi.single μ 1) • f z
      rw [(eventuallyEq_of_mem (hO.mem_nhds hz) h4).fderiv_eq]
    · exact congrArg (· • g μ z) (h4 hz)
  -- both sides converge
  have hev : ∀ z ∈ O, ∀ᶠ n in atTop, δ n < z 3 := fun z hz =>
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hO3 z hz)
  have hm := ae_restrict_mem (μ := volume) hO.measurableSet
  have t1 : Tendsto (fun n => ∫ z in O, fderiv ℝ (κ n) z (Pi.single μ 1) • f z) atTop
      (𝓝 (∫ z in O, fderiv ℝ k z (Pi.single μ 1) • f z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 5 * C * (‖f z‖ / z 3 ^ 2))
      (fun n => ?_) (hf.const_mul _) (fun n => ?_) ?_
    · exact ((((hκ n).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
        continuousOn_const).aestronglyMeasurable hO.measurableSet).smul hfm
    · filter_upwards [hm] with z hz
      have h3 := hO3 z hz
      have h4 := ((fderiv ℝ (heightCutoff (δ n)) z).le_opNorm (Pi.single μ 1)).trans
        (mul_le_mul (norm_fderiv_heightCutoff (hδ n) h3).1 (by rw [Pi.norm_single, norm_one])
          (norm_nonneg _) (by positivity))
      have h5 : ‖fderiv ℝ (κ n) z (Pi.single μ 1)‖ ≤ 5 * C / z 3 ^ 2 := by
        rw [hfd n z hz]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        calc _ ≤ 1 * (C / z 3 ^ 2) + C / z 3 * (4 / z 3 * 1) :=
              add_le_add (mul_le_mul (hc1 n z) (hC' z hz) (norm_nonneg _) zero_le_one)
                (mul_le_mul (hC z hz) h4 (norm_nonneg _) ((norm_nonneg _).trans (hC z hz)))
          _ = _ := by field_simp; ring
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans_eq (by ring)
    · filter_upwards [hm] with z hz
      refine tendsto_const_nhds.congr' ((hev z hz).mono fun n hn => ?_)
      simp [hfd n z hz, hone n z hn.le, (norm_fderiv_heightCutoff (hδ n) (hO3 z hz)).2 hn.le]
  have t2 : Tendsto (fun n => ∫ z in O, κ n z • g μ z) atTop (𝓝 (∫ z in O, k z • g μ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C * (‖g μ z‖ / z 3))
      (fun n => ?_) (hg.const_mul _) (fun n => ?_) ?_
    · exact ((hκ n).continuousOn.aestronglyMeasurable hO.measurableSet).smul hgm
    · filter_upwards [hm] with z hz
      rw [norm_smul, norm_mul]
      calc _ ≤ 1 * (C / z 3) * ‖g μ z‖ := by
            gcongr
            · exact hc1 n z
            · exact hC z hz
        _ = _ := by ring
    · filter_upwards [hm] with z hz
      refine tendsto_const_nhds.congr' ((hev z hz).mono fun n hn => ?_)
      simp [κ, hone n z hn.le]
  have i1 : IntegrableOn (fun z => fderiv ℝ k z (Pi.single μ 1) • f z) O := by
    refine (hf.const_mul C).mono' ((((hk.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
      continuousOn_const).aestronglyMeasurable hO.measurableSet).smul hfm) ?_
    filter_upwards [hm] with z hz
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hC' z hz) (norm_nonneg _)).trans_eq (by ring)
  have i2 : IntegrableOn (fun z => k z • g μ z) O := by
    refine (hg.const_mul C).mono' ((hk.continuousOn.aestronglyMeasurable hO.measurableSet).smul
      hgm) ?_
    filter_upwards [hm] with z hz
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)).trans_eq (by ring)
  exact ⟨i1.add i2, (integral_add i1 i2).trans
    (add_eq_zero_iff_eq_neg.2 (tendsto_nhds_unique (t1.congr hn) t2.neg))⟩

end KapustinWitten.IsWeakGradientOn

end
