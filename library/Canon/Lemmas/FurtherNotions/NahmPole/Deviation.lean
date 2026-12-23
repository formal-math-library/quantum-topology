/-
The deviation of a window from the pole, and the algebraic gauge near its boundary points.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.PolyhomogeneousAt
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.MatrixGauge
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.TangentialRegularity
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WindowBound
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WindowExpansion

/-!
# The deviation of a window from the pole

In a window the deviation of `y Φ` from the triple is `O(y^ε)`, with derivatives `O(y^(ε'-1))`, and
it is polyhomogeneous where `Φ` is.  In the gauge that it gives the fields are polyhomogeneous near
every boundary point.

## Main results

* `FurtherNotions.NahmPole.exists_norm_deviation_le`, `FurtherNotions.NahmPole.exists_norm_fderiv_le`: the
  bounds.
* `FurtherNotions.NahmPole.isPolyhomogeneousAt_algebraicGauge`: polyhomogeneity in the algebraic gauge.
-/

open Set Filter Topology KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

variable {ε : ℝ} {Ω K : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
  {A Φ : Coord → Fin 4 → 𝔸}

/-- The deviation decays. -/
theorem exists_norm_deviation_le (hw : IsPoleWindow G t ε Ω e A Φ) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K ∩ upperPart, ‖deviation t e Φ z‖ ≤ C * z 3 ^ ε := by
  obtain ⟨C, hC⟩ := exists_norm_scaled_sub_le hw hK hKΩ
  refine ⟨|C|, abs_nonneg C, fun z hz => (pi_norm_le_iff_of_nonneg
    (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (le_of_lt hz.2) _))).2 fun a => ?_⟩
  have h := (hC z hz a.castSucc).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (le_of_lt hz.2) _))
  simpa [deviation] using h

/-- The deviation is smooth for `y > 0`. -/
theorem contDiffOn_deviation (hw : IsPoleWindow G t ε Ω e A Φ) :
    ContDiffOn ℝ ∞ (deviation t e Φ) (Ω ∩ upperPart) :=
  contDiffOn_pi.2 fun a => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).smul
    (ContDiffOn.sum fun μ _ => ((contDiffOn_inv_apply hw.coframe
      (fun z hz => (hw.det_pos z hz).ne') μ a.castSucc).mono inter_subset_left).smul
        (hw.higgs μ))).sub contDiffOn_const

/-- The deviation has values in the Lie algebra. -/
theorem deviation_mem (htL : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hw : IsPoleWindow G t ε Ω e A Φ) {z : Coord} (hz : z ∈ Ω ∩ upperPart) (a : Fin 3) :
    deviation t e Φ z a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
  sub_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (hw.mem z hz μ).2)) (htL a)

/-- The deviation is polyhomogeneous where the Higgs field is. -/
theorem isPolyhomogeneousAt_deviation [FiniteDimensional ℝ 𝔸] (hw : IsPoleWindow G t ε Ω e A Φ)
    {z₀ : Coord} (hz₀ : z₀ ∈ Ω) (hΦ : IsPolyhomogeneousAt Φ z₀) :
    IsPolyhomogeneousAt (deviation t e Φ) z₀ := by
  have hJ : ContDiffOn ℝ ∞ (fun z : Coord => ContinuousLinearMap.pi fun a : Fin 3 =>
      ∑ μ, (z 3 * (e z)⁻¹ μ a.castSucc) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) μ)
      (Ω ∩ closedUpperPart) := contDiffOn_clm_apply.2 fun X => contDiffOn_pi.2 fun a => by
    simp only [ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply]
    exact ContDiffOn.sum fun μ _ => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).mul
      ((contDiffOn_inv_apply hw.coframe (fun z hz => (hw.det_pos z hz).ne') μ a.castSucc).mono
        inter_subset_left)).smul contDiffOn_const
  refine hΦ.affine hw.isOpen hz₀ hJ (contDiffOn_const (c := fun a => -t a)) fun z _ =>
    funext fun a => ?_
  simp [deviation, frameComp, Finset.smul_sum, smul_smul, sub_eq_add_neg]

end Algebra

/-- Bounds by powers of the height near the points of a compact set give one on it. -/
theorem exists_bound_of_forall_exists {f : Coord → ℝ} {p : ℝ} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ C, ∀ w ∈ V ∩ upperPart, f w ≤ C * w 3 ^ p) :
    ∃ C, ∀ z ∈ K ∩ upperPart, f z ≤ C * z 3 ^ p := by
  refine hK.induction_on (p := fun A => ∃ C, ∀ z ∈ A ∩ upperPart, f z ≤ C * z 3 ^ p) ⟨0, by simp⟩
    (fun A B hAB ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hAB hz.1, hz.2⟩⟩)
    (fun A B ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.1.elim
      (fun hA => (hC z ⟨hA, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hz.2) _)))
      fun hB => (hC' z ⟨hB, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hz.2) _))⟩)
    fun z hz => ?_
  obtain ⟨V, hV, hzV, hC⟩ := h z hz
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV), hC⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {A Φ : Coord → Fin 4 → Matrix n n ℂ}
  {δ C₀ : ℝ} {km hm : (Fin 3 → Matrix n n ℂ) → Matrix n n ℂ} {U K₀ : Set (Fin 3 → Matrix n n ℂ)}
  {R : (Fin 3 → Matrix n n ℂ) → Matrix n n ℂ →L[ℝ] Matrix n n ℂ}

/-- **The algebraic gauge near a boundary point.**  The fields in it are polyhomogeneous. -/
theorem isPolyhomogeneousAt_algebraicGauge (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hgm : IsGaugeMap G t δ C₀ km hm U K₀ R)
    (hw : IsPoleWindow G t ε Ω e A Φ) {z₀ : Coord} (hz₀ : z₀ ∈ Ω) (hz0 : z₀ 3 = 0) :
    (∃ V, IsOpen V ∧ z₀ ∈ V ∧ ∃ C, ∀ z ∈ V ∩ upperPart, ∀ μ,
      ‖fderiv ℝ (deviation t e Φ) z (Pi.single μ 1)‖ ≤ C * z 3 ^ (min ε (1 / 2) / 2 - 1)) ∧
    IsPolyhomogeneousAt (fun z μ => km (deviation t e Φ z) * A z μ * hm (deviation t e Φ z) +
      km (deviation t e Φ z) * fderiv ℝ (fun w => hm (deviation t e Φ w)) z (Pi.single μ 1)) z₀ ∧
    IsPolyhomogeneousAt
      (fun z μ => km (deviation t e Φ z) * Φ z μ * hm (deviation t e Φ z)) z₀ := by
  obtain ⟨Ω', hΩ', hz₀', -, hC, hfix⟩ := exists_fixedWindow_of_gaugeMap
    (fun a => Submodule.subset_span (ht.1 a))
    (fun γ X hγ h0 hm => KnotPoleEmpty.deriv_mem_lieAlgebra hG hγ h0 hm) hgm hw
    (fun l b K hK hKΩ => hw.exists_covIter_bound hG l b hK hKΩ) hz₀ hz0
  let _ := Gauge.frobeniusInner n
  obtain ⟨proj, cl, hpm⟩ := exists_isPoleModel hG ht
  obtain ⟨σ, hσ, htan⟩ := hfix.exists_isTangentialUpTo hpm
  obtain ⟨hA, hΦ⟩ := hfix.isPolyhomogeneousOn hpm hσ htan
  exact ⟨⟨Ω', hΩ', hz₀', hC⟩, ⟨Ω', hΩ', hz₀', hA⟩, ⟨Ω', hΩ', hz₀', hΦ⟩⟩

/-- The derivatives of the deviation. -/
theorem exists_norm_fderiv_le (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hw : IsPoleWindow G t ε Ω e A Φ) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (μ : Fin 4) : ∃ C, ∀ z ∈ K ∩ upperPart,
      ‖fderiv ℝ (deviation t e Φ) z (Pi.single μ 1)‖ ≤ C * z 3 ^ (min ε (1 / 2) / 2 - 1) := by
  obtain ⟨δ, C₀, km, hm, U, K₀, R, hgm⟩ := exists_isGaugeMap hG ht
  refine exists_bound_of_forall_exists hK fun z hz => ?_
  rcases lt_trichotomy (z 3) 0 with h0 | h0 | h0
  · exact ⟨{w | w 3 < 0}, isOpen_lt (continuous_apply 3) continuous_const, h0, 0,
      fun w hw => absurd (show 0 < w 3 from hw.2) (not_lt.2 (le_of_lt hw.1))⟩
  · obtain ⟨V, hV, hzV, C, hC⟩ :=
      (isPolyhomogeneousAt_algebraicGauge hG ht hgm hw (hKΩ hz) h0).1
    exact ⟨V, hV, hzV, C, fun w hw => hC w hw μ⟩
  · have hO := (hw.isOpen.inter isOpen_upperPart).mem_nhds ⟨hKΩ hz, h0⟩
    have hc : ContinuousAt (fun w => ‖fderiv ℝ (deviation t e Φ) w (Pi.single μ 1)‖ *
        w 3 ^ (-(min ε (1 / 2) / 2 - 1))) z :=
      ((((contDiffOn_deviation hw).fderiv_of_isOpen (hw.isOpen.inter isOpen_upperPart)
        (m := ∞) le_rfl).continuousOn.continuousAt hO).clm_apply continuousAt_const).norm.mul
          ((continuous_apply (3 : Fin 4)).continuousAt.rpow_const (Or.inl h0.ne'))
    obtain ⟨C, hC⟩ := exists_gt (‖fderiv ℝ (deviation t e Φ) z (Pi.single μ 1)‖ *
      z 3 ^ (-(min ε (1 / 2) / 2 - 1)))
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (hc.eventually_lt_const hC)
    refine ⟨V, hVo, hzV, C, fun w hw => ?_⟩
    have h1 := (hV w hw.1).le
    rwa [Real.rpow_neg (le_of_lt hw.2), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hw.2 _)] at h1

end FurtherNotions.NahmPole

end
