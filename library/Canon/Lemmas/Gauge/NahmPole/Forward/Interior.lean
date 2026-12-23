/-
The a priori inequality in the interior for weak first derivatives.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.WeakGradient
import Canon.Lemmas.Analysis.NahmPole.SmoothApproximation
import Mathlib.Algebra.Order.Chebyshev

/-!
# The interior inequality on Sobolev classes

The a priori inequality for a system of Dirac type on an open set of the coordinate space holds
for square integrable functions with compact support in the set and square integrable weak
gradients: it passes to the limit along smooth approximations.

## Main results

* `KapustinWitten.exists_integral_gradient_sq_le`: the inequality.
-/

open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The interior inequality.**  For functions supported in a compact subset of `U`, a system of
Dirac type on `U` and the function itself bound the weak first derivatives in square mean. -/
theorem exists_integral_gradient_sq_le {U K : Set Coord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {a : Fin 4 → Coord → F →L[ℝ] F} (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) U)
    {G : Fin 4 → Fin 4 → Coord → ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (haG : ∀ i j, ∀ x ∈ U, ∀ p q, ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hpos : ∀ x ∈ U, ∀ p : Fin 4 → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Coord → F) (w : Fin 4 → Coord → F), MemLp v 2 volume →
      (∀ μ, MemLp (w μ) 2 volume) → (∀ z ∉ K, v z = 0) → (∀ μ, ∀ z ∉ K, w μ z = 0) →
      IsWeakGradientOn U v w →
      ∑ μ, ∫ z, ‖w μ z‖ ^ 2 ≤
        C * ((∫ z, ‖∑ μ, a μ z (w μ z)‖ ^ 2) + ∫ z, ‖v z‖ ^ 2) := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨r, hr, hrL⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨C, hC, hest⟩ := DiracSystem.exists_sum_integral_sq_le_on (μ := (volume : Measure Coord))
    hU hL hLU (fun i : Fin 4 => Pi.single i (1 : ℝ)) ha hG haG hpos
  obtain ⟨θ, hθ, hθc, hθU, -, W, -, hLW, hθ1⟩ := DiracSystem.exists_cutoff hL hU hLU
  set b : Fin 4 → Coord → F →L[ℝ] F := fun μ z => θ z • a μ z with hb
  have hbc : ∀ μ, Continuous (b μ) := fun μ =>
    (DiracSystem.contDiff_smul_of_contDiffOn hU hθ hθU (ha μ)).continuous
  choose M hM using fun μ => (hbc μ).bounded_above_of_compact_support
    (show HasCompactSupport (b μ) from hθc.smul_right)
  have hM0 : ∀ μ, 0 ≤ M μ := fun μ => (norm_nonneg _).trans (hM μ 0)
  have hba : ∀ {q : Fin 4 → Coord → F} {z}, (∀ μ, ∀ x ∉ L, q μ x = 0) →
      ∑ μ, b μ z (q μ z) = ∑ μ, a μ z (q μ z) := fun {q z} hq =>
    Finset.sum_congr rfl fun μ _ => by
      by_cases hz : z ∈ L
      · simp [hb, hθ1 z (hLW hz)]
      · simp [hq μ z hz]
  refine ⟨C, hC, fun v w hv hw hv0 hw0 hd => ?_⟩
  obtain ⟨φ, hφ, hφL, hφv, hφw⟩ := NahmPole.exists_smooth_approx hr hv hv0 hw
    (hd.hasWeakDeriv hU hK hKU hv0 hw0 hv hw)
  have hsub : ∀ n, tsupport (φ n) ⊆ L := fun n => (hφL n).trans (hrL.trans interior_subset)
  have hdc : ∀ n μ, Continuous fun z => fderiv ℝ (φ n) z (Pi.single μ 1) := fun n μ =>
    ((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdsupp : ∀ n μ, HasCompactSupport fun z => fderiv ℝ (φ n) z (Pi.single μ 1) := fun n μ =>
    HasCompactSupport.fderiv_apply ℝ (hL.of_isClosed_subset (isClosed_tsupport _) (hsub n)) _
  have hφ2 : ∀ n, MemLp (φ n) 2 volume := fun n =>
    (hφ n).continuous.memLp_of_hasCompactSupport
      (hL.of_isClosed_subset (isClosed_tsupport _) (hsub n))
  have hd2 : ∀ n μ, MemLp (fun z => fderiv ℝ (φ n) z (Pi.single μ 1)) 2 volume := fun n μ =>
    (hdc n μ).memLp_of_hasCompactSupport (hdsupp n μ)
  have hb2 : ∀ μ {q : Coord → F}, MemLp q 2 volume → MemLp (fun z => b μ z (q z)) 2 volume :=
    fun μ q hq => hq.of_le_mul (c := M μ)
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hbc μ).aestronglyMeasurable.prodMk hq.aestronglyMeasurable))
      (Eventually.of_forall fun z =>
        ((b μ z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM μ z) (norm_nonneg _)))
  set S : Coord → F := fun z => ∑ μ, b μ z (w μ z) with hSdef
  set Sn : ℕ → Coord → F := fun n z => ∑ μ, b μ z (fderiv ℝ (φ n) z (Pi.single μ 1)) with hSndef
  have hS2 : MemLp S 2 volume := memLp_finsetSum _ fun μ _ => hb2 μ (hw μ)
  have hSn2 : ∀ n, MemLp (Sn n) 2 volume := fun n => memLp_finsetSum _ fun μ _ => hb2 μ (hd2 n μ)
  have hSlim : Tendsto (fun n => ∫ z, ‖Sn n z - S z‖ ^ 2) atTop (𝓝 0) := by
    have hi : ∀ n μ, Integrable fun z =>
        M μ ^ 2 * ‖fderiv ℝ (φ n) z (Pi.single μ 1) - w μ z‖ ^ 2 := fun n μ =>
      ((hd2 n μ).sub (hw μ)).norm.integrable_sq.const_mul _
    refine squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _)
      (g := fun n => 4 * ∑ μ, M μ ^ 2 * ∫ z, ‖fderiv ℝ (φ n) z (Pi.single μ 1) - w μ z‖ ^ 2)
      (fun n => ?_) ?_
    · rw [Finset.mul_sum]
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun μ _ => (hi n μ).const_mul 4]
      refine integral_mono ((hSn2 n).sub hS2).norm.integrable_sq
        (integrable_finsetSum _ fun μ _ => (hi n μ).const_mul 4) fun z => ?_
      simp only [hSndef, hSdef, ← Finset.sum_sub_distrib, ← map_sub]
      refine ((pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum
        fun μ _ => ((b μ z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM μ z) (norm_nonneg _)))) 2).trans
        sq_sum_le_card_mul_sum_sq).trans_eq ?_
      simp [mul_pow, Finset.mul_sum]
    · simpa using (tendsto_finsetSum Finset.univ fun μ _ => (hφw μ).const_mul (M μ ^ 2)).const_mul 4
  have lim : ∀ {p : ℕ → Coord → F} {q : Coord → F}, MemLp q 2 volume →
      (∀ n, MemLp (p n) 2 volume) → Tendsto (fun n => ∫ z, ‖p n z - q z‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ z, ‖p n z‖ ^ 2) atTop (𝓝 (∫ z, ‖q z‖ ^ 2)) := fun hq hp h => by
    simpa using NahmPole.tendsto_integral_weight_norm_sq (w := fun _ => (1 : ℝ))
      aestronglyMeasurable_const (M := 1) (fun _ => by simp) hq hp h
  have hlim := le_of_tendsto_of_tendsto'
    (tendsto_finsetSum Finset.univ fun μ _ => lim (hw μ) (fun n => hd2 n μ) (hφw μ))
    (((lim hS2 hSn2 hSlim).add (lim hv hφ2 hφv)).const_mul C) fun n => by
      refine (hest (φ n) ((hφ n).of_le (WithTop.coe_le_coe.2 le_top)) (hsub n)).trans_eq ?_
      refine congrArg (fun t => C * (t + _)) (integral_congr_ae (Eventually.of_forall fun z => ?_))
      simp only [hSndef]
      rw [hba (q := fun μ z => fderiv ℝ (φ n) z (Pi.single μ 1)) fun μ x hx => by
        simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hsub n h)]]
  refine hlim.trans_eq ?_
  simp only [hSdef, hba fun μ x hx => hw0 μ x fun h => hx ((hKL.trans interior_subset) h)]

end KapustinWitten

end
