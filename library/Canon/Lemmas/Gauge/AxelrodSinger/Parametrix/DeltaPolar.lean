/-
The delta identity for a parametrix given in polar coordinates.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Delta

/-!
# The delta identity in polar coordinates

A parametrix `K y z` with `t ^ 2 K y (t u) = P (y, t, u)` for a `P` continuous at depth zero,
equal there to the leading term, satisfies the hypothesis of the delta identity at every centre
`y`.

## Main results

* `Gauge.AxelrodSinger.Parametrix.tendsto_norm_sq_smul_sub_of_polar`: the leading order.
-/

open Set Filter MeasureTheory Metric Gauge.Symbol
open scoped ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {U : Set (EuclideanSpace ℝ (Fin 3))}
  {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {b : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
  {P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}

/-- A kernel with a continuous polar reading has the leading order read at depth zero. -/
theorem tendsto_norm_sq_smul_sub_of_polar {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U)
    {E : EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F}
    (hP : ContinuousOn P {q | q.1 ∈ U ∧ q.2.2 ≠ 0})
    (hhom : ∀ t : ℝ, 0 < t → ∀ u, u ≠ 0 → E (t • u) = t ^ (-2 : ℤ) • E u)
    (hPK : ∀ t : ℝ, 0 < t → ∀ u, u ≠ 0 → t ^ 2 • K y (t • u) = P (y, t, u))
    (hP0 : ∀ u, u ≠ 0 → P (y, 0, u) = E u) :
    Tendsto (fun z => ‖z‖ ^ 2 • (K y z - E z)) (𝓝[≠] 0) (𝓝 0) := by
  set S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hS0 : ∀ u ∈ S, u ≠ 0 := fun u hu => by
    rintro rfl
    simp [S] at hu
  have hf : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => P (y, p.1, p.2))
      (Icc (-1) 1 ×ˢ S) :=
    hP.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
      fun p hp => ⟨hy, hS0 p.2 hp.2⟩
  have hu := (isCompact_Icc.prod hS).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hu
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := hu ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun {z} hz hzd => ?_⟩
  have hz0 : z ≠ 0 := hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [dist_zero_right] at hzd
  set u := ‖z‖⁻¹ • z with hu'
  have hu1 : u ∈ S := by simp [S, u, norm_smul, hn.ne']
  have hzu : ‖z‖ • u = z := by rw [hu', smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have h := hδ' (‖z‖, u) ⟨⟨by linarith, (hzd.trans_le (min_le_right _ _)).le⟩, hu1⟩ (0, u)
    ⟨⟨by norm_num, by norm_num⟩, hu1⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right,
        Real.norm_of_nonneg hn.le]
      exact hzd.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at h
  have hE : ‖z‖ ^ 2 • E z = P (y, 0, u) := by
    rw [hP0 u (hS0 u hu1)]
    conv_lhs => rw [← hzu, hhom ‖z‖ hn u (hS0 u hu1)]
    rw [smul_smul, norm_smul, Real.norm_of_nonneg hn.le, mem_sphere_zero_iff_norm.1 hu1, mul_one,
      zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      mul_inv_cancel₀ (pow_pos hn 2).ne', one_smul]
  have hKz : ‖z‖ ^ 2 • K y z = P (y, ‖z‖, u) := by
    rw [← hPK ‖z‖ hn u (hS0 u hu1), hzu]
  rw [dist_zero_right, smul_sub, hKz, hE]
  exact h

end Gauge.AxelrodSinger.Parametrix
