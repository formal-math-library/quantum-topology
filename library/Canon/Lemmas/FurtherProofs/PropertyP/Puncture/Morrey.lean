/-
Morrey's lemma in dimension four: growth of the integrals of the differential over small balls
gives Hölder continuity.
-/
import Canon.Lemmas.FloerAnalysis.LP.Morrey
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Morrey's lemma

If the square of the differential of a map on an open set of Euclidean four-space has integral at
most `K ^ 2 s ^ 3` over balls of radius `s` about two points, the values at the two points differ
by at most a multiple of `K` times the root of their distance.

## Main results

* `FurtherProofs.PropertyP.setLIntegral_enorm_sub_le_of_growth`: the mean distance to the value
  at a point of a convex set.
* `FurtherProofs.PropertyP.exists_norm_sub_le_of_growth`: Morrey's lemma.
-/

open MeasureTheory Module Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {u : EuclideanSpace ℝ (Fin 4) → V}
  {u' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] V}
  {D : Set (EuclideanSpace ℝ (Fin 4))} {x y : EuclideanSpace ℝ (Fin 4)} {K R : ℝ}

omit [CompleteSpace V] in
/-- The integral of the differential over a small ball. -/
private theorem setLIntegral_le_of_growth (hDm : MeasurableSet D) (hu' : ContinuousOn u' D)
    (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s)
    (hg : ∫⁻ z in D ∩ closedBall x s, ‖u' z‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * s ^ 3)) :
    ∫⁻ z in D ∩ closedBall x s, ‖u' z‖ₑ ≤
      ENNReal.ofReal (K * s ^ (7 / 2 : ℝ)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ) := by
  have hm : AEMeasurable (fun z => ‖u' z‖ₑ) (volume.restrict (D ∩ closedBall x s)) :=
    (hu'.mono inter_subset_left).enorm.aemeasurable (hDm.inter measurableSet_closedBall)
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (D ∩ closedBall x s))
    (Real.HolderConjugate.two_two) (g := fun _ => 1) hm aemeasurable_const
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.rpow_two, one_pow, one_mul] at key
  refine key.trans ?_
  have h1 : volume (D ∩ closedBall x s) ≤ ENNReal.ofReal (s ^ 4) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine (measure_mono inter_subset_right).trans_eq ?_
    rw [Measure.addHaar_closedBall _ _ hs.le, finrank_euclideanSpace_fin]
  calc _ ≤ ENNReal.ofReal (K ^ 2 * s ^ 3) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (s ^ 4) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hK, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), mul_assoc,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_natCast,
        ← Real.rpow_add hs]
      norm_num

/-- **The mean distance to the value at a point** of a bounded convex set, from the growth of the
integrals of the differential over small balls about the point. -/
theorem setLIntegral_enorm_sub_le_of_growth (hD : Convex ℝ D) (hDm : MeasurableSet D)
    (hR : ∀ y ∈ D, ‖y - x‖ ≤ R) (hu : ∀ z ∈ D, HasFDerivWithinAt u (u' z) D z)
    (hu' : ContinuousOn u' D) (hx : x ∈ D) (hK : 0 ≤ K) (hR0 : 0 < R)
    (hg : ∀ s ∈ Ioo 0 R, ∫⁻ z in D ∩ closedBall x s, ‖u' z‖ₑ ^ 2 ≤
      ENNReal.ofReal (K ^ 2 * s ^ 3)) :
    ∫⁻ y in D, ‖u y - u x‖ₑ ≤ ENNReal.ofReal (2 * K * R ^ (9 / 2 : ℝ)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ) := by
  set m₀ := volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ)
  have hm (S : Set (EuclideanSpace ℝ (Fin 4))) (hS : MeasurableSet S) (hSD : S ⊆ D) :
      Measurable (S.indicator fun z => ‖u' z‖ₑ) := by
    classical
    rw [show (S.indicator fun z => ‖u' z‖ₑ) = S.piecewise (fun z => ‖u' z‖ₑ) 0 from
      piecewise_eq_indicator.symm]
    exact (hu'.mono hSD).enorm.measurable_piecewise continuousOn_const hS
  have ht (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ y in D, D.indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x)) ≤
        ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (K * R ^ (7 / 2 : ℝ)) * m₀) := by
    have hs : 0 < t * R := mul_pos ht.1 hR0
    calc ∫⁻ y in D, D.indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x))
        ≤ ∫⁻ y in D, (D ∩ closedBall x (t * R)).indicator (fun z => ‖u' z‖ₑ)
            (x + t • (y - x)) := by
          refine setLIntegral_mono' hDm fun y hy => le_of_eq ?_
          have h1 : x + t • (y - x) ∈ D := hD.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
          have h2 : x + t • (y - x) ∈ closedBall x (t * R) := by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht.1.le]
            exact mul_le_mul_of_nonneg_left (hR y hy) ht.1.le
          rw [indicator_of_mem h1, indicator_of_mem (mem_inter h1 h2)]
      _ ≤ ∫⁻ y, (D ∩ closedBall x (t * R)).indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (t ^ (-4 : ℝ)) * ∫⁻ z in D ∩ closedBall x (t * R), ‖u' z‖ₑ := by
          rw [FloerAnalysis.lintegral_comp_dilation (hm _ (hDm.inter measurableSet_closedBall)
            inter_subset_left) x ht.1, finrank_euclideanSpace_fin,
            lintegral_indicator (hDm.inter measurableSet_closedBall)]
          norm_num
      _ ≤ ENNReal.ofReal (t ^ (-4 : ℝ)) * (ENNReal.ofReal (K * (t * R) ^ (7 / 2 : ℝ)) * m₀) := by
          gcongr
          exact setLIntegral_le_of_growth hDm hu' hK hs
            (hg _ ⟨hs, mul_lt_of_lt_one_left hR0 ht.2⟩)
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.mul_rpow ht.1.le hR0.le]
          congr 2
          rw [show (-(1 / 2) : ℝ) = -4 + 7 / 2 by norm_num, Real.rpow_add ht.1]
          ring
  have h2 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) = ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
    · norm_num
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
  calc ∫⁻ y in D, ‖u y - u x‖ₑ
      ≤ ∫⁻ y in D, (ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1,
          D.indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x))) := by
        refine setLIntegral_mono' hDm fun y hy =>
          (FloerAnalysis.enorm_sub_le_lintegral_segment hD hu hu' hx hy).trans ?_
        rw [← ofReal_norm]
        gcongr
        exact hR y hy
    _ = ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in D,
          D.indicator (fun z => ‖u' z‖ₑ) (x + t • (y - x)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        exact ((hm D hDm subset_rfl).comp (f := fun q : EuclideanSpace ℝ (Fin 4) × ℝ =>
          x + q.2 • (q.1 - x)) (by fun_prop)).aemeasurable
    _ ≤ ENNReal.ofReal R * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) *
          (ENNReal.ofReal (K * R ^ (7 / 2 : ℝ)) * m₀) := by
        gcongr ENNReal.ofReal R * ?_
        exact setLIntegral_mono' measurableSet_Ioo ht
    _ = _ := by
        rw [lintegral_mul_const _ (by fun_prop), h2, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hR0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show (9 / 2 : ℝ) = 1 + 7 / 2 by norm_num, Real.rpow_add hR0, Real.rpow_one]
        ring

/-- **Morrey's lemma** in dimension four: if the square of the differential has integral at most
`K ^ 2 s ^ 3` over balls of radius `s` about `x` and about `y`, the values at the two points differ
by at most a multiple of `K` times the root of the distance. -/
theorem exists_norm_sub_le_of_growth (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] : ∃ C : ℝ, 0 < C ∧ ∀ {U : Set (EuclideanSpace ℝ (Fin 4))}
      {u : EuclideanSpace ℝ (Fin 4) → V} {x y : EuclideanSpace ℝ (Fin 4)} {K : ℝ}, IsOpen U →
      ContDiffOn ℝ 1 u U → closedBall (midpoint ℝ x y) (dist x y / 2) ⊆ U → 0 ≤ K →
      (∀ z, z = x ∨ z = y → ∀ s ∈ Ioo 0 (dist x y),
        ∫⁻ ξ in U ∩ closedBall z s, ‖fderiv ℝ u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * s ^ 3)) →
      ‖u x - u y‖ ≤ C * K * √(dist x y) := by
  have hm1 : volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 :=
    (measure_ball_pos _ _ one_pos).ne'
  have hm2 : volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨64 * (volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (-(1 / 2) : ℝ)).toReal,
    mul_pos (by norm_num) (ENNReal.toReal_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm1) hm2).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hm1 hm2)), ?_⟩
  intro U u x y K hU hu hD hK hg
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < dist x y := dist_pos.2 hxy
  set D := closedBall (midpoint ℝ x y) (dist x y / 2)
  have hx : x ∈ D := by
    rw [mem_closedBall, dist_left_midpoint]
    simp [div_eq_inv_mul]
  have hy : y ∈ D := by
    rw [mem_closedBall, dist_right_midpoint]
    simp [div_eq_inv_mul]
  have hz (z) (hz : z = x ∨ z = y) (hzD : z ∈ D) : ∫⁻ ξ in D, ‖u ξ - u z‖ₑ ≤
      ENNReal.ofReal (2 * K * dist x y ^ (9 / 2 : ℝ)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ) := by
    refine setLIntegral_enorm_sub_le_of_growth (convex_closedBall _ _) measurableSet_closedBall
      (fun ξ hξ => ?_) (fun ξ hξ => ((hu.contDiffAt (hU.mem_nhds (hD hξ))).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hD) hzD hK hr fun s hs =>
        (lintegral_mono_set (inter_subset_inter_left _ hD)).trans (hg z hz s hs)
    have := dist_triangle_right ξ z (midpoint ℝ x y)
    rw [dist_eq_norm] at this
    linarith [mem_closedBall.1 hξ, mem_closedBall.1 hzD]
  have hvol : volume D = ENNReal.ofReal ((dist x y / 2) ^ 4) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  have hDu : ContinuousOn u D := hu.continuousOn.mono hD
  have key : ‖u x - u y‖ₑ * volume D ≤ ENNReal.ofReal (4 * K * dist x y ^ (9 / 2 : ℝ)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (1 / 2 : ℝ) :=
    calc ‖u x - u y‖ₑ * volume D = ∫⁻ _ in D, ‖u x - u y‖ₑ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in D, ‖u z - u x‖ₑ + ‖u z - u y‖ₑ := by
          gcongr with z
          rw [← enorm_neg (u z - u x), neg_sub]
          exact (by rw [sub_add_sub_cancel] : u x - u y = (u x - u z) + (u z - u y)) ▸
            enorm_add_le _ _
      _ = (∫⁻ z in D, ‖u z - u x‖ₑ) + ∫⁻ z in D, ‖u z - u y‖ₑ :=
          lintegral_add_left' ((hDu.sub continuousOn_const).enorm.aemeasurable
            measurableSet_closedBall) _
      _ ≤ _ := (add_le_add (hz x (Or.inl rfl) hx) (hz y (Or.inr rfl) hy)).trans_eq (by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf)
  have h4 : (0 : ℝ) < (dist x y / 2) ^ 4 := by positivity
  rw [hvol] at key
  have key2 : ‖u x - u y‖ₑ ≤ ENNReal.ofReal (64 * K * √(dist x y)) *
      volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (-(1 / 2) : ℝ) := by
    have h5 := ENNReal.ofReal_pos.2 h4
    rw [← ENNReal.mul_le_mul_iff_left (mul_ne_zero h5.ne' hm1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm2)]
    refine key.trans_eq ?_
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    · rw [Real.sqrt_eq_rpow, show (9 / 2 : ℝ) = 4 + 1 / 2 by norm_num, Real.rpow_add hr]
      norm_cast
      ring
    · rw [← ENNReal.rpow_one (volume _), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ hm1 hm2]
      norm_num
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hm1 hm2)) key2
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h6
  exact h6.trans_eq (by ring)

end FurtherProofs.PropertyP
