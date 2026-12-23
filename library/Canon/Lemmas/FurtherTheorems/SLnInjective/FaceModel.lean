/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceChartDefs
import Canon.Lemmas.FurtherTheorems.SLnInjective.HalfPlaneTriangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.PortGerms

/-!
# A half-plane chart of the triangle, affine near the middles of the sides

The half-plane chart `FurtherTheorems.SLnInjective.ofHalf` of the triangle, composed with a
diffeomorphism of the half-plane, becomes affine on the windows around the ports: there it is
the point of the triangle with adapted coordinates `ε z` off the middle of the side.

## Main statement

* `FurtherTheorems.SLnInjective.exists_faceModel`
-/

open scoped Manifold ContDiff Topology
open Set Filter Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The sides of the triangle go to the boundary line. -/
theorem toHalf_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain 0) {i : Fin 3}
    (h : sidePoint 0 v i = 0) : toHalf v 0 = 0 := by
  have ha : 0 < v 0 - v 1 := (mem_sideDomain_zero_iff.1 hv).2.1
  have hb : invSq v * (v 0 - v 1) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have e0 : sidePoint 0 v 0 = 1 - v 0 + v 1 := sidePoint_self 0 v
  have e1 : sidePoint 0 v 1 = -v 1 := sidePoint_add_one 0 v
  have e2 : sidePoint 0 v 2 = v 0 := sidePoint_add_two 0 v
  have hy : toLine v ^ 2 = (v 0 + v 1) ^ 2 * invSq v * invSq v := by
    rw [toLine]
    ring
  rw [toHalf_zero]
  fin_cases i
  · have h' : v 0 - v 1 = 1 := by
      have : 1 - v 0 + v 1 = 0 := e0 ▸ h
      linarith
    rw [h', one_pow, mul_one] at hb
    rw [hb, sub_self, zero_mul]
  · have h' : v 1 = 0 := neg_eq_zero.1 (e1 ▸ h)
    have : invSq v - toLine v ^ 2 = 0 := by
      rw [hy]
      rw [h', sub_zero] at hb
      rw [h', add_zero]
      linear_combination (-invSq v) * hb
    rw [this, mul_zero]
  · have h' : v 0 = 0 := e2 ▸ h
    have : invSq v - toLine v ^ 2 = 0 := by
      rw [hy]
      rw [h', zero_sub, neg_sq] at hb
      rw [h', zero_add]
      linear_combination (-invSq v) * hb
    rw [this, mul_zero]

/-- The coordinates adapted to the side `0` of the point at the place `z` off the middle of the
side `k`. -/
def offMiddle (k : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  sideCoord 0 (sidePoint k (!₂[0, -(1 / 2)] + z))

/-- The points near the middle of a side, read in the coordinates adapted to that side. -/
theorem middle_add_mem {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i, |z i| ≤ 1 / 8) :
    !₂[0, -(1 / 2)] + z ∈ edgeRegion := by
  obtain ⟨a, b⟩ := abs_le.1 (hz 0)
  obtain ⟨c, d⟩ := abs_le.1 (hz 1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- The points near the middle of a side, on the side of the triangle. -/
theorem offMiddle_mem (k : Fin 3) {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i, |z i| ≤ 1 / 8)
    (h0 : 0 ≤ z 0) : sidePoint 0 (offMiddle k z) = sidePoint k (!₂[0, -(1 / 2)] + z) ∧
      offMiddle k z ∈ sideDomain 0 := by
  have h := (sidePoint_mem_idealTriangle (middle_add_mem hz) (by simpa using h0) k).1
  have e : sidePoint 0 (offMiddle k z) = sidePoint k (!₂[0, -(1 / 2)] + z) :=
    sidePoint_sideCoord 0 (idealTriangle_sum h 0)
  exact ⟨e, by rw [sideDomain, mem_preimage, e]; exact h⟩

/-- The middle of the side `k` goes to its port. -/
theorem toHalf_offMiddle_zero (k : Fin 3) : toHalf (offMiddle k 0) = !₂[0, portPlace k] := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 2), ∀ a b : ℝ, invSq v = a → toLine v = b →
      (a - 1) * (a - b ^ 2) = 0 → toHalf v = !₂[0, b] := fun v a b ha hb hab => by
    ext i
    fin_cases i
    · show toHalf v 0 = 0
      rw [toHalf_zero, ha, hb, hab]
    · exact hb
  have hm : ∀ k, offMiddle k 0 = sideCoord 0 (sidePoint k !₂[0, -(1 / 2)]) := fun k => by
    rw [offMiddle, add_zero]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · have h0 : offMiddle 0 0 0 = 0 := by
      rw [hm, sideCoord_zero]
      exact sidePoint_add_two 0 _
    have h1 : offMiddle 0 0 1 = -(1 / 2) := by
      rw [hm, sideCoord_one]
      exact congrArg Neg.neg ((sidePoint_add_one 0 _).trans (by simp))
    have hi : invSq (offMiddle 0 0) = 4 := by rw [invSq, h0, h1]; norm_num
    exact key _ 4 _ hi (by rw [toLine, hi, h0, h1]; norm_num [portPlace]) (by norm_num [portPlace])
  · have h0 : offMiddle 1 0 0 = 1 / 2 := by
      rw [hm, sideCoord_zero]
      exact (sidePoint_add_one 1 _).trans (by simp)
    have h1 : offMiddle 1 0 1 = -(1 / 2) := by
      rw [hm, sideCoord_one]
      exact congrArg Neg.neg ((sidePoint_self 1 _).trans (by norm_num))
    have hi : invSq (offMiddle 1 0) = 1 := by rw [invSq, h0, h1]; norm_num
    exact key _ 1 _ hi (by rw [toLine, hi, h0, h1]; norm_num [portPlace]) (by norm_num [portPlace])
  · have h0 : offMiddle 2 0 0 = 1 / 2 := by
      rw [hm, sideCoord_zero]
      exact (sidePoint_self 2 _).trans (by norm_num)
    have h1 : offMiddle 2 0 1 = 0 := by
      rw [hm, sideCoord_one]
      exact neg_eq_zero.2 (sidePoint_add_two 2 _)
    have hi : invSq (offMiddle 2 0) = 4 := by rw [invSq, h0, h1]; norm_num
    exact key _ 4 _ hi (by rw [toLine, hi, h0, h1]; norm_num [portPlace]) (by norm_num [portPlace])

/-- The half-plane chart near the middle of a side is a germ to which
`FurtherTheorems.SLnInjective.exists_diffeomorph_port` applies. -/
theorem exists_diffeomorph_side (k : Fin 3) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2),
        (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) D ∧
        (∀ p, SignType.sign (D p 0) = SignType.sign (p 0)) ∧
        (∀ p, 1 ≤ |p 1 - portPlace k| → D p = p) ∧
        ∀ z : EuclideanSpace ℝ (Fin 2), (∀ i, |z i| ≤ 1 / 2) →
          D (!₂[0, portPlace k] + z) = toHalf (offMiddle k (ε • z)) := by
  set Θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    toHalf (offMiddle k z) - !₂[0, portPlace k] with hΘ
  have hΘ0 : Θ 0 = 0 := by rw [hΘ]; exact sub_eq_zero.2 (toHalf_offMiddle_zero k)
  have hoff : IsPosAffine fun z => offMiddle k z := by
    have h := (isPosAffine_sideCoord_sidePoint 0 k).comp (IsPosAffine.id.add_const !₂[0, -(1 / 2)])
    simpa only [offMiddle, add_comm] using h
  have hoffs : ContDiff ℝ ∞ fun z => offMiddle k z := hoff.contDiff ∞
  have hbox : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| ≤ 1 / 8} ∈ 𝓝 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (show (0 : ℝ) < 1 / 8 by norm_num)] with z hz i
    exact (PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.1 hz)
  have hmem0 := (offMiddle_mem k (z := 0) (by simp) le_rfl).2
  have hd : HasFDerivAt Θ _ 0 := ((contDiffAt_toHalf
    (mem_sideDomain_zero_iff.1 hmem0).2.1.ne').differentiableAt (by simp)).hasFDerivAt.comp 0
    (hoffs.differentiable (by simp) 0).hasFDerivAt |>.sub_const _
  have hsmooth : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ Θ z := by
    have hne : {z : EuclideanSpace ℝ (Fin 2) | offMiddle k z 0 - offMiddle k z 1 ≠ 0} ∈ 𝓝 0 :=
      (isOpen_ne_fun (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        hoffs.continuous).sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        hoffs.continuous)) continuous_const).mem_nhds (mem_sideDomain_zero_iff.1 hmem0).2.1.ne'
    filter_upwards [hne] with z hz
    exact ((contDiffAt_toHalf hz).comp z hoffs.contDiffAt).sub contDiffAt_const
  have hline : ∀ᶠ z in 𝓝 0, z 0 = 0 → Θ z 0 = 0 := by
    filter_upwards [hbox] with z hz hz0
    obtain ⟨e, hmem⟩ := offMiddle_mem k hz hz0.ge
    have h0 : sidePoint 0 (offMiddle k z) (k + 2) = 0 := by
      rw [e, sidePoint_add_two]
      simpa using hz0
    show toHalf (offMiddle k z) 0 - (!₂[0, portPlace k] : EuclideanSpace ℝ (Fin 2)) 0 = 0
    rw [toHalf_eq_zero hmem h0]
    simp
  have hdet : 0 < (fderiv ℝ Θ 0).det := by
    obtain ⟨A, hA, hAdet⟩ := exists_hasFDerivAt_toHalf hmem0
    obtain ⟨L, hL, hLd⟩ := hoff.hasFDerivAt
    have h1 : HasFDerivAt Θ (A ∘L L) 0 := (hA.comp 0 (hLd 0)).sub_const _
    rw [h1.fderiv, ContinuousLinearMap.det]
    exact (mul_pos hAdet hL).trans_eq (LinearMap.det_comp
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) _).symm
  have hnn : 0 ≤ fderiv ℝ Θ 0 (EuclideanSpace.single 0 1) 0 := by
    have hmin : IsLocalMinOn (fun z => Θ z 0) {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hbox, self_mem_nhdsWithin] with z hz hz0
      have h1 := toHalf_nonneg (offMiddle_mem k hz hz0).2
      rw [hΘ0]
      show (0 : ℝ) ≤ toHalf (offMiddle k z) 0 - (!₂[0, portPlace k] : EuclideanSpace ℝ (Fin 2)) 0
      simpa using h1
    have h2 : HasFDerivWithinAt (fun z => Θ z 0)
        ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘L fderiv ℝ Θ 0)
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0} 0 :=
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp 0
        hd.differentiableAt.hasFDerivAt).hasFDerivWithinAt
    refine hmin.hasFDerivWithinAt_nonneg h2 (mem_posTangentConeAt_of_frequently_mem ?_)
    refine Eventually.frequently (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (mem_Ioi.1 ht).le
  obtain ⟨ε₀, hε₀, h⟩ := exists_diffeomorph_port hsmooth hΘ0 hline hdet hnn (portPlace k)
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := h ε hε hε'
  exact ⟨D, h1, h2, h3, fun z hz => by rw [h4 z hz, hΘ]; exact add_sub_cancel _ _⟩

/-- **A half-plane chart of the triangle, affine near the ports.**  There are a scale `ε` and a
diffeomorphism `D` of the half-plane such that `ofHalf ∘ D` is on the half-disc around the port
of the side `k` the point at the place `ε z` off the middle of the side. -/
theorem exists_faceModel :
    ∃ (ε : ℝ) (D : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ ε ≤ 1 / 4 ∧
      (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) D ∧
      (∀ p, SignType.sign (D p 0) = SignType.sign (p 0)) ∧
      ∀ k (z : EuclideanSpace ℝ (Fin 2)), (∀ i, |z i| ≤ 1 / 2) →
        D (!₂[0, portPlace k] + z) = toHalf (offMiddle k (ε • z)) := by
  choose ε₀ hε₀ h using exists_diffeomorph_side
  set ε := min (min (ε₀ 0) (min (ε₀ 1) (ε₀ 2))) (1 / 4) with hεdef
  have hε : 0 < ε := lt_min (lt_min (hε₀ 0) (lt_min (hε₀ 1) (hε₀ 2))) (by norm_num)
  have hle : ∀ k, ε ≤ ε₀ k := fun k => by
    refine (min_le_left _ _).trans ?_
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  choose D hDo hDs hDid hD using fun k => h k ε hε (hle k)
  have hfar : ∀ {j k : Fin 3}, j ≠ k → ∀ t : ℝ, |t - portPlace k| < 1 → 1 ≤ |t - portPlace j| := by
    intro j k hjk t ht
    have h2 : 2 ≤ |portPlace j - portPlace k| := by
      fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | norm_num [portPlace]
    have h3 := abs_sub_abs_le_abs_sub (portPlace j - portPlace k) (t - portPlace k)
    rw [sub_sub_sub_cancel_right, abs_sub_comm (portPlace j) t] at h3
    linarith
  have hin : ∀ k p, |p 1 - portPlace k| < 1 → |D k p 1 - portPlace k| < 1 := fun k p hp => by
    by_contra hcon
    have h1 := hDid k _ (not_lt.1 hcon)
    rw [(D k).injective h1] at hcon
    exact hcon hp
  refine ⟨ε, (D 0).trans ((D 1).trans (D 2)), hε, min_le_right _ _, fun p => ?_, fun p => ?_,
    fun k z hz => ?_⟩
  · exact ((hDo 2 _).comp ((hDo 1 _).comp (hDo 0 p) ((D 1).mdifferentiable (by simp) _)
      ((D 0).mdifferentiable (by simp) _)) ((D 2).mdifferentiable (by simp) _)
      (((D 1).mdifferentiable (by simp) _).comp p ((D 0).mdifferentiable (by simp) _)))
  · exact (hDs 2 _).trans ((hDs 1 _).trans (hDs 0 p))
  · have hp : |(!₂[0, portPlace k] + z : EuclideanSpace ℝ (Fin 2)) 1 - portPlace k| < 1 := by
      simpa using lt_of_le_of_lt (hz 1) (by norm_num)
    have hp' := hin k _ hp
    rw [← hD k z hz]
    show D 2 (D 1 (D 0 (!₂[0, portPlace k] + z))) = _
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rw [hDid 1 _ (hfar (by decide) _ hp'), hDid 2 _ (hfar (by decide) _ hp')]
    · rw [hDid 0 _ (hfar (by decide) _ hp), hDid 2 _ (hfar (by decide) _ hp')]
    · rw [hDid 0 _ (hfar (by decide) _ hp), hDid 1 _ (hfar (by decide) _ hp)]

end FurtherTheorems.SLnInjective
