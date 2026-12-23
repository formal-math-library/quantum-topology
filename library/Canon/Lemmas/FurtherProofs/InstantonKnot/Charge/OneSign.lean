/-
Functions with values in the quaternions and with zeros of one sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.QuaternionPower
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.SingleZero

/-!
# Zeros of one sign

A function which is defined outside a ball of the quaternions and has no zeros there extends to the
whole space so that either it has no zeros at all, or its zeros are not degenerate and all have the
same sign.  By Hopf's theorem it extends with at most one zero, a power of a linear coordinate, and
a small constant splits this zero into zeros of one sign, since the powers of quaternions preserve
the orientation.

## Main results

* `FurtherProofs.InstantonKnot.exists_pow_eq_and_det_pos`: small regular values of the powers.
* `FurtherProofs.InstantonKnot.exists_contDiff_sign_det_eq`: the extension.
-/

open scoped Quaternion Topology ContDiff
open Set Filter Metric MeasureTheory
open FurtherProofs.PropertyP (exists_contDiff_eq_pow det_fderiv_pow_nonneg det_fderiv_pow_coe_pos)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The powers of quaternions have small regular values**, which they take near zero. -/
theorem exists_pow_eq_and_det_pos {n : ℕ} (hn : n ≠ 0) {N : Set ℍ[ℝ]} (hN : N ∈ 𝓝 (0 : ℍ[ℝ]))
    {m : ℝ} (hm : 0 < m) : ∃ y ∈ N, ‖y ^ n‖ < m ∧
      ∀ z : ℍ[ℝ], z ^ n = y ^ n → 0 < (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) z).det := by
  borelize ℍ[ℝ]
  let P : ℍ[ℝ] → ℍ[ℝ] := fun y => y ^ n
  have hP : ContDiff ℝ ∞ P := contDiff_id.pow n
  have hN' : N ∩ P ⁻¹' ball 0 m ∈ 𝓝 (0 : ℍ[ℝ]) := inter_mem hN <|
    hP.continuous.continuousAt.preimage_mem_nhds (by
      simpa [P, hn] using ball_mem_nhds (0 : ℍ[ℝ]) hm)
  -- a positive number in the neighbourhood
  obtain ⟨r, hr, hrN⟩ : ∃ r : ℝ, 0 < r ∧ N ∩ P ⁻¹' ball 0 m ∈ 𝓝 (r : ℍ[ℝ]) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℍ[ℝ])) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun r : ℝ => (r : ℍ[ℝ]) := Quaternion.continuous_coe
      exact (h2.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h3, h4⟩ := ((h1.eventually (eventually_mem_nhds_iff.2 hN')).and
      self_mem_nhdsWithin).exists
    exact ⟨r, h4, h3⟩
  have hd := det_fderiv_pow_coe_pos hn hr.ne'
  have h1 : map P (𝓝 (r : ℍ[ℝ])) = 𝓝 (P r) := by
    refine HasStrictFDerivAt.map_nhds_eq_of_equiv
      (f' := (fderiv ℝ P r).toContinuousLinearEquivOfDetNeZero hd.ne') ?_
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hP.contDiffAt.hasStrictFDerivAt (by simp)
  have hnull : Measure.addHaar (P '' {z | (fderiv ℝ P z).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (fun z _ =>
      ((hP.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz
  obtain ⟨_, ⟨y, hy, rfl⟩, hyc⟩ : ∃ c ∈ P '' (N ∩ P ⁻¹' ball 0 m),
      c ∉ P '' {z | (fderiv ℝ P z).det = 0} := by
    by_contra! h
    have h2 : P '' (N ∩ P ⁻¹' ball 0 m) ∈ 𝓝 (P r) := h1 ▸ image_mem_map hrN
    exact (Measure.measure_pos_of_mem_nhds Measure.addHaar h2).ne' (measure_mono_null h hnull)
  exact ⟨y, hy.1, mem_ball_zero_iff.1 hy.2, fun z hz =>
    (det_fderiv_pow_nonneg n z).lt_of_ne fun h => hyc ⟨z, h.symm, hz⟩⟩

/-- **Extension with zeros of one sign.** -/
theorem exists_contDiff_sign_det_eq {f : ℍ[ℝ] → ℍ[ℝ]} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hf : ∀ y, a < ‖y‖ → ContDiffAt ℝ ∞ f y ∧ f y ≠ 0) :
    ∃ g : ℍ[ℝ] → ℍ[ℝ], ContDiff ℝ ∞ g ∧ (∀ y, b ≤ ‖y‖ → g y = f y) ∧ ((∀ y, g y ≠ 0) ∨
      (∃ y, g y = 0) ∧ ∃ s : SignType, s ≠ 0 ∧ ∀ y, g y = 0 → SignType.sign (fderiv ℝ g y).det = s)
        := by
  obtain ⟨n, κ, g, hg, hg0, hgf, hgκ⟩ := exists_contDiff_eq_pow ha hab hf
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨g, hg, hgf, .inl fun y => ?_⟩
    by_cases hy : y = 0
    · rw [hy, hgκ.self_of_nhds, pow_zero]
      exact one_ne_zero
    · exact hg0 y hy
  obtain ⟨ε, hε, hεκ⟩ := Metric.eventually_nhds_iff.1 hgκ
  obtain ⟨r, hr, hrε⟩ := exists_between (lt_min hε (ha.trans_lt hab))
  obtain ⟨hrε, hrb⟩ := lt_min_iff.1 hrε
  let χ : ContDiffBump (0 : ℍ[ℝ]) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  -- the function is not small between the two spheres
  obtain ⟨m, hm, hgm⟩ := ((isCompact_closedBall (0 : ℍ[ℝ]) r).diff
    (isOpen_ball (x := (0 : ℍ[ℝ])) (ε := r / 2))).exists_forall_le' (f := fun y => ‖g y‖)
      hg.continuous.norm.continuousOn (a := 0) fun y hy => norm_pos_iff.2 <| hg0 y fun h => by
        simp [h, hr] at hy
  obtain ⟨y₀, hy₀, hy₀m, hy₀d⟩ := exists_pow_eq_and_det_pos hn (N := κ.symm ⁻¹' ball 0 (r / 2))
    (κ.symm.continuous.continuousAt.preimage_mem_nhds (by
      simpa using ball_mem_nhds (0 : ℍ[ℝ]) (half_pos hr))) hm
  have hin : ∀ y, ‖y‖ < r / 2 → (fun y => g y - χ y • y₀ ^ n) =ᶠ[𝓝 y] fun y => κ y ^ n - y₀ ^ n :=
    fun y hy => by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
      have h1 := mem_ball_zero_iff.1 hz
      rw [hεκ (by rw [dist_zero_right]; linarith), χ.one_of_mem_closedBall
        (mem_closedBall_zero_iff.2 h1.le), one_smul]
  have hout : ∀ y, g y - χ y • y₀ ^ n = 0 → ‖y‖ < r / 2 := fun y hy => by
    by_contra! h
    by_cases h1 : ‖y‖ < r
    · have h2 := hgm y ⟨mem_closedBall_zero_iff.2 h1.le, fun h3 => h.not_gt
        (mem_ball_zero_iff.1 h3)⟩
      rw [sub_eq_zero.1 hy, norm_smul, Real.norm_of_nonneg χ.nonneg] at h2
      exact hy₀m.not_ge (h2.trans (mul_le_of_le_one_left (norm_nonneg _) χ.le_one))
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 h1), zero_smul, sub_zero] at hy
      exact hg0 y (norm_pos_iff.1 (hr.trans_le (not_lt.1 h1))) hy
  refine ⟨fun y => g y - χ y • y₀ ^ n, hg.sub (χ.contDiff.smul contDiff_const), fun y hy => ?_,
    .inr ⟨⟨κ.symm y₀, ?_⟩, SignType.sign (κ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).det, ?_, fun y hy => ?_⟩⟩
  · show g y - χ y • y₀ ^ n = f y
    rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hrb.le.trans hy), zero_smul, sub_zero,
      hgf y hy]
  · refine (hin _ (mem_ball_zero_iff.1 hy₀)).self_of_nhds.trans ?_
    show κ (κ.symm y₀) ^ n - y₀ ^ n = 0
    rw [κ.apply_symm_apply, sub_self]
  · exact sign_ne_zero.2 (κ.toLinearEquiv.isUnit_det' : IsUnit (LinearMap.det _)).ne_zero
  · have h1 := hout y hy
    have h2 : κ y ^ n = y₀ ^ n := by
      have h3 := (hin y h1).self_of_nhds
      rwa [hy, eq_comm, sub_eq_zero] at h3
    have h3 : fderiv ℝ (fun y => κ y ^ n - y₀ ^ n) y =
        (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (κ y)).comp (κ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := by
      rw [fderiv_sub_const]
      exact (((contDiff_id.pow n).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        (κ y)).hasFDerivAt.comp y κ.hasFDerivAt).fderiv
    have h4 : ((fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (κ y)).comp (κ : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).det =
        (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (κ y)).det * (κ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).det :=
      LinearMap.det_comp _ _
    rw [(hin y h1).fderiv_eq, h3, h4, sign_mul, sign_pos (hy₀d _ h2), one_mul]

end FurtherProofs.InstantonKnot
