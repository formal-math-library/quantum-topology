/-
A function with one orbit of zeros, all like a power, joins connections of different charges.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.QuaternionPower
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.SingleOrbit

/-!
# Zeros like a power

The degree of a quaternionic function at a zero where it is a power of a coordinate has the sign of
the coordinate, since the powers of quaternions preserve the orientation.  So connections which such
a function brings together outside a compact set have different charges.

## Main results

* `FurtherProofs.PropertyP.IsFreeChart.det_ne_zero`: the determinant of the coordinates.
* `FurtherProofs.PropertyP.charge_ne_of_eq_pow`: the charges are different.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {v : M → ℍ[ℝ]} {j : OpenPartialHomeomorph M ℍ[ℝ]} {x : M}

/-- Conjugations preserve the orientation. -/
theorem exists_det_conj_eq {p : ℍ[ℝ]} (hp : p ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∀ w : Fin 4 → ℍ[ℝ],
    quaternionBasis.det (fun l => p * w l * p⁻¹) = r * quaternionBasis.det w := by
  let C : ℍ[ℝ] → Module.End ℝ ℍ[ℝ] := fun p => LinearMap.mulLeft ℝ p * LinearMap.mulRight ℝ p⁻¹
  obtain ⟨m, hm, hmp⟩ := exists_sq_eq_neg_one_commute p
  have h1 : 0 ≤ LinearMap.det (C p) := det_nonneg_of_commute (J := LinearMap.mulLeft ℝ m)
    (LinearMap.ext fun y => by
      show m * (m * y) = -y
      rw [← mul_assoc, hm, neg_one_mul]) (LinearMap.ext fun y => by
      show p * (m * y * p⁻¹) = m * (p * (y * p⁻¹))
      rw [← mul_assoc m, hmp.eq]
      simp only [mul_assoc])
  have h2 : C p * C p⁻¹ = 1 := LinearMap.ext fun y => by
    show p * (p⁻¹ * (y * p⁻¹⁻¹) * p⁻¹) = y
    simp [← mul_assoc, hp]
  have h3 : LinearMap.det (C p) * LinearMap.det (C p⁻¹) = 1 := by rw [← map_mul, h2, map_one]
  refine ⟨LinearMap.det (C p), h1.lt_of_ne' (left_ne_zero_of_mul_eq_one h3), fun w => ?_⟩
  rw [← Basis.det_comp]
  congr 1
  exact funext fun l => mul_assoc _ _ _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The determinant of the coordinates of a free chart. -/
theorem IsFreeChart.det_ne_zero (hj : IsFreeChart I G j) (he : IsLocalFrameOn I E ∞ e univ)
    (hx : x ∈ j.source) : quaternionBasis.det (fun l => frameDeriv e l j x) ≠ 0 := by
  have hd : j.MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) := ⟨hj.contMDiffOn.mdifferentiableOn (by simp),
    hj.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  let b : Basis (Fin 4) ℝ ℍ[ℝ] := (he.toBasisAt (mem_univ x)).map (hd.mfderiv hx).toLinearEquiv
  have hb : (fun l => frameDeriv e l j x) = b := funext fun l =>
    (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) j x) (he.toBasisAt_coe (mem_univ x) l)).symm
  rw [hb]
  exact (quaternionBasis.isUnit_det b).ne_zero

/-- The determinant of the coordinates of a free chart is continuous. -/
theorem IsFreeChart.continuousAt_det (hj : IsFreeChart I G j) (he : IsLocalFrameOn I E ∞ e univ)
    (hx : x ∈ j.source) :
    ContinuousAt (fun y => quaternionBasis.det fun l => frameDeriv e l j y) x := by
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (j.open_source.mem_nhds hx)
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => β y • j y := contMDiff_of_tsupport fun y hy =>
    β.contMDiff.contMDiffAt.smul (hj.contMDiffOn.contMDiffAt
      (j.open_source.mem_nhds (hβ (tsupport_smul_subset_left _ _ hy))))
  have h1 : Continuous fun y =>
      quaternionBasis.det fun l => frameDeriv e l (fun y => β y • j y) y :=
    continuous_det_quaternionBasis.comp (continuous_pi fun l =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l)) hf).continuous)
  refine h1.continuousAt.congr ?_
  have h2 : (fun y => β y • j y) =ᶠ[𝓝 x] j := by
    filter_upwards [β.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  filter_upwards [h2.eventuallyEq_nhds] with y hy
  simp only [frameDeriv, hy.mfderiv_eq]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

/-- **A single orbit of zeros changes the charge.** -/
theorem charge_ne_of_eq_pow [Finite G] (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (hj : IsFreeChart I G j) (h0 : 0 ∈ j.target) {n : ℕ} (hn : n ≠ 0)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hvt : IsTwisted q v) (hvj : ∀ x ∈ j.source, v x = j x ^ n)
    (hv0 : ∀ x, v x = 0 → ∃ g : G, g • x = j.symm 0)
    {L : Set M} (hL : IsCompact L) (hvL : ∀ x ∉ L, ‖v x‖ = 1)
    (h2 : ∀ i, MemLp (fun x => gaugeTransform e v A i x - B i x) 2 ((frameVolume e).restrict Lᶜ))
    (h4 : ∀ i, MemLp (fun x => gaugeTransform e v A i x - B i x) 4 ((frameVolume e).restrict Lᶜ)) :
    charge he A ≠ charge he B := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hvd : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) v := hv.mdifferentiable (by simp)
  set p := j.symm 0
  have hp : p ∈ j.source := j.map_target h0
  have hjp : j p = 0 := j.right_inv h0
  let D : M → ℝ := fun x => quaternionBasis.det fun l => frameDeriv e l v x
  let d : M → ℝ := fun x => quaternionBasis.det fun l => frameDeriv e l j x
  have hDd : ∀ x ∈ j.source, D x = (fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (j x)).det * d x := by
    intro x hx
    have h3 : v =ᶠ[𝓝 x] fun y => j y ^ n := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy using hvj y hy
    have h5 : ∀ l, frameDeriv e l v x =
        fderiv ℝ (fun y : ℍ[ℝ] => y ^ n) (j x) (frameDeriv e l j x) := fun l => by
      rw [← frameDeriv_comp_left (e := e) (φ := fun y : ℍ[ℝ] => y ^ n)
        (hasFDerivAt_pow' n).differentiableAt ((hj.contMDiffOn.contMDiffAt
          (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp)), frameDeriv, h3.mfderiv_eq]
      rfl
    simp only [D, d, h5]
    exact Basis.det_comp _ _ _
  -- the sign near the zeros
  obtain ⟨W, hW, hWo, hpW⟩ : ∃ W : Set M, (∀ x ∈ W, x ∈ j.source ∧ 0 < d p * d x) ∧ IsOpen W ∧
      p ∈ W := by
    have h3 : 0 < d p * d p := mul_self_pos.2 (hj.det_ne_zero he hp)
    exact _root_.eventually_nhds_iff.1 ((j.open_source.eventually_mem hp).and
      (((hj.continuousAt_det he hp).const_mul (d p)).eventually (lt_mem_nhds h3)))
  have hD0 : ∀ x, (∃ g : G, g • x ∈ W) → 0 ≤ d p * D x := by
    rintro x ⟨g, hg⟩
    obtain ⟨r, hr, hrw⟩ := exists_det_conj_eq (ht.ne_zero g)
    have h3 : D (g • x) = r * D x := by
      simp only [D, ← hrw]
      exact congrArg quaternionBasis.det (funext fun l => hvt.frameDeriv ht hvd l g x)
    have h5 := mul_nonneg (det_fderiv_pow_nonneg n (j (g • x))) (hW _ hg).2.le
    rw [mul_left_comm, ← hDd _ (hW _ hg).1, h3, mul_left_comm] at h5
    exact nonneg_of_mul_nonneg_right h5 hr
  -- the zeros are the only places where the function is small
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖v x‖ ^ 2 < δ → x ∈ L ∧ ∃ g : G, g • x ∈ W := by
    have hO : IsOpen (⋃ g : G, (fun x => g • x) ⁻¹' W) := isOpen_iUnion fun g =>
      hWo.preimage (ht.contMDiff_smul g).continuous
    obtain ⟨δ, hδ, h3⟩ := (hL.diff hO).exists_forall_le' (f := fun x => ‖v x‖ ^ 2)
      (hv.continuous.norm.pow 2).continuousOn (a := 0) fun x hx => by
        have h3 : v x ≠ 0 := fun h3 => by
          obtain ⟨g, hg⟩ := hv0 x h3
          exact hx.2 (mem_iUnion.2 ⟨g, show g • x ∈ W from hg ▸ hpW⟩)
        have := norm_pos_iff.2 h3
        positivity
    refine ⟨min δ 1, lt_min hδ one_pos, fun x hx => ?_⟩
    have hxL : x ∈ L := by
      by_contra h5
      rw [hvL x h5, one_pow] at hx
      exact hx.not_ge (min_le_right _ _)
    refine ⟨hxL, ?_⟩
    by_contra h5
    exact (h3 x ⟨hxL, fun h6 => h5 (mem_iUnion.1 h6)⟩).not_gt (hx.trans_le (min_le_left _ _))
  obtain ⟨ε, hε, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℍ[ℝ], ‖y‖ < ε → y ∈ j.target ∧ j.symm y ∈ W := by
    have h3 := (j.open_target.eventually_mem h0).and
      ((j.symm.continuousAt h0).eventually (hWo.eventually_mem hpW))
    simpa using Metric.eventually_nhds_iff.1 h3
  -- the step
  obtain ⟨c, hc, hcδ, hcε, hc1⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c < δ ∧ 2 * c < ε ^ (2 * n) ∧ 2 * c ≤ 1 := by
    have h3 : 0 < min (min δ (ε ^ (2 * n))) 1 := lt_min (lt_min hδ (by positivity)) one_pos
    have h5 := min_le_left (min δ (ε ^ (2 * n))) 1
    have h6 := min_le_right (min δ (ε ^ (2 * n))) 1
    have h7 := min_le_left δ (ε ^ (2 * n))
    have h8 := min_le_right δ (ε ^ (2 * n))
    exact ⟨min (min δ (ε ^ (2 * n))) 1 / 3, by positivity, by linarith, by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (t / c - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const c).sub contDiff_const)
  have hψ0 : ∀ t ≤ c, ψ t = 0 := fun t h3 => Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.2 ((div_le_one hc).2 h3))
  have hψ1 : ∀ t, 2 * c ≤ t → ψ t = 1 := fun t h3 => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith)
  have hψm : Monotone ψ := fun s t hst => Real.smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right hst hc.le) 1)
  have hψd : ∀ t, deriv ψ t ≠ 0 → t < δ := fun t h3 => by
    by_contra h5
    refine h3 ?_
    have h6 : ψ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (hcδ.trans_le (not_lt.1 h5))] with s hs using hψ1 s hs.le
    rw [h6.deriv_eq, deriv_const]
  obtain ⟨s, hs, hψs⟩ := exists_deriv_eq_slope ψ (show c < 2 * c by linarith)
    hψ.continuous.continuousOn (hψ.differentiable (by simp)).differentiableOn
  rw [hψ1 _ le_rfl, hψ0 _ le_rfl] at hψs
  have h := charge_sub_charge_eq_integral_det he hτ hA hA0 hB hB0 hEA hEB hv hL hvL h2 h4 hψ hc hψ0
    (hψ1 1 hc1)
  let k : ℝ → ℝ := fun t => deriv ψ t * t⁻¹
  have hk : Continuous k := continuous_iff_continuousAt.2 fun t => by
    by_cases htc : t < c
    · have h3 : ∀ s < c, k s = 0 := fun s hs => by
        have h5 : ψ =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [gt_mem_nhds hs] with r hr using hψ0 r hr.le
        simp only [k]
        rw [h5.deriv_eq, deriv_const, zero_mul]
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds htc] with s hs using (h3 s hs).symm
    · exact (hψ.continuous_deriv (by simp)).continuousAt.mul
        (continuousAt_inv₀ (hc.trans_le (not_lt.1 htc)).ne')
  let F : M → ℝ := fun x => d p * (k (‖v x‖ ^ 2) * D x)
  have hF : Continuous F := continuous_const.mul ((hk.comp (hv.continuous.norm.pow 2)).mul
    (continuous_det_quaternionBasis.comp (continuous_pi fun l =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l)) hv).continuous)))
  have hk0 : ∀ x, ¬‖v x‖ ^ 2 < δ → F x = 0 := fun x hx => by
    simp only [F, k]
    rw [not_not.1 (mt (hψd _) hx), zero_mul, zero_mul, mul_zero]
  have hFc : HasCompactSupport F := HasCompactSupport.intro hL fun x hx =>
    hk0 x fun h3 => hx (hδv x h3).1
  have hF0 : 0 ≤ F := fun x => by
    by_cases hx : ‖v x‖ ^ 2 < δ
    · have h3 := hD0 x (hδv x hx).2
      have h5 : 0 ≤ k (‖v x‖ ^ 2) := mul_nonneg hψm.deriv_nonneg (by positivity)
      exact (mul_nonneg h5 h3).trans_eq (mul_left_comm _ _ _)
    · exact (hk0 x hx).ge
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := by
    obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ^ (2 * n) = s :=
      ⟨s ^ (((2 * n : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (hc.trans hs.1) _,
        Real.rpow_inv_natCast_pow (hc.trans hs.1).le (by omega)⟩
    have h3 : ‖(a : ℍ[ℝ])‖ = a := by rw [Quaternion.norm_coe, Real.norm_of_nonneg ha0.le]
    obtain ⟨h5, h6⟩ := hεW a (by
      rw [h3]
      exact lt_of_pow_lt_pow_left₀ (2 * n) hε.le (ha ▸ hs.2.trans hcε))
    have h7 : j (j.symm a) = a := j.right_inv h5
    refine ⟨j.symm a, mul_ne_zero (hj.det_ne_zero he hp) (mul_ne_zero ?_ ?_)⟩
    · rw [hvj _ (hW _ h6).1, h7, norm_pow, h3, ← pow_mul, mul_comm n, ha]
      refine mul_ne_zero ?_ (inv_ne_zero (hc.trans hs.1).ne')
      rw [hψs]
      have : 2 * c - c ≠ 0 := by linarith
      positivity
    · rw [hDd _ (hW _ h6).1, h7]
      exact mul_ne_zero (det_fderiv_pow_coe_pos hn ha0.ne').ne' (hj.det_ne_zero he (hW _ h6).1)
  have h3 := hF.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := frameVolume e) hFc hF0 hx
  intro h5
  rw [h5, sub_self, eq_comm, mul_eq_zero, or_iff_right (by positivity)] at h
  rw [integral_const_mul] at h3
  exact h3.ne' (mul_eq_zero_of_right _ h)

end FurtherProofs.PropertyP
