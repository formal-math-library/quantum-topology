/-
The charge as a sum over zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.RegularPreimages
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The charge as a sum over zeros

The charges of two connections differ by the number of the zeros, counted with signs, of a function
which brings the connections together outside a compact set.

* `FurtherProofs.PropertyP.exists_integral_det_eq_finsum`: an integral counts the zeros.
* `FurtherProofs.PropertyP.charge_sub_charge_eq_finsum`: the difference of the charges.
-/

open scoped ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module Metric

namespace FurtherProofs.PropertyP

/-- **The mass of the form in a shell**: the integral of the derivative of a step, as a function of
the square of the norm, over the square of the norm. -/
theorem integral_deriv_step_norm_sq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0) {c : ℝ}
    (hψ1 : ∀ t, c ≤ t → ψ t = 1) :
    ∫ w : EuclideanSpace ℝ (Fin 4), deriv ψ (‖w‖ ^ 2) * (‖w‖ ^ 2)⁻¹ = Real.pi ^ 2 := by
  have hd : ∀ r, HasDerivAt (fun r => ψ (r ^ 2)) (deriv ψ (r ^ 2) * (2 * r)) r := fun r => by
    have h1 := (hψ.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
    simpa [Function.comp_def] using h1
  have hd0 : ∀ t, c < t → deriv ψ t = 0 := fun t ht => by
    rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
    filter_upwards [lt_mem_nhds ht] with z hz using hψ1 z hz.le
  have h0 : ∀ r, |c| + 1 < r → ψ (r ^ 2) = 1 := fun r hr => hψ1 _ (by
    nlinarith [abs_nonneg c, le_abs_self c])
  have hint : Integrable fun r => deriv ψ (r ^ 2) * (2 * r) := by
    refine Continuous.integrable_of_hasCompactSupport (((hψ.continuous_deriv (by simp)).comp
      (continuous_pow 2)).mul (continuous_const.mul continuous_id)) (HasCompactSupport.intro
        (isCompact_closedBall 0 (|c| + 1)) fun r hr => ?_)
    rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hr
    rw [hd0 _ (by rw [← sq_abs]; nlinarith [abs_nonneg c, le_abs_self c]), zero_mul]
  have h1 : ∫ r in Ioi (0 : ℝ), deriv ψ (r ^ 2) * (2 * r) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
      (fun r _ => hd r) hint.integrableOn (tendsto_const_nhds.congr' (EventuallyEq.symm
        ((eventually_gt_atTop (|c| + 1)).mono fun r hr => h0 r hr)))]
    simp [hψ0]
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (ball 0 1) = Real.pi ^ 2 / 2 := by
    have h3 : √Real.pi ^ 4 = Real.pi ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have h4 : Real.Gamma (4 / 2 + 1) = 2 := by
      rw [show (4 / 2 + 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, Nat.cast_ofNat, h3, h4]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  rw [integral_fun_norm_addHaar volume fun r => deriv ψ (r ^ 2) * (r ^ 2)⁻¹, h2,
    finrank_euclideanSpace_fin]
  have h3 : ∫ r in Ioi (0 : ℝ), r ^ (4 - 1) • (deriv ψ (r ^ 2) * (r ^ 2)⁻¹) = 1 / 2 := by
    rw [← h1, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : r ≠ 0 := (show 0 < r from hr).ne'
    simp only [smul_eq_mul]
    field_simp
  rw [h3]
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {v : M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The Jacobian of a function at a non-degenerate zero. -/
theorem IsRegularAt.det_ne_zero (he : IsLocalFrameOn I E ∞ e univ) {x : M} (h : IsRegularAt I v x)
    (hx : v x = 0) : quaternionBasis.det (fun l => frameDeriv e l v x) ≠ 0 := by
  let D : E →L[ℝ] ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x
  let b : Basis (Fin 4) ℝ E := he.toBasisAt (mem_univ x)
  have h1 : LinearIndependent ℝ fun l => D (b l) :=
    b.linearIndependent.map' D.toLinearMap (LinearMap.ker_eq_bot.2 (h hx))
  let c := basisOfLinearIndependentOfCardEqFinrank h1 (by simp [Quaternion.finrank_eq_four])
  have hc : (fun l => frameDeriv e l v x) = c := funext fun l => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact (congrArg D (he.toBasisAt_coe (mem_univ x) l)).symm
  rw [hc]
  exact (quaternionBasis.isUnit_det c).ne_zero

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

include he in
/-- The integral of the form in a shell counts the zeros. -/
theorem exists_integral_det_eq_finsum (hE : finrank ℝ E = 4)
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) {L : Set M} (hL : IsCompact L) (hvL : ∀ x ∉ L, ‖v x‖ = 1)
    (hr : ∀ x, IsRegularAt I v x) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∃ c > 0, ∀ t ≤ c, ψ t = 0) ∧ ψ 1 = 1 ∧
      ∫ x, deriv ψ (‖v x‖ ^ 2) * (‖v x‖ ^ 2)⁻¹ * quaternionBasis.det (fun l => frameDeriv e l v x)
        ∂frameVolume e = Real.pi ^ 2 * ∑ᶠ x ∈ {x | v x = 0},
          (SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) : ℝ) := by
  -- coordinates in the model space
  let T : ℍ[ℝ] ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (Quaternion.finrank_eq_four.trans hE.symm)
  let T' : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] E :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.trans T
  let b : Basis (Fin 4) ℝ E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map T'.toLinearEquiv
  have hb : ∀ w : Fin 4 → ℍ[ℝ], b.det (fun l => T (w l)) = quaternionBasis.det w := fun w => by
    rw [Basis.det_map, Basis.det_apply, Basis.det_apply]
    congr 1
    ext i l
    rw [Basis.toMatrix_apply, Basis.toMatrix_apply, coe_quaternionBasis_repr]
    simp [T']
  have hbv : ∀ g : E → ℝ, ∫ w, g w ∂b.addHaar = ∫ z, g (T' z) := fun g => by
    rw [← Basis.map_addHaar, OrthonormalBasis.addHaar_eq_volume]
    exact T'.toHomeomorph.measurableEmbedding.integral_map g
  have hF : ContMDiff I 𝓘(ℝ, E) ∞ fun x => T (v x) := T.contDiff.comp_contMDiff hv
  have hFd : ∀ l x, frameDeriv e l (fun x => T (v x)) x = T (frameDeriv e l v x) := fun l x =>
    frameDeriv_clm_apply e l (T : ℍ[ℝ] →L[ℝ] E) ((hv x).mdifferentiableAt (by simp))
  have hF0 : {x | T (v x) = 0} = {x | v x = 0} := by simp
  have hZ : {x | v x = 0}.Finite := finite_setOf_eq_zero hv hr hL fun x hx h => by
    simpa [h] using hvL x hx
  obtain ⟨V, hV, hg⟩ := exists_integral_comp_mul_det_eq b he hF hL
    (C := {w | ‖T.symm w‖ < 1}) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
    (fun x hx => by
      by_contra h
      simp [hvL x h] at hx) (fun x hx => by
      simp only [hFd, hb]
      exact (hr x).det_ne_zero he (by simpa using hx)) (hF0 ▸ hZ)
  -- the step
  obtain ⟨r, hr0, hrV⟩ := Metric.mem_nhds_iff.1 (T.continuous.continuousAt.preimage_mem_nhds
    (by rwa [map_zero] : V ∈ 𝓝 (T 0)))
  obtain ⟨s, hs, hsr, hs1⟩ : ∃ s > 0, 2 * s < r ^ 2 ∧ 2 * s ≤ 1 :=
    ⟨min (r ^ 2 / 4) (1 / 2), lt_min (by positivity) (by norm_num), by
      have := min_le_left (r ^ 2 / 4) (1 / 2)
      nlinarith, by
      have := min_le_right (r ^ 2 / 4) (1 / 2)
      linarith⟩
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition ((t - s) / s)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const s)
  have hψ0 : ∀ t ≤ s, ψ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hs.le)
  have hψ1 : ∀ t, 2 * s ≤ t → ψ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hs).2 (by linarith))
  have hd0 : ∀ t < s, deriv ψ t = 0 := fun t ht => by
    rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    filter_upwards [gt_mem_nhds ht] with z hz using hψ0 z hz.le
  have hd1 : ∀ t, 2 * s < t → deriv ψ t = 0 := fun t ht => by
    rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
    filter_upwards [lt_mem_nhds ht] with z hz using hψ1 z hz.le
  have hc : Continuous fun t => deriv ψ t * t⁻¹ := by
    have h1 : Continuous fun t => deriv ψ t * (max t (s / 2))⁻¹ :=
      (hψ.continuous_deriv (by simp)).mul ((continuous_id.max continuous_const).inv₀ fun t =>
        (lt_max_of_lt_right (half_pos hs)).ne')
    refine h1.congr fun t => ?_
    rcases lt_or_ge t s with ht | ht
    · rw [hd0 t ht, zero_mul, zero_mul]
    · rw [max_eq_left (by linarith)]
  refine ⟨ψ, hψ, ⟨s, hs, hψ0⟩, hψ1 1 hs1, ?_⟩
  have h := hg (fun w => deriv ψ (‖T.symm w‖ ^ 2) * (‖T.symm w‖ ^ 2)⁻¹)
    (hc.comp ((T.symm.continuous.norm).pow 2)) fun w hw => by
      have h1 : r ≤ ‖T.symm w‖ := by
        by_contra! h1
        refine hw (by simpa using hrV (mem_ball_zero_iff.2 h1))
      rw [hd1 _ (hsr.trans_le (pow_le_pow_left₀ hr0.le h1 2)), zero_mul]
  simp only [hFd, hb, T.symm_apply_apply, hbv] at h
  rw [h, finsum_mem_eq_finite_toFinset_sum _ hZ]
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 4), ‖T.symm (T' z)‖ = ‖z‖ := fun z => by
    show ‖T.symm (T (Quaternion.linearIsometryEquivTuple.symm z))‖ = ‖z‖
    rw [T.symm_apply_apply, LinearIsometryEquiv.norm_map]
  simp only [h1]
  rw [integral_deriv_step_norm_sq hψ (hψ0 0 hs.le) hψ1, mul_comm]
  congr 1
  exact Finset.sum_congr (by simp) fun _ _ => rfl

/-- **The charges differ by the number of the zeros**, counted with signs, of a function which
brings the connections together outside a compact set. -/
theorem charge_sub_charge_eq_finsum (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) {L : Set M} (hL : IsCompact L) (hvL : ∀ x ∉ L, v x ≠ 0)
    (hr : ∀ x, IsRegularAt I v x)
    (h2 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) 2
      ((frameVolume e).restrict Lᶜ))
    (h4 : ∀ i, MemLp (fun x => gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) 4
      ((frameVolume e).restrict Lᶜ)) :
    charge he B - charge he A = ∑ᶠ x ∈ {x | v x = 0},
      (SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) : ℝ) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · rw [finsum_of_isEmpty]
    simp [charge, Measure.eq_zero_of_isEmpty]
  have hE : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt (mem_univ x₀))).trans (by simp)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- a function of norm one far out
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset hL
  obtain ⟨L₂, hL₂, hL₁₂⟩ := exists_compact_superset hL₁
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I hL₁.isClosed
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hL₁₂)
  let w : M → ℍ[ℝ] := fun x => (1 - χ x + χ x * ‖v x‖⁻¹) • v x
  have hwv : ∀ x ∈ L, w =ᶠ[𝓝 x] v := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hLL₁ hx)] with y hy
    have h1 : χ y = 0 := hχ0 (interior_subset hy)
    simp [w, h1]
  have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w := fun x => by
    by_cases hx : x ∈ L
    · exact (hv x).congr_of_eventuallyEq (hwv x hx)
    · exact ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).add (χ.contMDiff.contMDiffAt.mul
        (((contDiffAt_norm ℝ (hvL x hx)).contMDiffAt.comp x (hv x)).inv₀
          (norm_ne_zero_iff.2 (hvL x hx))))).smul (hv x)
  have hw1 : ∀ x ∉ L₂, w x = ‖v x‖⁻¹ • v x := fun x hx => by
    have h1 : χ x = 1 := hχ1 fun h => hx (interior_subset h)
    simp [w, h1]
  have hw0 : ∀ x, w x = 0 → x ∈ L := fun x hx => by
    by_contra h1
    have h3 := norm_pos_iff.2 (hvL x h1)
    have h5 : 0 < 1 - χ x + χ x * ‖v x‖⁻¹ := by
      have := (hχ x).1
      have := (hχ x).2
      have := inv_pos.2 h3
      rcases (hχ x).1.eq_or_lt with h6 | h6
      · simp [← h6]
      · nlinarith [mul_pos h6 this]
    exact (smul_ne_zero h5.ne' (hvL x h1)) hx
  have hwr : ∀ x, IsRegularAt I w x := fun x hx => (hr x).congr (hwv x (hw0 x hx)) hx
  have hL₂' : Lᶜ ⊇ L₂ᶜ := compl_subset_compl.2
    ((hLL₁.trans interior_subset).trans (hL₁₂.trans interior_subset))
  have hmem : ∀ (p : ℝ≥0∞) (i : Fin 4), MemLp (fun x =>
      gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x - B i x) p ((frameVolume e).restrict Lᶜ) →
        MemLp (fun x => gaugeTransform e w A i x - B i x) p ((frameVolume e).restrict L₂ᶜ) :=
    fun p i h => (memLp_congr_ae (ae_restrict_of_forall_mem hL₂.measurableSet.compl fun x hx => by
      have h1 : w =ᶠ[𝓝 x] fun y => ‖v y‖⁻¹ • v y := by
        filter_upwards [hL₂.isClosed.isOpen_compl.mem_nhds hx] with y hy using hw1 y hy
      rw [gaugeTransform_congr h1])).2 (h.mono_measure (Measure.restrict_mono hL₂' le_rfl))
  have hwL : ∀ x ∉ L₂, ‖w x‖ = 1 := fun x hx => by
    rw [hw1 x hx]
    exact norm_smul_inv_norm (hvL x (hL₂' hx))
  obtain ⟨ψ, hψ, ⟨c, hc, hψ0⟩, hψ1, h⟩ := exists_integral_det_eq_finsum he hE hw hL₂ hwL hwr
  rw [charge_sub_charge_eq_integral_det he hτ hA hA0 hB hB0 hEA hEB hw hL₂ hwL
    (fun i => hmem 2 i (h2 i)) (fun i => hmem 4 i (h4 i)) hψ hc hψ0 hψ1, h,
    inv_mul_cancel_left₀ (pow_ne_zero 2 Real.pi_ne_zero)]
  have hZ : {x | w x = 0} = {x | v x = 0} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [mem_ofPred_eq, ← (hwv x (hw0 x hx)).eq_of_nhds]
      exact hx
    · show _ • v x = 0
      rw [show v x = 0 from hx, smul_zero]
  rw [hZ]
  refine finsum_mem_congr rfl fun x hx => ?_
  have h1 := hwv x (by_contra fun h1 => hvL x h1 hx)
  have h3 : ∀ l, frameDeriv e l w x = frameDeriv e l v x := fun l =>
    congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L (e l x)) h1.mfderiv_eq
  simp only [h3]

end FurtherProofs.PropertyP
