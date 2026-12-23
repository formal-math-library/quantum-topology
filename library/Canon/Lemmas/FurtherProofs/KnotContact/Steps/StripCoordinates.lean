/-
The coordinates of a holomorphic strip near a chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EndCoordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Dirichlet
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineChart
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.StripDisc

/-!
# The coordinates of a strip near a chord

The coordinates that a family of lines gives are defined along a disc with one finite puncture that
stays near a chord.  At an end its line tends to that of the chord there.

## Main results

* `KnotContact.LineFamily.IsContact.exists_coordinates_of_isDisc`: the coordinates.
* `KnotContact.LineFamily.IsContact.tendsto_bot`, `KnotContact.LineFamily.IsContact.tendsto_top`:
  their limits.
-/

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.LineFamily

variable {F : LineFamily} {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {r b : ℝ}

/-- Near an end where a map tends to the cylinder over a segment, its line is near that of the
segment, and its position is near that of the cylinder. -/
theorem IsContact.exists_forall_lt (hF : F.IsContact r b) {ζ₀ : ℂ × ℂ} (hζ₀ : ζ₀ ∈ ball 0 r) {T : ℝ}
    (hT : Icc 0 T ⊆ Ioo (-r) (b + r)) {u : ℂ → Phase} {x σ : ℝ} (hT0 : 0 ≤ T)
    (h : IsAsymptoticToCylinder u x σ (flowCylinder (F.point ζ₀ 0 1) T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → ∀ p : (ℂ × ℂ) × ℂ, p.1 ∈ ball 0 r →
      p.2.im ∈ Ioo (-r) (b + r) → F.chart p = u (x + Complex.exp w) →
        ‖p.1 - ζ₀‖ < δ ∧ |p.2.im - w.im / Real.pi * T| < δ := by
  obtain ⟨c, ho, hc, hc'⟩ := hF.exists_coordinates
  have hcp {p : (ℂ × ℂ) × ℂ} (h1 : p.1 ∈ ball 0 r) (h2 : p.2.im ∈ Ioo (-r) (b + r)) :
      F.chart p ∈ F.region r b ∧ c (F.chart p) = p := by
    have h3 : F.chart p ∈ F.region r b := ⟨p.1, h1, p.2.im, h2, _, Real.exp_pos _, rfl⟩
    obtain ⟨h4, h5, h6⟩ := hc' _ h3
    exact ⟨h3, hF.injOn_chart ⟨h4, h5⟩ ⟨h1, h2⟩ h6⟩
  have hmem {s : ℝ} (hs : s ∈ Icc 0 T) : (s * Complex.I : ℂ).im ∈ Ioo (-r) (b + r) := by
    simpa using hT hs
  set K : Set Phase := (fun s : ℝ => F.chart (ζ₀, s * Complex.I)) '' Icc 0 T with hK
  have hKc : IsCompact K := isCompact_Icc.image (by simp only [chart, point]; fun_prop)
  have hunif := hKc.uniformContinuousAt_of_continuousAt c (fun y hy => by
    obtain ⟨s, hs, rfl⟩ := hy
    exact hc.continuousOn.continuousAt (ho.mem_nhds (hcp hζ₀ (hmem hs)).1)) (dist_mem_uniformity hδ)
  obtain ⟨η, hη, hη'⟩ := mem_uniformity_dist.1 hunif
  obtain ⟨A, hA, h⟩ := h.exists_forall_le
  obtain ⟨R, hR⟩ := h (min (A / 2) (min (η / 2) (A / 4 * (η / 2)))) (by positivity)
  refine ⟨R, fun w hw hr p hp hp' hpu => ?_⟩
  obtain ⟨h1, h2⟩ := hR w hw hr
  have hn := hF.norm_direction ζ₀ hζ₀
  have hn' := hF.norm_direction p.1 hp
  set s := w.im / Real.pi * T with hs
  have hsT : s ∈ Icc 0 T := ⟨mul_nonneg (div_nonneg hw.1 Real.pi_pos.le) hT0,
    mul_le_of_le_one_left hT0 ((div_le_one Real.pi_pos).2 hw.2)⟩
  have hU : ‖(flowCylinder (F.point ζ₀ 0 1) T w).2‖ = Real.exp (T / Real.pi * w.re) := by
    simp [flowCylinder, point, norm_smul, hn]
  rw [← hpu] at h1 h2
  rw [hU] at h2
  simp only [chart, point, flowCylinder, zero_smul, add_zero, one_smul] at h1 h2
  rw [smul_sub, smul_comm _ A, inv_smul_smul₀ (Real.exp_pos _).ne', smul_smul] at h2
  set k := (Real.exp (T / Real.pi * w.re))⁻¹ * Real.exp p.2.re with hk
  have hk0 : 0 < k := by positivity
  have h3 : ‖F.direction p.1 - F.direction ζ₀‖ ≤ η / 2 := by
    have h4 := norm_direction_sub_le (v := k • F.direction p.1) hn hA ?_
    · rw [norm_smul, hn', mul_one, Real.norm_of_nonneg hk0.le, inv_smul_smul₀ hk0.ne'] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_left (h2.trans ((min_le_right _ _).trans
        (min_le_right _ _))) (by positivity)).trans_eq ?_)
      field_simp
    · have h4 := norm_sub_norm_le (A • F.direction ζ₀) (k • F.direction p.1)
      rw [norm_sub_rev, norm_smul A, hn, mul_one, Real.norm_of_nonneg hA.le] at h4
      linarith [h2.trans (min_le_left _ _)]
  have h4 : dist (c (F.chart (ζ₀, s * Complex.I))) (c (F.chart (p.1, p.2.im * Complex.I))) < δ := by
    refine hη' ?_ ⟨s, hsT, rfl⟩
    rw [dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff]
    refine ⟨lt_of_le_of_lt ?_ (half_lt_self hη), lt_of_le_of_lt ?_ (half_lt_self hη)⟩
    · simpa [chart, point] using h1.trans ((min_le_right _ _).trans (min_le_left _ _))
    · simpa [chart, point] using h3
  rw [(hcp hζ₀ (hmem hsT)).2, (hcp (p := (p.1, p.2.im * Complex.I)) hp (by simpa using hp')).2,
    dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h4
  refine ⟨h4.1, ?_⟩
  have h5 := h4.2
  rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real] at h5
  exact h5

section Ends

variable (hF : F.IsContact r b) {ζ₀ : ℂ × ℂ} (hζ₀ : ζ₀ ∈ ball 0 r) {T : ℝ} (hT0 : 0 ≤ T)
  (hT : Icc 0 T ⊆ Ioo (-r) (b + r)) {u : ℂ → Phase} {x : ℝ} {p : ℂ → (ℂ × ℂ) × ℂ}
  (hp : ∀ w ∈ endStrip, (p w).1 ∈ ball 0 r ∧ (p w).2.im ∈ Ioo (-r) (b + r) ∧
    F.chart (p w) = u (x + Complex.exp w))

include hF hζ₀ hT0 hT hp

/-- At its finite puncture a disc tends to the line of the chord there. -/
theorem IsContact.tendsto_bot
    (h : IsAsymptoticToCylinder u x (-1) (flowCylinder (F.point ζ₀ 0 1) T)) :
    Tendsto (fun w => (p w).1) (comap Complex.re atBot ⊓ 𝓟 endStrip) (𝓝 ζ₀) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨R, hR⟩ := hF.exists_forall_lt hζ₀ hT hT0 h hδ
  rw [eventually_inf_principal]
  refine ((eventually_le_atBot (-R)).comap _).mono fun w hr hw => ?_
  obtain ⟨h1, h2, h3⟩ := hp w hw
  rw [dist_eq_norm]
  exact (hR w hw (by linarith) _ h1 h2 h3).1

/-- At infinity a disc tends to the line of the chord there. -/
theorem IsContact.tendsto_top
    (h : IsAsymptoticToCylinder u 0 1 (flowCylinder (F.point ζ₀ 0 1) T)) :
    Tendsto (fun w => (p w).1) (comap Complex.re atTop ⊓ 𝓟 endStrip) (𝓝 ζ₀) := by
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨R, hR⟩ := hF.exists_forall_lt hζ₀ hT hT0 h hδ
  rw [eventually_inf_principal]
  refine ((eventually_ge_atTop (Real.log (Real.exp R + |x|))).comap _).mono fun w hr hw => ?_
  obtain ⟨h1, h2, h3⟩ := hp w hw
  have h4 : Real.exp R ≤ ‖(x + Complex.exp w : ℂ)‖ := by
    have h5 := (Real.log_le_iff_le_exp (by positivity)).1 hr
    have h6 := norm_sub_le (x + Complex.exp w : ℂ) x
    rw [add_sub_cancel_left, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h6
    linarith
  have h5 : (x + Complex.exp w : ℂ) ≠ 0 := norm_pos_iff.1 ((Real.exp_pos R).trans_le h4)
  have h6 : Complex.log (x + Complex.exp w) ∈ endStrip :=
    log_mem_endStrip (by simpa [upperHalf] using mapsTo_exp_upperHalf hw)
  rw [dist_eq_norm]
  refine (hR _ h6 ?_ _ h1 h2 ?_).1
  · rw [one_mul, Complex.log_re]
    exact (Real.le_log_iff_exp_le (norm_pos_iff.2 h5)).2 h4
  · rw [h3, Complex.exp_log h5, Complex.ofReal_zero, zero_add]

end Ends

/-- **The coordinates of a disc** with one finite puncture near a chord. -/
theorem IsContact.exists_coordinates_of_isDisc (hF : F.IsContact r b) (hJ : IsCylindrical J)
    (hs : F.IsSplit J r b) {x : ℝ} {u U : ℂ → Phase} {U' : Fin 1 → ℂ → Phase}
    (hu : IsDisc L J (fun _ : Fin 1 => x) u U U')
    (hur : ∀ z ∈ upperHalf, z ≠ x → u z ∈ F.region r b) :
    ∃ p : ℂ → (ℂ × ℂ) × ℂ, ContDiffOn ℝ ∞ p endStrip ∧ (∀ w ∈ endStrip, (p w).1 ∈ ball 0 r ∧
      (p w).2.im ∈ Ioo (-r) (b + r) ∧ F.chart (p w) = u (x + Complex.exp w)) ∧
      ∀ w ∈ endStrip, (fderivWithin ℝ p endStrip w 1).1 +
          Complex.I • (fderivWithin ℝ p endStrip w Complex.I).1 = 0 ∧
        (fderivWithin ℝ p endStrip w 1).2 + Complex.I * (fderivWithin ℝ p endStrip w Complex.I).2 =
          Complex.I * (F.slope (p w).1 (fderivWithin ℝ p endStrip w 1).1 +
            Complex.I * F.slope (p w).1 (fderivWithin ℝ p endStrip w Complex.I).1) := by
  obtain ⟨c, -, hc, hc'⟩ := hF.exists_coordinates
  obtain ⟨h1, h2, -⟩ := hu.strip hJ.apply_apply
  have hm {w : ℂ} (hw : w ∈ endStrip) : u (x + Complex.exp w) ∈ F.region r b :=
    hur _ (by simpa [upperHalf] using mapsTo_exp_upperHalf hw) (by simp)
  have hps : ContDiffOn ℝ ∞ (fun w => c (u (x + Complex.exp w))) endStrip :=
    hc.comp h1 fun w hw => hm hw
  refine ⟨_, hps, fun w hw => hc' _ (hm hw), fun w hw => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hc' _ (hm hw)
  refine (hF.add_apply_eq_zero_iff hJ hs h3 h4 _ _).1 ?_
  have h6 := ((hF.contDiffOn_chart.contDiffAt (x := c (u (x + Complex.exp w)))
    ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨h3, mem_univ _⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasFDerivWithinAt w
        ((hps w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h7 : HasFDerivWithinAt (fun w => u (x + Complex.exp w)) _ endStrip w :=
    h6.congr (fun w hw => (hc' _ (hm hw)).2.2.symm) h5.symm
  have h8 := h2 w hw
  rw [h7.fderivWithin (uniqueDiffOn_endStrip w hw)] at h8
  rw [h5]
  exact h8

end KnotContact.LineFamily

end
