/-
Homogeneous maps of the half plane that are limits of holomorphic curves.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Levels
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# Homogeneous maps

The cylinders over chords are homogeneous: if the argument is multiplied by a positive number, then
the covector is multiplied by a power of it.  A homogeneous curve for a cylindrical structure has
no energy.  Therefore a homogeneous map near which there are curves on arbitrarily large half
annuli is a translate of a cylinder over a chord.

## Main results

* `KnotContact.Compactness.IsHomogeneous.density_eq_zero`: homogeneous curves have no energy.
* `KnotContact.Compactness.IsHomogeneous.exists_eq_cylinder`: homogeneous limits are cylinders.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R κ : ℝ} {T : Target} {W : ℂ → Phase}

/-- Smooth maps of the half plane without the origin that are homogeneous with the exponent `κ`. -/
structure IsHomogeneous (W : ℂ → Phase) (κ : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ W ({0}ᶜ ∩ upperHalf)
  mapsTo : MapsTo W ({0}ᶜ ∩ upperHalf) punctured
  map_mul : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → W (t * z) = scaleFibre (t ^ κ) (W z)

/-- The cylinders over chords are homogeneous. -/
theorem isHomogeneous_chordCylinders (i : Chord L × Bool) :
    IsHomogeneous ((chordCylinders L).map i) ((chordCylinders L).action i / Real.pi) where
  contDiffOn := by
    rw [show (chordCylinders L).map i = _ from funext (chordCylinders_map i)]
    exact fun z hz => (contDiffAt_flowStrip hz.2 (by simpa using hz.1)).contDiffWithinAt
  mapsTo z _ := by
    rw [chordCylinders_map]
    exact flowStrip_snd_ne_zero i.1.norm_start one_ne_zero z
  map_mul t ht z _ h0 := by
    rw [chordCylinders_map, chordCylinders_map, flowStrip_mul _ _ ht h0]

theorem action_chordCylinders_ne_zero (i : Chord L × Bool) : (chordCylinders L).action i ≠ 0 := by
  obtain ⟨c, _ | _⟩ := i
  · exact c.length_pos.ne'
  · exact (neg_lt_zero.2 c.length_pos).ne

namespace IsHomogeneous

theorem cotangentLift_comp (hW : IsHomogeneous W κ)
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) : IsHomogeneous (cotangentLift φ ∘ W) κ where
  contDiffOn := (contDiff_cotangentLift φ).comp_contDiffOn hW.contDiffOn
  mapsTo z hz := (cotangentLift_mem_punctured φ).2 (hW.mapsTo hz)
  map_mul t ht z hz h0 := by
    rw [Function.comp_apply, hW.map_mul t ht z hz h0, cotangentLift_scaleFibre]
    rfl

/-- The values on the unit half circle determine the map. -/
theorem exists_eq_scaleFibre (hW : IsHomogeneous W κ) {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    ∃ w ∈ sphere (0 : ℂ) 1 ∩ upperHalf, W z = scaleFibre (‖z‖ ^ κ) (W w) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : ((‖z‖⁻¹ : ℝ) : ℂ) * z ∈ upperHalf := by
    show 0 ≤ (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 hn).le hz
  have h2 : ((‖z‖⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) h0
  refine ⟨_, ⟨?_, h1⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg (inv_pos.2 hn).le,
      inv_mul_cancel₀ hn.ne']
  · rw [← hW.map_mul _ hn _ h1 h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
      Complex.ofReal_one, one_mul]

/-- The points of a homogeneous map are bounded, and its covectors grow like a power. -/
theorem exists_norm_le (hW : IsHomogeneous W κ) : ∃ m > 0, ∃ M, ∀ z ∈ upperHalf, z ≠ 0 →
    ‖(W z).1‖ ≤ M ∧ m * ‖z‖ ^ κ ≤ ‖(W z).2‖ ∧ ‖(W z).2‖ ≤ M * ‖z‖ ^ κ := by
  have hK : IsCompact (sphere (0 : ℂ) 1 ∩ upperHalf) :=
    (isCompact_sphere _ _).inter_right isClosed_upperHalf
  have hsub : sphere (0 : ℂ) 1 ∩ upperHalf ⊆ {0}ᶜ ∩ upperHalf :=
    inter_subset_inter_left _ fun z hz => ne_zero_of_mem_unit_sphere ⟨z, hz⟩
  have hc := hW.contDiffOn.continuousOn.mono hsub
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' hc.snd.norm (a := 0) fun z hz =>
    norm_pos_iff.2 (hW.mapsTo (hsub hz))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨m, hm, M, fun z hz h0 => ?_⟩
  obtain ⟨w, hw, h1⟩ := hW.exists_eq_scaleFibre hz h0
  have hκ : 0 ≤ ‖z‖ ^ κ := by positivity
  rw [h1, scaleFibre, norm_smul, Real.norm_of_nonneg hκ, mul_comm (‖z‖ ^ κ)]
  exact ⟨(norm_fst_le (W w)).trans (hM w hw), mul_le_mul_of_nonneg_right (hmK w hw) hκ,
    mul_le_mul_of_nonneg_right ((_root_.norm_snd_le (W w)).trans (hM w hw)) hκ⟩

/-- The derivative in the radial direction multiplies the covector. -/
theorem fderivWithin_self (hW : IsHomogeneous W κ) {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    fderivWithin ℝ W upperHalf z z = (0, κ • (W z).2) := by
  have hd : DifferentiableWithinAt ℝ W upperHalf z := by
    have h1 := hW.contDiffOn.differentiableOn (by simp) z ⟨h0, hz⟩
    rw [inter_comm] at h1
    exact (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds h0)).1 h1
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 1)).mul_const z
  have h2 : HasDerivAt (fun t : ℝ => W (t * z)) (fderivWithin ℝ W upperHalf z z) 1 := by
    have h3 := (hd.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (s := Ioi 0) (1 : ℝ)
      h1.hasDerivWithinAt (fun t ht => ?_) (by simp))
    · exact h3.hasDerivAt (Ioi_mem_nhds one_pos)
    · show 0 ≤ ((t : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (le_of_lt ht) hz
  have h3 : HasDerivAt (fun t : ℝ => (((W z).1, t ^ κ • (W z).2) : Phase)) (0, κ • (W z).2) 1 := by
    have h4 := Real.hasDerivAt_rpow_const (x := 1) (p := κ) (.inl one_ne_zero)
    rw [Real.one_rpow, mul_one] at h4
    exact (hasDerivAt_const (1 : ℝ) (W z).1).prodMk (h4.smul_const (W z).2)
  refine h2.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds one_pos] with t ht using hW.map_mul t ht z hz h0

/-- **Homogeneous curves have no energy.** -/
theorem density_eq_zero (hW : IsHomogeneous W κ) (hJ : IsCylindrical J)
    (hT : T ∈ cylindricalTargets J) (hc : IsCurve T.acs L upperHalf {0}ᶜ W) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) : T.density upperHalf W z = 0 := by
  have hx : (W z).2 ≠ 0 := hW.mapsTo ⟨h0, hz⟩
  set D := fderivWithin ℝ W upperHalf z
  have hsplit (v : ℂ) : D v = v.re • D 1 + v.im • D Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (by simp [Complex.re_add_im])
  have h1 : D 1 = -J (W z) (D Complex.I) := by
    rw [← hT.1 hx]
    exact eq_neg_of_add_eq_zero_left (hc.holomorphic z ⟨h0, hz⟩)
  have h2 : J (W z) (D 1) = D Complex.I := by
    rw [h1, map_neg, hJ.apply_apply _ hx, neg_neg]
  -- the radial direction and the one along the half circle have no contact part
  have h3 : contactPart (W z) (D z) = 0 := by
    have hr : ‖(W z).2‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h4 : ‖(W z).2‖⁻¹ * (κ * ‖(W z).2‖ ^ 2) * ‖(W z).2‖⁻¹ = κ := by field_simp
    rw [hW.fderivWithin_self hz h0]
    refine Prod.ext ?_ ?_ <;>
      simp [contactPart, real_inner_smul_left, real_inner_smul_right, smul_smul, h4]
  have h4 : contactPart (W z) (D (z * Complex.I)) = 0 := by
    have h5 : D (z * Complex.I) = J (W z) (D z) := by
      rw [hsplit, hsplit z, map_add, map_smul, map_smul, h2,
        show J (W z) (D Complex.I) = -D 1 by rw [h1, neg_neg]]
      simp
      abel
    rw [h5, hJ.contactPart_map hx, h3, map_zero]
  have h5 (v : ℂ) : contactPart (W z) (D v) = 0 := by
    have h6 : v = (v / z).re • z + (v / z).im • (z * Complex.I) := by
      have h7 : v = v / z * z := (div_mul_cancel₀ v h0).symm
      conv_lhs => rw [h7, ← Complex.re_add_im (v / z)]
      simp only [Complex.real_smul]
      ring
    rw [h6, map_add, map_smul, map_smul, contactPart_add, contactPart_smul, contactPart_smul, h3,
      h4, smul_zero, smul_zero, add_zero]
  rw [Target.density, Target.area_eq hT hx, h5, h5]
  simp [liouvillePairing]

/-- **Homogeneous limits are cylinders.**  If there are curves for a cylindrical structure near a
homogeneous map on arbitrarily large half annuli, it is a translate of a cylinder over a chord. -/
theorem exists_eq_cylinder (hW : IsHomogeneous W κ) (hκ : κ ≠ 0) (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) (h : ∀ M : ℝ, ∀ η > 0, ∃ T ∈ cylindricalTargets J, ∃ v : ℂ → Phase,
      IsBoundedCurve T L R upperHalf {z | M⁻¹ < ‖z‖ ∧ ‖z‖ < M} v ∧
        ∀ z ∈ upperHalf, M⁻¹ < ‖z‖ → ‖z‖ < M → relDist (v z) (W z) ≤ η) :
    ∃ i, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, z ≠ 0 →
      W z = scaleFibre s ((chordCylinders L).map i z) := by
  choose T hT v hv hvW using fun n : ℕ => h (n + 2) (1 / (n + 1)) (by positivity)
  have hT' : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hfam := isFamily_cylindricalTargets hJ
  have hsmall : Tendsto (fun n : ℕ => (1 / (n + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hball {z : ℂ} (hz : z ≠ 0) : ∀ᶠ n : ℕ in atTop,
      ball z (‖z‖ / 2) ⊆ {y | (n + 2 : ℝ)⁻¹ < ‖y‖ ∧ ‖y‖ < n + 2} := by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually_ge_atTop (2 * ‖z‖), h1.eventually_ge_atTop (2 * ‖z‖⁻¹)]
      with n hn hn' y hy
    have h2 := abs_lt.1 ((abs_norm_sub_norm_le y z).trans_lt (mem_ball_iff_norm.1 hy))
    refine ⟨?_, by linarith⟩
    have h3 : (n + 2 : ℝ)⁻¹ ≤ ‖z‖ / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_eq_mul_inv]
      exact hn'
    linarith
  have hu : ∀ z ∈ ({0}ᶜ ∩ upperHalf : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
      IsCurve (T n).acs L upperHalf (ball z r) (v n) := fun z hz =>
    ⟨‖z‖ / 2, half_pos (norm_pos_iff.2 hz.1), (hball hz.1).mono fun n hn =>
      (hv n).toIsCurve.mono isOpen_ball hn⟩
  have hlim : TendstoLocallyUniformlyOn v W atTop ({0}ᶜ ∩ upperHalf) := by
    intro U hU z hz
    have h1 : ∀ᶠ y in 𝓝[{0}ᶜ ∩ upperHalf] z, ‖(W y).2‖ < ‖(W z).2‖ + 1 :=
      (hW.contDiffOn.continuousOn z hz).snd.norm.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨_, inter_mem (inter_mem h1 self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds z (half_pos (norm_pos_iff.2 hz.1)))), ?_⟩
    refine tendstoUniformlyOn_of_relDist (fun y hy => hW.mapsTo hy.1.2) (B := ‖(W z).2‖ + 1)
      (fun y hy => le_of_lt hy.1.1) (fun ε hε => ?_) U hU
    filter_upwards [hball hz.1, hsmall.eventually_le_const hε] with n hn hn' y hy
    exact (hvW n y hy.1.2.2 (hn hy.2).1 (hn hy.2).2).trans hn'
  have hc : IsBoundedCurve ⟨J, fun x => ‖x.2‖⁻¹⟩ L R upperHalf {0}ᶜ W := by
    refine ⟨(hfam.tendstoSmoothlyOn hL (.inr rfl) isOpen_compl_singleton hT hu
      hW.contDiffOn.continuousOn hW.mapsTo hlim).isCurve hW.contDiffOn hW.mapsTo
        isOpen_compl_singleton (.inr rfl) hL (Target.tendstoTarget_of_isSame hT)
          (hfam.contDiffOn_acs _ hT') hu, fun z hz => ?_⟩
    refine le_of_tendsto (hlim.tendsto_at hz).fst_nhds.norm ?_
    filter_upwards [hball hz.1] with n hn
    exact (hv n).norm_le z ⟨hn (mem_ball_self (half_pos (norm_pos_iff.2 hz.1))), hz.2⟩
  rcases exists_eq_cylinder_of_density_eq_zero hJ hL hT' hc fun z hz h0 =>
    hW.density_eq_zero hJ hT' hc.toIsCurve hz h0 with ⟨y, hy⟩ | ⟨i, -, s, hs, hi⟩
  · have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
    have h1 := hW.map_mul 2 two_pos _ hI Complex.I_ne_zero
    have h2 : ((2 : ℝ) : ℂ) * Complex.I ∈ upperHalf := by simp [upperHalf]
    rw [hy _ h2 (by simp), hy _ hI Complex.I_ne_zero] at h1
    have h3 : y.2 ≠ 0 := hy _ hI Complex.I_ne_zero ▸ hW.mapsTo ⟨Complex.I_ne_zero, hI⟩
    have h4 : (2 : ℝ) ^ κ = 1 := by
      have h5 := congrArg Prod.snd h1
      have h6 : ((2 : ℝ) ^ κ - 1) • y.2 = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact h5.symm
      exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_right h3)
    exact absurd ((Real.rpow_right_inj two_pos (by norm_num)).1
      (h4.trans (Real.rpow_zero 2).symm)) hκ
  · exact ⟨i, s, hs, hi⟩

end IsHomogeneous

end KnotContact.Compactness
