/-
The map on a neck between two maps that tend to the same cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Join
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Necks
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Affine
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The neck

A map that tends to a cylinder at a puncture, and one that tends to the same cylinder at infinity
and is put in at a small scale, are joined on the half circles between them.

## Main results

* `KnotContact.Gluing.jetDist_comp_affine`: distances in affine coordinates.
* `KnotContact.Gluing.exists_norm_mul_gradientSize_le`: cylinders have a bounded gradient.
* `KnotContact.Gluing.exists_neck`: the map on the neck.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (IsLagrangianCone fderivWithin_scaleFibre fibreScaling gradientSize
  gradientSize_scale relDist relDist_scaleFibre)
open ScaledHalfPlane (hasFDerivWithinAt_affine mapsTo_affine)

variable {L : Set Phase} {N : Phase → Phase} {V u u' y : ℂ → Phase} {z : ℂ} {r c t : ℝ}

theorem jetDist_congr (hz : z ∈ upperHalf) (h : u =ᶠ[𝓝[upperHalf] z] u')
    (hy : y =ᶠ[𝓝[upperHalf] z] V) : jetDist r y u z = jetDist r V u' z := by
  simp only [jetDist, relDist, h.fderivWithin_eq (h.self_of_nhdsWithin hz),
    hy.fderivWithin_eq (hy.self_of_nhdsWithin hz), h.self_of_nhdsWithin hz,
    hy.self_of_nhdsWithin hz]

theorem relDist_le_jetDist (hr : 0 ≤ r) : relDist (u z) (y z) ≤ jetDist r y u z :=
  le_add_of_nonneg_right (by positivity)

theorem jetDist_mono (hr : r ≤ t) : jetDist r y u z ≤ jetDist t y u z :=
  add_le_add_right (mul_le_mul_of_nonneg_right hr (by positivity)) _

/-- Two maps near a third one are near each other. -/
theorem jetDist_le_add (hr : 0 ≤ r) (hy : (y z).2 ≠ 0) (h : jetDist r y u z ≤ 1 / 2) :
    jetDist r u u' z ≤ 2 * (jetDist r y u z + jetDist r y u' z) := by
  have h0 : 0 < ‖(y z).2‖ := norm_pos_iff.2 hy
  have h1 : ‖(u z).2‖⁻¹ ≤ 2 * ‖(y z).2‖⁻¹ := by
    have h2 := norm_sub_norm_le (y z).2 (u z).2
    have h3 := (relDist_le_jetDist hr).trans h
    have h4 : ‖(y z).2‖⁻¹ * ‖(u z).2 - (y z).2‖ ≤ 1 / 2 :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h3
    rw [inv_mul_le_iff₀ h0, norm_sub_rev] at h4
    refine (inv_anti₀ (half_pos h0) (by linarith)).trans_eq ?_
    rw [inv_div, div_eq_mul_inv]
  have h2 {E : Type} [SeminormedAddCommGroup E] (a b c : E) : ‖a - b‖ ≤ ‖b - c‖ + ‖a - c‖ := by
    rw [norm_sub_rev b c, add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub a c b
  have h3 (f : Phase →L[ℝ] Space) (a b c : ℂ →L[ℝ] Phase) :
      ‖f.comp (a - b)‖ ≤ ‖f.comp (b - c)‖ + ‖f.comp (a - c)‖ := by
    simpa only [ContinuousLinearMap.comp_sub] using h2 (f.comp a) (f.comp b) (f.comp c)
  unfold jetDist relDist
  set d := fderivWithin ℝ y upperHalf z
  set e := fderivWithin ℝ u upperHalf z
  set e' := fderivWithin ℝ u' upperHalf z
  calc ‖(u' z).1 - (u z).1‖ + ‖(u z).2‖⁻¹ * ‖(u' z).2 - (u z).2‖ +
        r * (‖(ContinuousLinearMap.fst ℝ Space Space).comp (e' - e)‖ +
          ‖(u z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp (e' - e)‖)
      ≤ 2 * ‖(u' z).1 - (u z).1‖ + 2 * ‖(y z).2‖⁻¹ * ‖(u' z).2 - (u z).2‖ +
        r * (2 * ‖(ContinuousLinearMap.fst ℝ Space Space).comp (e' - e)‖ +
          2 * ‖(y z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp (e' - e)‖) := by
        gcongr <;> exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
    _ ≤ 2 * (‖(u z).1 - (y z).1‖ + ‖(u' z).1 - (y z).1‖) +
        2 * ‖(y z).2‖⁻¹ * (‖(u z).2 - (y z).2‖ + ‖(u' z).2 - (y z).2‖) +
        r * (2 * (‖(ContinuousLinearMap.fst ℝ Space Space).comp (e - d)‖ +
            ‖(ContinuousLinearMap.fst ℝ Space Space).comp (e' - d)‖) +
          2 * ‖(y z).2‖⁻¹ * (‖(ContinuousLinearMap.snd ℝ Space Space).comp (e - d)‖ +
            ‖(ContinuousLinearMap.snd ℝ Space Space).comp (e' - d)‖)) := by
        gcongr <;> first | exact h2 _ _ _ | exact h3 _ _ _ _
    _ = _ := by ring

/-- The derivative of a map in affine coordinates, with its covectors scaled. -/
theorem fderivWithin_comp_affine (hc : 0 < c) (ht : 0 < t) (x : ℝ) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf ((z - x) / t)) :
    fderivWithin ℝ (fun z : ℂ => scaleFibre c (u ((z - x) / t))) upperHalf z =
      (fibreScaling c).comp (t⁻¹ • fderivWithin ℝ u upperHalf ((z - x) / t)) := by
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  have h := hu.hasFDerivWithinAt.comp z (hasFDerivWithinAt_affine t x upperHalf z)
    (mapsTo_affine ht x)
  refine (fderivWithin_scaleFibre hc hS).trans (congrArg _ ((h.fderivWithin hS).trans ?_))
  ext v : 1
  simp

/-- The distance of two maps in affine coordinates, when the covectors are scaled. -/
theorem jetDist_comp_affine (hc : 0 < c) (ht : 0 < t) (x : ℝ) (hz : z ∈ upperHalf)
    (hy : DifferentiableWithinAt ℝ y upperHalf ((z - x) / t))
    (hu : DifferentiableWithinAt ℝ u upperHalf ((z - x) / t)) :
    jetDist r (fun z => scaleFibre c (y ((z - x) / t)))
      (fun z => scaleFibre c (u ((z - x) / t))) z = jetDist (r / t) y u ((z - x) / t) := by
  simp only [jetDist, relDist_scaleFibre hc, fderivWithin_comp_affine hc ht x hz hy,
    fderivWithin_comp_affine hc ht x hz hu]
  generalize fderivWithin ℝ u upperHalf ((z - x) / t) = a
  generalize fderivWithin ℝ y upperHalf ((z - x) / t) = b
  have h1 : (ContinuousLinearMap.fst ℝ Space Space).comp
      ((fibreScaling c).comp (t⁻¹ • a) - (fibreScaling c).comp (t⁻¹ • b)) =
        t⁻¹ • (ContinuousLinearMap.fst ℝ Space Space).comp (a - b) := by
    ext v : 1
    simp [fibreScaling, smul_sub]
  have h2 : (ContinuousLinearMap.snd ℝ Space Space).comp
      ((fibreScaling c).comp (t⁻¹ • a) - (fibreScaling c).comp (t⁻¹ • b)) =
        c • t⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).comp (a - b) := by
    ext v : 1
    simp [fibreScaling, smul_sub, smul_comm c]
  have h3 : ‖(scaleFibre c (y ((z - x) / t))).2‖ = c * ‖(y ((z - x) / t)).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
  rw [h1, h2, h3, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht).le,
    Real.norm_of_nonneg hc.le, mul_inv]
  congr 1
  field_simp

/-- A map that is equivariant under the scalings has a bounded gradient at the scale. -/
theorem exists_norm_mul_gradientSize_le {κ : ℝ} (hV : ContDiffOn ℝ ∞ V (upperHalf \ {0}))
    (hV0 : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0)
    (hVκ : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ κ) (V z)) :
    ∃ A : ℝ, ∀ z ∈ upperHalf, z ≠ 0 → ‖z‖ * gradientSize upperHalf V z ≤ A := by
  have hU : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  have hd : ContinuousOn (fderivWithin ℝ V upperHalf) (upperHalf \ {0}) :=
    (hV.continuousOn_fderivWithin (hU.inter isOpen_compl_singleton) (by simp)).congr
      fun z hz => (fderivWithin_inter (isOpen_compl_singleton.mem_nhds hz.2)).symm
  have hg : ContinuousOn (gradientSize upperHalf V) (upperHalf \ {0}) :=
    ((continuousOn_const.clm_comp hd).norm).add ((hV.continuousOn.snd.norm.inv₀
      fun z hz => norm_ne_zero_iff.2 (hV0 z hz.1 hz.2)).mul (continuousOn_const.clm_comp hd).norm)
  have hK : IsCompact (upperHalf ∩ sphere (0 : ℂ) 1) :=
    (isCompact_sphere _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hg.mono fun z hz => ⟨hz.1,
    ne_zero_of_mem_unit_sphere (⟨z, hz.2⟩ : sphere (0 : ℂ) 1)⟩)
  refine ⟨A, fun z hz h0 => ?_⟩
  have ht : 0 < ‖z‖ := norm_pos_iff.2 h0
  have htz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hm : MapsTo (fun w : ℂ => ‖z‖ * w) ({0}ᶜ ∩ upperHalf) ({0}ᶜ ∩ upperHalf) := fun w hw =>
    ⟨mul_ne_zero htz hw.1, by
      change 0 ≤ (‖z‖ * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg ht.le hw.2⟩
  have hz' : ((‖z‖ : ℂ)⁻¹ * z) ∈ {0}ᶜ ∩ upperHalf := ⟨mul_ne_zero (inv_ne_zero htz) h0, by
    change 0 ≤ ((‖z‖ : ℂ)⁻¹ * z).im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 ht).le hz⟩
  have hV' : ContDiffOn ℝ ∞ V ({0}ᶜ ∩ upperHalf) := by rwa [inter_comm]
  have h1 := Compactness.gradientSize_comp hV' isOpen_compl_singleton hU isOpen_compl_singleton
    (h := fun w : ℂ => ‖z‖ * w) (by fun_prop) hm hz'
  have h2 : gradientSize upperHalf (V ∘ fun w : ℂ => ‖z‖ * w) ((‖z‖ : ℂ)⁻¹ * z) =
      gradientSize upperHalf V ((‖z‖ : ℂ)⁻¹ * z) := by
    have he : (V ∘ fun w : ℂ => ‖z‖ * w) =ᶠ[𝓝[upperHalf] ((‖z‖ : ℂ)⁻¹ * z)]
        fun w => scaleFibre (‖z‖ ^ κ) (V w) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hz'.1)] with w hw hw0
      exact hVκ ‖z‖ ht w hw hw0
    refine Eq.trans ?_ (gradientSize_scale hU (Real.rpow_pos_of_pos ht κ) hz'.2)
    simp only [gradientSize, he.fderivWithin_eq (he.self_of_nhdsWithin hz'.2),
      he.self_of_nhdsWithin hz'.2]
  have h3 : deriv (fun w : ℂ => ‖z‖ * w) ((‖z‖ : ℂ)⁻¹ * z) = ‖z‖ := by simp
  have h4 : (‖z‖ : ℂ) * ((‖z‖ : ℂ)⁻¹ * z) = z := mul_inv_cancel_left₀ htz z
  rw [h3, h4, Complex.norm_real, norm_norm, h2] at h1
  rw [← h1]
  exact (le_abs_self _).trans (hA _ ⟨hz'.2, by simp [ht.ne']⟩)

/-- A map like the cylinders over chords is bounded, with its gradient at the scale. -/
theorem IsConicMap.exists_bound {κ : ℝ} (hV : IsConicMap L V κ) :
    ∃ A : ℝ, ∀ z ∈ upperHalf, z ≠ 0 →
      ‖(V z).1‖ ≤ A ∧ ‖z‖ * gradientSize upperHalf V z ≤ A := by
  obtain ⟨A, hA⟩ := exists_norm_mul_gradientSize_le hV.contDiffOn hV.fibre_ne_zero hV.map_mul
  have hK : IsCompact (upperHalf ∩ sphere (0 : ℂ) 1) :=
    (isCompact_sphere _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hV.contDiffOn.continuousOn.fst.mono
    fun z hz => ⟨hz.1, ne_zero_of_mem_unit_sphere (⟨z, hz.2⟩ : sphere (0 : ℂ) 1)⟩)
  refine ⟨max B A, fun z hz h0 => ⟨?_, (hA z hz h0).trans (le_max_right _ _)⟩⟩
  have ht : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hz' : (‖z‖ : ℂ)⁻¹ * z ∈ upperHalf := by
    change 0 ≤ ((‖z‖ : ℂ)⁻¹ * z).im
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 ht).le hz
  have h1 := hV.map_mul ‖z‖ ht _ hz' (by simp [h0])
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ht.ne')] at h1
  rw [h1]
  exact (hB _ ⟨hz', by simp [ht.ne']⟩).trans (le_max_left _ _)

/-- A function that is one near the origin and zero far out, with a bounded gradient at the
scale. -/
theorem exists_cutOff : ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧ (∀ w, b w ∈ Icc (0 : ℝ) 1) ∧
    (∀ w, Real.exp 1 * ‖w‖ ≤ 1 → b w = 1) ∧ (∀ w, Real.exp 1 ≤ ‖w‖ → b w = 0) ∧
    ∃ A : ℝ, ∀ w, ‖w‖ * ‖fderiv ℝ b w‖ ≤ A := by
  let f : ContDiffBump (0 : ℂ) := ⟨(Real.exp 1)⁻¹, Real.exp 1, by positivity,
    (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 one_pos)).trans (Real.one_lt_exp_iff.2 one_pos)⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  refine ⟨f, hf, fun w => ⟨f.nonneg, f.le_one⟩, fun w hw => f.one_of_mem_closedBall ?_, fun w hw =>
    f.zero_of_le_dist ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    change ‖w‖ ≤ (Real.exp 1)⁻¹
    rwa [← one_div, le_div_iff₀' (Real.exp_pos 1)]
  · simpa using hw
  · have hc : Continuous fun w : ℂ => ‖w‖ * ‖fderiv ℝ f w‖ :=
      continuous_norm.mul (hf.continuous_fderiv (by simp)).norm
    obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support
      (f.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_left
    exact ⟨A, fun w => (le_abs_self _).trans (hA w)⟩

section Neck

variable {D E : ℂ → Phase} {κ B A C R ε a a' lam : ℝ}

/-- The cylinder in other coordinates. -/
private theorem cylinder_eq (hV : IsConicMap L V κ) (ha' : 0 < a') (hl : 0 < lam) {x : ℝ}
    (hz : z ∈ upperHalf) (hx : z ≠ x) :
    scaleFibre (a / a' * lam ^ κ) (scaleFibre a' (V ((z - x) / lam))) =
      scaleFibre a (V (z - x)) := by
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h := hV.map_mul lam hl ((z - x) / lam) (mapsTo_affine hl x hz)
    (div_ne_zero (sub_ne_zero.2 hx) hl')
  rw [mul_div_cancel₀ _ hl'] at h
  rw [h, scaleFibre_scaleFibre, scaleFibre_scaleFibre]
  congr 1
  field_simp

/-- The distance of the second map from the cylinder, in the coordinates of the first one. -/
theorem jetDist_neck_le (hV : IsConicMap L V κ) (ha : 0 < a) (ha' : 0 < a')
    (hl : 0 < lam) {x : ℝ} (hE : ContDiffOn ℝ ∞ E {z ∈ upperHalf | R < ‖z‖})
    (hEV : ∀ z ∈ upperHalf, R < ‖z‖ →
      jetDist ‖z‖ (fun z => scaleFibre a' (V z)) E z ≤ C * ‖z‖ ^ (-ε))
    (hz : z ∈ upperHalf) (hx : z ≠ x) (hR : R * lam < ‖z - x‖) :
    jetDist ‖z - x‖ (fun z => scaleFibre a (V (z - x)))
      (fun z => scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam))) z ≤
        C * (lam / ‖z - x‖) ^ ε := by
  have hw : (z - x) / lam ∈ upperHalf := mapsTo_affine hl x hz
  have hw0 : (z - x) / lam ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hx) (Complex.ofReal_ne_zero.2 hl.ne')
  have hn : ‖(z - x) / lam‖ = ‖z - x‖ / lam := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hRw : R < ‖(z - x) / lam‖ := by rwa [hn, lt_div_iff₀ hl]
  have h := hEV _ hw hRw
  rw [hn, Real.rpow_neg_eq_inv_rpow, inv_div] at h
  refine le_trans (le_of_eq ?_) h
  have hEd : DifferentiableWithinAt ℝ E upperHalf ((z - x) / lam) :=
    ((hE.differentiableOn (by simp)) _ ⟨hw, hRw⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_lt continuous_const continuous_norm).mem_nhds hRw))
  have hVd : DifferentiableWithinAt ℝ (fun z => scaleFibre a' (V z)) upperHalf ((z - x) / lam) :=
    (fibreScaling a').differentiableAt.comp_differentiableWithinAt _
      (((hV.contDiffOn.differentiableOn (by simp)) _ ⟨hw, hw0⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hw0)))
  rw [← jetDist_comp_affine (c := a / a' * lam ^ κ) (by positivity) hl x hz hVd hEd]
  refine jetDist_congr hz .rfl ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx)] with w hw hwx
  exact (cylinder_eq hV ha' hl hw hwx).symm

/-- The cylinder about another point. -/
private theorem gradientSize_cylinder_le (hV : IsConicMap L V κ)
    (hA : ∀ z ∈ upperHalf, z ≠ 0 → ‖z‖ * gradientSize upperHalf V z ≤ A) (ha : 0 < a) {x : ℝ}
    (hz : z ∈ upperHalf) (hx : z ≠ x) :
    ‖z - x‖ * gradientSize upperHalf (fun z => scaleFibre a (V (z - x))) z ≤ A := by
  have hU : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  have him (w : ℂ) : (w - x).im = w.im := by simp
  have hm : MapsTo (fun w : ℂ => w - x) ({(x : ℂ)}ᶜ ∩ upperHalf) ({0}ᶜ ∩ upperHalf) :=
    fun w hw => ⟨sub_ne_zero.2 hw.1, (hw.2 : 0 ≤ w.im).trans_eq (him w).symm⟩
  have hV' : ContDiffOn ℝ ∞ V ({0}ᶜ ∩ upperHalf) := by
    rw [inter_comm]
    exact hV.contDiffOn
  have h := Compactness.gradientSize_comp hV' isOpen_compl_singleton hU isOpen_compl_singleton
    (h := fun w : ℂ => w - x) (by fun_prop) hm ⟨hx, hz⟩
  have h1 : deriv (fun w : ℂ => w - x) z = 1 := by simp
  rw [h1, norm_one, one_mul] at h
  have hw := hm ⟨hx, hz⟩
  rw [gradientSize_scale hU ha hz]
  exact (congrArg _ h).trans_le (hA _ hw.2 hw.1)

end Neck

/-- **The neck.**  Two maps that tend to the same cylinder, one at a puncture and one at infinity,
are joined at every small scale to one map, which is near the cylinder on the whole neck. -/
theorem exists_neck (hL : IsLagrangianCone L) (hN : IsRetraction L N) {κ : ℝ}
    (hV : IsConicMap L V κ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ lam₀ > 0, ∃ C' : ℝ, ∀ (D E : ℂ → Phase) (x a a' lam : ℝ), 0 < a → 0 < a' →
      ContDiffOn ℝ ∞ D {z ∈ upperHalf | z ≠ x ∧ ‖z - x‖ < r} →
      (∀ s : ℝ, s ≠ x → |s - x| < r → D s ∈ L) →
      (∀ z ∈ upperHalf, z ≠ x → ‖z - x‖ < r →
        jetDist ‖z - x‖ (fun z => scaleFibre a (V (z - x))) D z ≤ C * ‖z - x‖ ^ ε) →
      ContDiffOn ℝ ∞ E {z ∈ upperHalf | R < ‖z‖} → (∀ s : ℝ, R < |s| → E s ∈ L) →
      (∀ z ∈ upperHalf, R < ‖z‖ →
        jetDist ‖z‖ (fun z => scaleFibre a' (V z)) E z ≤ C * ‖z‖ ^ (-ε)) →
      0 < lam → lam < lam₀ →
      ∃ u : ℂ → Phase,
        (∀ z : ℂ, Real.exp 1 * √lam ≤ ‖z - x‖ → u z = D z) ∧
        (∀ z : ℂ, Real.exp 1 * ‖z - x‖ ≤ √lam →
          u z = scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam))) ∧
        ContDiffOn ℝ ∞ u {z ∈ upperHalf | R * lam < ‖z - x‖ ∧ ‖z - x‖ < r} ∧
        (∀ s : ℝ, R * lam < |s - x| → |s - x| < r → u s ∈ L) ∧
        ∀ z ∈ upperHalf, R * lam < ‖z - x‖ → ‖z - x‖ < r →
          jetDist ‖z - x‖ (fun z => scaleFibre a (V (z - x))) u z ≤
            C' * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) := by
  obtain ⟨B, hB⟩ := hV.exists_bound
  obtain ⟨b, hb, hb01, hb1, hb0, A', hA'⟩ := exists_cutOff
  obtain ⟨ρ₁, hρ₁, M, hM⟩ := hN.exists_jetDist_join_le B (max B A')
  obtain ⟨ρ₂, hρ₂, hjoin⟩ := hN.exists_join_mem hL B
  set C₁ := |C| + 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  obtain ⟨δ, hδ, hδρ, hδr, hδR⟩ :
      ∃ δ > 0, 2 * C₁ * δ ^ ε ≤ min ρ₁ ρ₂ ∧ δ ≤ r ∧ R * δ ≤ 1 / 2 := by
    have h1 : Tendsto (fun δ : ℝ => 2 * C₁ * δ ^ ε) (𝓝[>] 0) (𝓝 (2 * C₁ * 0 ^ ε)) :=
      ((Real.continuousAt_rpow_const 0 ε (.inr hε.le)).tendsto.const_mul _).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hε.ne', mul_zero] at h1
    have h2 : Tendsto (fun δ : ℝ => R * δ) (𝓝[>] 0) (𝓝 (R * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h2
    obtain ⟨δ, ⟨h3, h4⟩, h5, h6⟩ := (((h1.eventually_le_const (lt_min hρ₁ hρ₂)).and
      (h2.eventually_le_const one_half_pos)).and ((eventually_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)))).exists
    exact ⟨δ, h5, h3, le_of_lt h6, h4⟩
  refine ⟨(δ / (2 * Real.exp 1)) ^ 2, by positivity, C₁ * (1 + |M|),
    fun D E x a a' lam ha ha' hD hDL hDV hE hEL hEV hl hlam => ?_⟩
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  have hsδ : 2 * Real.exp 1 * √lam < δ := by
    have := Real.sqrt_lt_sqrt hl.le hlam
    rwa [Real.sqrt_sq (by positivity), lt_div_iff₀' (by positivity)] at this
  set F := fun z : ℂ => scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam)) with hF
  set y := fun z : ℂ => scaleFibre a (V (z - x)) with hy
  have hn (z : ℂ) : ‖(z - x) / √lam‖ = ‖z - x‖ / √lam := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hu0 (z : ℂ) (h : Real.exp 1 * √lam ≤ ‖z - x‖) :
      join N (b ((z - x) / √lam)) (F z) (D z) = D z := by
    rw [hb0 _ (by rwa [hn, le_div_iff₀ hs]), join_zero]
  have hu1 (z : ℂ) (h : Real.exp 1 * ‖z - x‖ ≤ √lam) :
      join N (b ((z - x) / √lam)) (F z) (D z) = F z := by
    rw [hb1 _ (by rwa [hn, ← mul_div_assoc, div_le_one hs]), join_one]
  have hmid (z : ℂ) (h1 : √lam < 2 * Real.exp 1 * ‖z - x‖) (h2 : ‖z - x‖ < 2 * Real.exp 1 * √lam) :
      z ≠ x ∧ ‖z - x‖ < r ∧ R * lam < ‖z - x‖ ∧
        C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) ≤ min ρ₁ ρ₂ := by
    have h3 : 0 < ‖z - x‖ := pos_of_mul_pos_right (hs.trans h1) (by positivity)
    have h4 : lam / ‖z - x‖ < δ := by
      rw [div_lt_iff₀ h3]
      nlinarith [Real.mul_self_sqrt hl.le]
    refine ⟨sub_ne_zero.1 (norm_pos_iff.1 h3), (h2.trans hsδ).trans_le hδr, ?_, le_trans ?_ hδρ⟩
    · rw [div_lt_iff₀ h3] at h4
      nlinarith
    · have h5 := Real.rpow_le_rpow h3.le (h2.trans hsδ).le hε.le
      have h6 := Real.rpow_le_rpow (by positivity) h4.le hε.le
      nlinarith
  have hcont : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  have hDs {z : ℂ} (hz : z ∈ upperHalf) (h1 : z ≠ x) (h2 : ‖z - x‖ < r) :
      ContDiffWithinAt ℝ ∞ D upperHalf z :=
    (hD z ⟨hz, h1, h2⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (inter_mem
      (isOpen_compl_singleton.mem_nhds h1) ((isOpen_lt hcont continuous_const).mem_nhds h2)))
  have hFs {z : ℂ} (hz : z ∈ upperHalf) (h : R * lam < ‖z - x‖) :
      ContDiffWithinAt ℝ ∞ F upperHalf z := by
    have h1 : R < ‖(z - x) / lam‖ := by
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, lt_div_iff₀ hl]
    have h2 : ContDiffWithinAt ℝ ∞ E upperHalf ((z - x) / lam) :=
      (hE _ ⟨mapsTo_affine hl x hz, h1⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
        ((isOpen_lt continuous_const continuous_norm).mem_nhds h1))
    have h3 : ContDiffWithinAt ℝ ∞ (fun w : ℂ => (w - x) / lam) upperHalf z := by fun_prop
    exact (fibreScaling _).contDiff.contDiffAt.comp_contDiffWithinAt z
      (h2.comp z h3 (mapsTo_affine hl x))
  have hbs : ContDiff ℝ ∞ fun z : ℂ => b ((z - x) / √lam) := hb.comp (by fun_prop)
  have hp (z : ℂ) : 0 ≤ ‖z - x‖ ^ ε ∧ 0 ≤ (lam / ‖z - x‖) ^ ε := ⟨by positivity, by positivity⟩
  have hC : C ≤ C₁ := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hyD {z : ℂ} (hz : z ∈ upperHalf) (h1 : z ≠ x) (h2 : ‖z - x‖ < r) :
      jetDist ‖z - x‖ y D z ≤ C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) := by
    refine (hDV z hz h1 h2).trans ?_
    nlinarith [hp z]
  have hyF {z : ℂ} (hz : z ∈ upperHalf) (h1 : z ≠ x) (h2 : R * lam < ‖z - x‖) :
      jetDist ‖z - x‖ y F z ≤ C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) := by
    refine (jetDist_neck_le hV ha ha' hl hE hEV hz h1 h2).trans ?_
    nlinarith [hp z]
  have hest {z : ℂ} (hz : z ∈ upperHalf) (h1 : √lam < 2 * Real.exp 1 * ‖z - x‖)
      (h2 : ‖z - x‖ < 2 * Real.exp 1 * √lam) : (F z).2 ≠ 0 ∧ (D z).2 ≠ 0 ∧
        (b ((z - x) / √lam) • F z + (1 - b ((z - x) / √lam)) • D z).2 ≠ 0 ∧
        jetDist ‖z - x‖ y (fun z => join N (b ((z - x) / √lam)) (F z) (D z)) z ≤
          M * (C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε)) := by
    obtain ⟨k1, k2, k3, k4⟩ := hmid z h1 h2
    have hw : z - x ∈ upperHalf := by simpa [upperHalf] using hz
    have hw0 : z - x ≠ 0 := sub_ne_zero.2 k1
    have hV1 := hV.fibre_ne_zero _ hw hw0
    refine hM z hz (fun z => b ((z - x) / √lam)) y F D ‖z - x‖ _
      ((hbs.differentiable (by simp)) z).differentiableWithinAt ?_
      ((hFs hz k3).differentiableWithinAt (by simp))
      ((hDs hz k1 k2).differentiableWithinAt (by simp))
      (smul_ne_zero ha.ne' hV1) (hB _ hw hw0).1 (norm_nonneg _) (hb01 _) ?_
      ((gradientSize_cylinder_le hV (fun z hz h => (hB z hz h).2) ha hz k1).trans (le_max_left _ _))
      (k4.trans (min_le_left _ _)) (hyF hz k1 k3) (hyD hz k1 k2)
    · have h3 : ContDiffWithinAt ℝ ∞ V upperHalf (z - x) :=
        (hV.contDiffOn _ ⟨hw, hw0⟩).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hw0))
      exact (fibreScaling a).differentiableAt.comp_differentiableWithinAt z
        ((h3.differentiableWithinAt (by simp)).comp z (by fun_prop) fun w hw => by
          simpa [upperHalf] using hw)
    · have h3 := (hb.differentiable (by simp) ((z - x) / √lam)).hasFDerivAt.comp_hasFDerivWithinAt
        z (hasFDerivWithinAt_affine √lam x upperHalf z)
      have h4 : ‖fderivWithin ℝ (fun z : ℂ => b ((z - x) / √lam)) upperHalf z‖ ≤
          ‖fderiv ℝ b ((z - x) / √lam)‖ * (√lam)⁻¹ := by
        refine (congrArg norm (h3.fderivWithin (uniqueDiffWithinAt_upper hz))).trans_le
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le, ContinuousLinearMap.norm_id, mul_one]
      refine le_trans ?_ ((hA' ((z - x) / √lam)).trans (le_max_right _ _))
      rw [hn, div_eq_mul_inv]
      nlinarith [norm_nonneg (z - x)]
  have hev {z : ℂ} {P : ℝ → Prop} (hP : IsOpen {d | P d}) (h : P ‖z - x‖) :
      ∀ᶠ w : ℂ in 𝓝[upperHalf] z, P ‖w - x‖ :=
    mem_nhdsWithin_of_mem_nhds ((hP.preimage hcont).mem_nhds h)
  have hx {z : ℂ} (h : R * lam < ‖z - x‖) : z ≠ x := by
    rintro rfl
    rw [sub_self, norm_zero] at h
    exact h.not_ge (by positivity)
  have htri (z : ℂ) : Real.exp 1 * √lam < ‖z - x‖ ∨ Real.exp 1 * ‖z - x‖ < √lam ∨
      √lam < 2 * Real.exp 1 * ‖z - x‖ ∧ ‖z - x‖ < 2 * Real.exp 1 * √lam := by
    rw [mul_assoc, mul_assoc]
    rcases lt_or_ge (Real.exp 1 * √lam) ‖z - x‖ with h3 | h3
    · exact .inl h3
    rcases lt_or_ge (Real.exp 1 * ‖z - x‖) √lam with h4 | h4
    · exact .inr (.inl h4)
    exact .inr (.inr ⟨by linarith, by linarith [mul_pos he hs]⟩)
  refine ⟨fun z => join N (b ((z - x) / √lam)) (F z) (D z), hu0, hu1, ?_, ?_, ?_⟩
  · rintro z ⟨hz, h1, h2⟩
    refine ContDiffWithinAt.mono (s := upperHalf) ?_ fun w hw => hw.1
    rcases htri z with h3 | h4 | ⟨h5, h6⟩
    · exact (hDs hz (hx h1) h2).congr_of_eventuallyEq
        ((hev (isOpen_lt continuous_const continuous_id) h3).mono fun w hw => hu0 w hw.le)
        (hu0 z h3.le)
    · exact (hFs hz h1).congr_of_eventuallyEq
        ((hev (P := fun d => Real.exp 1 * d < √lam) (isOpen_lt (by fun_prop) continuous_const)
          h4).mono fun w hw => hu1 w hw.le) (hu1 z h4.le)
    have h7 : {w ∈ upperHalf | √lam < 2 * Real.exp 1 * ‖w - x‖ ∧ ‖w - x‖ < 2 * Real.exp 1 * √lam} ∈
        𝓝[upperHalf] z := by
      filter_upwards [self_mem_nhdsWithin,
        hev (P := fun d => √lam < 2 * Real.exp 1 * d) (isOpen_lt continuous_const (by fun_prop)) h5,
        hev (P := fun d => d < 2 * Real.exp 1 * √lam) (isOpen_lt continuous_id continuous_const) h6]
        with w w1 w2 w3 using ⟨w1, w2, w3⟩
    refine (hN.contDiffOn_join (S := {w ∈ upperHalf | √lam < 2 * Real.exp 1 * ‖w - x‖ ∧
      ‖w - x‖ < 2 * Real.exp 1 * √lam}) hbs.contDiffOn (fun w hw => ?_) (fun w hw => ?_)
        (fun w hw => ?_) z ⟨hz, h5, h6⟩).mono_of_mem_nhdsWithin h7
    · exact (hFs hw.1 (hmid w hw.2.1 hw.2.2).2.2.1).mono fun w hw => hw.1
    · exact (hDs hw.1 (hmid w hw.2.1 hw.2.2).1 (hmid w hw.2.1 hw.2.2).2.1).mono fun w hw => hw.1
    · obtain ⟨m1, m2, m3, -⟩ := hest hw.1 hw.2.1 hw.2.2
      exact ⟨m1, m2, m3⟩
  · intro s h1 h2
    have hsx : ‖(s : ℂ) - x‖ = |s - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsu : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
    rw [← hsx] at h1 h2
    have hne : (s : ℂ) - x ≠ 0 := sub_ne_zero.2 (hx h1)
    have hne' : s ≠ x := fun h => hx h1 (congrArg _ h)
    have hDs : D s ∈ L := hDL s hne' (hsx ▸ h2)
    have hFs : F s ∈ L := by
      have h3 : R < |(s - x) / lam| := by
        rwa [abs_div, abs_of_pos hl, lt_div_iff₀ hl, ← hsx]
      have h4 := hL.scale_mem _ (hEL _ h3) (a / a' * lam ^ κ) (by positivity)
      rwa [Complex.ofReal_div, Complex.ofReal_sub] at h4
    change join N (b ((s - x) / √lam)) (F s) (D s) ∈ L
    rcases htri s with h3 | h4 | ⟨h3, h4⟩
    · rwa [hu0 s h3.le]
    · rwa [hu1 s h4.le]
    have h5 := (hmid s h3 h4).2.2.2.trans (min_le_right _ _)
    have h6 := hL.scale_mem _ (hV.boundary (s - x) (sub_ne_zero.2 hne')) a ha
    rw [Complex.ofReal_sub] at h6
    exact hjoin (y s) h6 (hB _ (by simp [upperHalf]) hne).1 _ hFs _ hDs _ (hb01 _)
      ((relDist_le_jetDist (norm_nonneg _)).trans ((hyF hsu (hx h1) h1).trans h5))
      ((relDist_le_jetDist (norm_nonneg _)).trans ((hyD hsu (hx h1) h2).trans h5))
  · intro z hz h1 h2
    have hq : 0 ≤ C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) := by positivity
    have hq1 : C₁ * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) ≤
        C₁ * (1 + |M|) * (‖z - x‖ ^ ε + (lam / ‖z - x‖) ^ ε) := by
      rw [mul_comm C₁ (1 + |M|), mul_assoc]
      exact le_mul_of_one_le_left hq (le_add_of_nonneg_right (abs_nonneg M))
    rcases htri z with h3 | h4 | ⟨h3, h4⟩
    · rw [jetDist_congr hz ((hev (isOpen_lt continuous_const continuous_id) h3).mono
        fun w hw => hu0 w hw.le) .rfl]
      exact (hyD hz (hx h1) h2).trans hq1
    · rw [jetDist_congr hz ((hev (P := fun d => Real.exp 1 * d < √lam) (isOpen_lt (by fun_prop)
        continuous_const) h4).mono fun w hw => hu1 w hw.le) .rfl]
      exact (hyF hz (hx h1) h1).trans hq1
    refine (hest hz h3 h4).2.2.2.trans ?_
    rw [mul_comm C₁ (1 + |M|), mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one)) hq

theorem jetDist_self : jetDist r u u z = 0 := by
  simp [jetDist, relDist]

/-- **The neck is near both maps.** -/
theorem exists_neck_near (hL : IsLagrangianCone L) (hN : IsRetraction L N) {κ : ℝ}
    (hV : IsConicMap L V κ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (C Λ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ lam₀ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (D E : ℂ → Phase) (x a a' lam : ℝ), 0 < a → 0 < a' →
      ContDiffOn ℝ ∞ D {z ∈ upperHalf | z ≠ x ∧ ‖z - x‖ < r} →
      (∀ s : ℝ, s ≠ x → |s - x| < r → D s ∈ L) →
      (∀ z ∈ upperHalf, z ≠ x → ‖z - x‖ < r →
        jetDist ‖z - x‖ (fun z => scaleFibre a (V (z - x))) D z ≤ C * ‖z - x‖ ^ ε) →
      ContDiffOn ℝ ∞ E {z ∈ upperHalf | R < ‖z‖} → (∀ s : ℝ, R < |s| → E s ∈ L) →
      (∀ z ∈ upperHalf, R < ‖z‖ →
        jetDist ‖z‖ (fun z => scaleFibre a' (V z)) E z ≤ C * ‖z‖ ^ (-ε)) →
      0 < lam → lam < lam₀ →
      ∃ u : ℂ → Phase,
        (∀ z : ℂ, Real.exp 1 * √lam ≤ ‖z - x‖ → u z = D z) ∧
        (∀ z : ℂ, Real.exp 1 * ‖z - x‖ ≤ √lam →
          u z = scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam))) ∧
        ContDiffOn ℝ ∞ u {z ∈ upperHalf | R * lam < ‖z - x‖ ∧ ‖z - x‖ < r} ∧
        (∀ s : ℝ, R * lam < |s - x| → |s - x| < r → u s ∈ L) ∧
        (∀ z ∈ upperHalf, Real.exp (-Λ) * √lam < ‖z - x‖ → ‖z - x‖ < r →
          jetDist ‖z - x‖ D u z ≤ K * √lam ^ ε) ∧
        ∀ z ∈ upperHalf, ‖z - x‖ < Real.exp Λ * √lam →
          jetDist ‖z - x‖ (fun z => scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam))) u z ≤
            K * √lam ^ ε := by
  obtain ⟨lam₀, hlam₀, C', h⟩ := exists_neck hL hN hV hr hε C hR
  set k := Real.exp (|Λ| + 1) with hk
  have hk0 : 0 < k := Real.exp_pos _
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      |C| * k ^ ε * t ^ ε ≤ 1 / 2 ∧ k * t < r ∧ R * k * t < 1 := by
    have h1 : Tendsto (fun t : ℝ => |C| * k ^ ε * t ^ ε) (𝓝 0) (𝓝 (|C| * k ^ ε * 0 ^ ε)) :=
      (Real.continuousAt_rpow_const 0 ε (.inr hε.le)).tendsto.const_mul _
    have h2 (a : ℝ) : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 (a * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    have h3 := h2 k
    have h4 := h2 (R * k)
    rw [Real.zero_rpow hε.ne', mul_zero] at h1
    rw [mul_zero] at h3 h4
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ((h1.eventually_le_const one_half_pos).and
      ((h3.eventually_lt_const hr).and (h4.eventually_lt_const one_pos)))
    exact ⟨δ, hδ, fun t ht ht' => hδ' (by rwa [Real.dist_0_eq_abs, abs_of_pos ht])⟩
  refine ⟨min lam₀ (δ ^ 2), lt_min hlam₀ (by positivity), 2 * (|C| * k ^ ε + |C'| * (2 * k ^ ε)),
    by positivity, fun D E x a a' lam ha ha' hD hDL hDV hE hEL hEV hl hlam => ?_⟩
  obtain ⟨u, hu0, hu1, hu2, hu3, hu4⟩ := h D E x a a' lam ha ha' hD hDL hDV hE hEL hEV hl
    (hlam.trans_le (min_le_left _ _))
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  obtain ⟨k1, k2, k3⟩ := hδ' (√lam) hs (by
    have := Real.sqrt_lt_sqrt hl.le (hlam.trans_le (min_le_right _ _))
    rwa [Real.sqrt_sq hδ.le] at this)
  set y := fun z : ℂ => scaleFibre a (V (z - x)) with hy
  set F := fun z : ℂ => scaleFibre (a / a' * lam ^ κ) (E ((z - x) / lam)) with hF
  have hwin {z : ℂ} (hz : z ∈ upperHalf) (h1 : √lam ≤ k * ‖z - x‖) (h2 : ‖z - x‖ ≤ k * √lam) :
      jetDist ‖z - x‖ D u z ≤ 2 * (|C| * k ^ ε + |C'| * (2 * k ^ ε)) * √lam ^ ε ∧
        jetDist ‖z - x‖ F u z ≤ 2 * (|C| * k ^ ε + |C'| * (2 * k ^ ε)) * √lam ^ ε := by
    have h3 : 0 < ‖z - x‖ := pos_of_mul_pos_right (hs.trans_le h1) hk0.le
    have hlam2 := Real.mul_self_sqrt hl.le
    have h4 : R * lam < ‖z - x‖ := by
      have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hR hs.le)
      have h6 := mul_lt_mul_of_pos_right k3 h3
      nlinarith
    have h5 : z ≠ x := sub_ne_zero.1 (norm_pos_iff.1 h3)
    have h6 : ‖z - x‖ ^ ε ≤ k ^ ε * √lam ^ ε := by
      rw [← Real.mul_rpow hk0.le hs.le]
      exact Real.rpow_le_rpow h3.le h2 hε.le
    have h7 : (lam / ‖z - x‖) ^ ε ≤ k ^ ε * √lam ^ ε := by
      rw [← Real.mul_rpow hk0.le hs.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hε.le
      rw [div_le_iff₀ h3]
      nlinarith
    have h8 : 0 ≤ ‖z - x‖ ^ ε := by positivity
    have h9 : 0 ≤ (lam / ‖z - x‖) ^ ε := by positivity
    have hb {a b t : ℝ} (hb : b ≤ a * t) (ht : 0 ≤ t) {t' : ℝ} (ht' : t ≤ t') : b ≤ |a| * t' :=
      hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self a) ht).trans
        (mul_le_mul_of_nonneg_left ht' (abs_nonneg a)))
    have e1 := hb (hDV z hz h5 (h2.trans_lt k2)) h8 h6
    have e2 := hb (jetDist_neck_le hV ha ha' hl hE hEV hz h5 h4) h9 h7
    have e3 := hb (hu4 z hz h4 (h2.trans_lt k2)) (add_nonneg h8 h9) (add_le_add h6 h7)
    have hy0 : (y z).2 ≠ 0 := smul_ne_zero ha.ne'
      (hV.fibre_ne_zero _ (by simpa [upperHalf] using hz) (sub_ne_zero.2 h5))
    rw [← mul_assoc] at e1 e2
    have e4 := jetDist_le_add (norm_nonneg _) hy0 (e1.trans k1) (u' := u)
    have e5 := jetDist_le_add (norm_nonneg _) hy0 (e2.trans k1) (u' := u)
    constructor <;> linarith
  have hK0 : 0 ≤ 2 * (|C| * k ^ ε + |C'| * (2 * k ^ ε)) * √lam ^ ε := by positivity
  have he : Real.exp 1 ≤ k := Real.exp_le_exp.2 (le_add_of_nonneg_left (abs_nonneg Λ))
  have hΛ : Real.exp Λ ≤ k := Real.exp_le_exp.2 ((le_abs_self Λ).trans (le_add_of_nonneg_right
    zero_le_one))
  have hΛ' : 1 ≤ k * Real.exp (-Λ) := by
    rw [hk, ← Real.exp_add]
    exact Real.one_le_exp (by linarith [le_abs_self Λ])
  have hcont : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  refine ⟨u, hu0, hu1, hu2, hu3, fun z hz h1 h2 => ?_, fun z hz h1 => ?_⟩
  · rcases lt_or_ge (Real.exp 1 * √lam) ‖z - x‖ with h3 | h3
    · have h4 : u =ᶠ[𝓝[upperHalf] z] D := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const hcont).mem_nhds h3)] with w hw
        exact hu0 w (le_of_lt hw)
      rwa [jetDist_congr hz h4 .rfl, jetDist_self]
    refine (hwin hz ?_ (h3.trans (mul_le_mul_of_nonneg_right he hs.le))).1
    have h4 := mul_le_mul_of_nonneg_left h1.le hk0.le
    rw [← mul_assoc] at h4
    exact (le_mul_of_one_le_left hs.le hΛ').trans h4
  · rcases lt_or_ge (Real.exp 1 * ‖z - x‖) √lam with h3 | h3
    · have h4 : u =ᶠ[𝓝[upperHalf] z] F := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (continuous_const.mul hcont) continuous_const).mem_nhds h3)] with w hw
        exact hu1 w (le_of_lt hw)
      rwa [jetDist_congr hz h4 .rfl, jetDist_self]
    exact (hwin hz (h3.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
      (h1.le.trans (mul_le_mul_of_nonneg_right hΛ hs.le))).2

end KnotContact.Gluing
