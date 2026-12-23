/-
Two smooth lines of the plane below the same obstacle are isotopic.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.ZeroSetFamily
import Canon.Lemmas.FurtherProofs.BorderedSlides.LongCurve
import Mathlib.Analysis.Complex.Isometry

/-!
# Isotopies of long curves

Two long curves of the plane that pass below the same closed connected set are carried to each
other by an isotopy with compact support off this set.  The part of the plane below a long curve is
the image of the lower half plane under a map that is the identity far out: this is the smooth disc
bounded by the closed curve, corrected near the point at infinity.  So both curves can be pushed
down to the graph of the same deep function.

## Main results

* `FurtherProofs.BorderedSlides.IsLongCurve.exists_lowerChart`: the chart below a long curve.
* `FurtherProofs.BorderedSlides.IsLongCurve.exists_supportedFamily`: the isotopy.
-/

open Set Function Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.BorderedSlides

open PlaneCurve (inversion IsCurveAt)

variable {L E : Set ℂ}

/-- The round disc below the inverted axis. -/
theorem circleHeight_lt_zero_iff {w : ℂ} :
    circleHeight w < 0 ↔ 2 * w - Complex.I ∈ ball (0 : ℂ) 1 := by
  have h := norm_sub_half w
  have e : ‖2 * w - Complex.I‖ = 2 * ‖w - Complex.I / 2‖ := by
    rw [show 2 * w - Complex.I = 2 * (w - Complex.I / 2) by ring, norm_mul, Complex.norm_ofNat]
  rw [mem_ball_zero_iff, e]
  constructor <;> intro h1 <;> nlinarith [norm_nonneg (w - Complex.I / 2)]

/-- The circle of the inverted axis. -/
theorem circleHeight_eq_zero_iff {w : ℂ} :
    circleHeight w = 0 ↔ 2 * w - Complex.I ∈ sphere (0 : ℂ) 1 := by
  have h := norm_sub_half w
  have e : ‖2 * w - Complex.I‖ = 2 * ‖w - Complex.I / 2‖ := by
    rw [show 2 * w - Complex.I = 2 * (w - Complex.I / 2) by ring, norm_mul, Complex.norm_ofNat]
  rw [mem_sphere_zero_iff_norm, e]
  constructor <;> intro h1 <;> nlinarith [norm_nonneg (w - Complex.I / 2)]

/-- A smooth Jordan curve through `I` bounds a smooth disc, parametrised by the disc below the
inverted axis, with the point `I` kept and the orientation preserved there. -/
theorem exists_disc {Γ : Set ℂ} {γ : Circle → ℂ} (hγ : Continuous γ) (hi : Injective γ)
    (hr : range γ = Γ) (hs : ∀ p ∈ Γ, IsCurveAt Γ p) (hI : Complex.I ∈ Γ) :
    ∃ (b : ℂ → ℂ) (Ω : Set ℂ), ContDiff ℝ ∞ b ∧ IsOpen Ω ∧ {w | circleHeight w ≤ 0} ⊆ Ω ∧
      InjOn b Ω ∧ (∀ w ∈ Ω, Bijective (fderiv ℝ b w)) ∧
      b '' {w | circleHeight w < 0} = Jordan.inside Γ ∧ b '' {w | circleHeight w = 0} = Γ ∧
      b Complex.I = Complex.I ∧ 0 < (fderiv ℝ b Complex.I).det := by
  subst hr
  obtain ⟨β, O, hβ, hO, hDO, hβi, hβd, hβs, hβb, -⟩ := PlaneCurve.exists_smoothDisc hγ hi hs
  obtain ⟨u, hu, huI⟩ : ∃ u ∈ sphere (0 : ℂ) 1, β u = Complex.I := by
    have : Complex.I ∈ β '' sphere 0 1 := hβs ▸ hI
    exact this
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  -- a linear isometry that carries `I` to this point and makes the disc positive there
  obtain ⟨A, hA, hAI, hdet⟩ : ∃ A : ℂ ≃L[ℝ] ℂ, (∀ z, ‖A z‖ = ‖z‖) ∧ A Complex.I = u ∧
      0 < ((fderiv ℝ β u).comp (A : ℂ →L[ℝ] ℂ)).det := by
    have hne : (fderiv ℝ β u).det ≠ 0 := by
      have h2 := hβd u (hDO (sphere_subset_closedBall hu))
      exact ((LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2
        ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ β u).toLinearMap) h2⟩)).ne_zero
    have hdet : ∀ A : ℂ ≃ₗᵢ[ℝ] ℂ, ((fderiv ℝ β u).comp
        (A.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)).det =
          (fderiv ℝ β u).det * LinearMap.det (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := fun A =>
      LinearMap.det_comp _ _
    rcases hne.lt_or_gt with hneg | hpos
    · set c : Circle := ⟨Complex.I * u, mem_sphere_zero_iff_norm.2 (by simp [hu1])⟩
      refine ⟨(Complex.conjLIE.trans (rotation c)).toContinuousLinearEquiv,
        fun z => LinearIsometryEquiv.norm_map _ z, ?_, ?_⟩
      · show rotation c (conj Complex.I) = u
        rw [rotation_apply, Complex.conj_I]
        show Complex.I * u * -Complex.I = u
        linear_combination (-u) * Complex.I_mul_I
      · have h : LinearMap.det ((Complex.conjLIE.trans (rotation c)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
            LinearMap.det ((rotation c).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) *
              LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := LinearMap.det_comp _ _
        rw [hdet, h, det_rotation, Complex.det_conjLIE]
        linarith
    · set c : Circle := ⟨-Complex.I * u, mem_sphere_zero_iff_norm.2 (by simp [hu1])⟩
      refine ⟨(rotation c).toContinuousLinearEquiv, fun z => LinearIsometryEquiv.norm_map _ z,
        ?_, ?_⟩
      · show rotation c Complex.I = u
        rw [rotation_apply]
        show -Complex.I * u * Complex.I = u
        linear_combination (-u) * Complex.I_mul_I
      · rw [hdet, det_rotation]
        linarith
  set a : ℂ → ℂ := fun w => A (2 * w - Complex.I)
  have had : ∀ w, HasFDerivAt a ((2 : ℝ) • (A : ℂ →L[ℝ] ℂ)) w := fun w => by
    have h1 : HasFDerivAt (fun w : ℂ => 2 * w - Complex.I)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) w := by
      refine (((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (2 : ℝ)).sub_const
        Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp
    refine (A.hasFDerivAt.comp w h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hac : ContDiff ℝ ∞ a :=
    A.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hab : ∀ w, a w = A (2 * w - Complex.I) := fun w => rfl
  have hsurj : Surjective a := fun z => ⟨(A.symm z + Complex.I) / 2, by
    rw [hab]
    ring_nf
    simp⟩
  have hinj : Injective a := fun z w h => by linear_combination A.injective h / 2
  have h1 : ∀ w, (circleHeight w < 0 ↔ a w ∈ ball (0 : ℂ) 1) ∧
      (circleHeight w = 0 ↔ a w ∈ sphere (0 : ℂ) 1) := fun w => by
    rw [circleHeight_lt_zero_iff, circleHeight_eq_zero_iff]
    simp only [mem_ball_zero_iff, mem_sphere_zero_iff_norm, hab, hA, and_self]
  have hbd : ∀ w, fderiv ℝ (β ∘ a) w = (fderiv ℝ β (a w)).comp ((2 : ℝ) • (A : ℂ →L[ℝ] ℂ)) :=
    fun w => (((hβ.differentiable (by simp) _).hasFDerivAt).comp w (had w)).fderiv
  have haI : a Complex.I = u := by rw [hab, ← hAI]; congr 1; ring
  refine ⟨β ∘ a, a ⁻¹' O, hβ.comp hac, hO.preimage hac.continuous, fun w hw => ?_,
    hβi.comp hinj.injOn fun w hw => hw, fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · refine hDO (mem_closedBall_zero_iff.2 ?_)
    rcases (show circleHeight w ≤ 0 from hw).lt_or_eq with h | h
    · exact (mem_ball_zero_iff.1 ((h1 w).1.1 h)).le
    · exact (mem_sphere_zero_iff_norm.1 ((h1 w).2.1 h)).le
  · rw [hbd]
    have h2 := hβd _ hw
    have h3 : Bijective (fderiv ℝ β (a w)) :=
      ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ β (a w)).toLinearMap) h2⟩
    refine h3.comp ?_
    exact ⟨fun x y h => A.injective (smul_right_injective ℂ (two_ne_zero (α := ℝ)) h),
      fun y => ⟨A.symm ((2 : ℝ)⁻¹ • y), by simp⟩⟩
  · rw [← hβb, image_comp]
    congr 1
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ (h1 w).1.1 hw,
      fun hz => let ⟨w, hw⟩ := hsurj z; ⟨w, (h1 w).1.2 (hw ▸ hz), hw⟩⟩
  · rw [← hβs, image_comp]
    congr 1
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ (h1 w).2.1 hw,
      fun hz => let ⟨w, hw⟩ := hsurj z; ⟨w, (h1 w).2.2 (hw ▸ hz), hw⟩⟩
  · rw [comp_apply, haI, huI]
  · have h : ((2 : ℝ) • (fderiv ℝ β u).comp (A : ℂ →L[ℝ] ℂ)).det =
        2 ^ Module.finrank ℝ ℂ * ((fderiv ℝ β u).comp (A : ℂ →L[ℝ] ℂ)).det :=
      LinearMap.det_smul _ _
    rw [hbd, haI, ContinuousLinearMap.comp_smul, h]
    positivity

/-- The inversion about `I` of a point given from infinity. -/
theorem circleHeight_inv {ζ : ℂ} (hζ : ζ ≠ Complex.I) :
    SignType.sign (circleHeight (ζ - Complex.I)⁻¹) = SignType.sign ζ.im := by
  have h : 0 < Complex.normSq (ζ - Complex.I) := Complex.normSq_pos.2 (sub_ne_zero.2 hζ)
  have e : circleHeight (ζ - Complex.I)⁻¹ = ζ.im * (Complex.normSq (ζ - Complex.I))⁻¹ := by
    rw [circleHeight, map_inv₀, Complex.inv_im]
    simp only [Complex.sub_im, Complex.I_im]
    field_simp
    ring
  rw [e, sign_mul, sign_pos (inv_pos.2 h), mul_one]

/-- A real linear map of the plane which keeps the real axis and its upper side, and the
orientation, is joined to the identity by such maps. -/
theorem injective_blend {D : ℂ →L[ℝ] ℂ} (hdet : 0 < D.det) (h1 : (D 1).im = 0)
    (h2 : 0 ≤ (D Complex.I).im) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - s) • ContinuousLinearMap.id ℝ ℂ + s • D) := by
  have hd : D.det = (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re := by
    have h := LinearMap.det_toMatrix Complex.basisOneI (D : ℂ →ₗ[ℝ] ℂ)
    rw [Matrix.det_fin_two] at h
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [show D.det = LinearMap.det (D : ℂ →ₗ[ℝ] ℂ) from rfl, ← h]
    simp only [ContinuousLinearMap.coe_coe]
    ring
  rw [hd, h1, zero_mul, sub_zero] at hdet
  have hm : 0 < (D Complex.I).im := h2.lt_of_ne fun h => by rw [← h] at hdet; simp at hdet
  have ha : 0 < (D 1).re := pos_of_mul_pos_left hdet hm.le
  rw [injective_iff_map_eq_zero]
  intro v hv
  have e : D v = v.re • D 1 + v.im • D Complex.I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [map_add, ← map_smul, ← map_smul]
    simp
  have h3 : (1 - s) • v + s • D v = 0 := hv
  rw [e] at h3
  have hi := congrArg Complex.im h3
  have hr := congrArg Complex.re h3
  simp only [Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re, smul_eq_mul,
    Complex.zero_im, Complex.zero_re, h1, mul_zero, zero_add] at hi hr
  have him : v.im = 0 := by
    have h4 : 0 < (1 - s) + s * (D Complex.I).im := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · have := mul_pos h hm
        linarith [hs.2]
    have h5 : v.im * ((1 - s) + s * (D Complex.I).im) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right h4.ne'
  have hre : v.re = 0 := by
    have h4 : 0 < (1 - s) + s * (D 1).re := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · have := mul_pos h ha
        linarith [hs.2]
    rw [him] at hr
    have h5 : v.re * ((1 - s) + s * (D 1).re) = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right h4.ne'
  exact Complex.ext hre him

/-- **The germ of a map that keeps the inverted axis and its sides** is that of a diffeomorphism of
the plane that does so everywhere. -/
theorem exists_supportedFamily_germ {b : ℂ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbI : b Complex.I = Complex.I) (hdet : 0 < (fderiv ℝ b Complex.I).det)
    (hside : ∀ᶠ w in 𝓝 Complex.I,
      SignType.sign (circleHeight (b w)) = SignType.sign (circleHeight w)) :
    ∃ R : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ R ∧
      (∀ t w, SignType.sign (circleHeight (R t w)) = SignType.sign (circleHeight w)) ∧
      ∀ᶠ w in 𝓝 Complex.I, R 1 w = b w := by
  set q : ℂ → ℂ := fun ζ => (ζ - Complex.I)⁻¹ with hq
  set p : ℂ → ℂ := fun w => Complex.I + w⁻¹ with hp
  have hqp : ∀ w, w ≠ 0 → q (p w) = w := fun w hw => by simp [hq, hp]
  have hpq : ∀ ζ, p (q ζ) = ζ := fun ζ => by simp [hq, hp]
  have hq0 : q 0 = Complex.I := by simp [hq]
  have hB : ∀ ζ ∈ ball (0 : ℂ) (1 / 2), ζ ≠ Complex.I := fun ζ hζ h => by
    rw [h, mem_ball_zero_iff, Complex.norm_I] at hζ
    norm_num at hζ
  have hqd : ∀ ζ, ζ ≠ Complex.I → ContDiffAt ℝ ∞ q ζ := fun ζ hζ =>
    (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hζ)
  have hpd : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ p w := fun w hw =>
    contDiffAt_const.add (contDiffAt_id.inv hw)
  -- the germ in the chart
  set G : ℂ → ℂ := fun ζ => p (b (q ζ)) with hG
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) (1 / 2) ∧ b (q ζ) ≠ 0 ∧
      SignType.sign (circleHeight (b (q ζ))) = SignType.sign (circleHeight (q ζ)) := by
    have hc : ContinuousAt q 0 := (hqd 0 (hB 0 (mem_ball_self (by norm_num)))).continuousAt
    refine Eventually.and (ball_mem_nhds _ (by norm_num)) (Eventually.and ?_ ?_)
    · refine (hb.continuous.continuousAt.comp hc).eventually_ne ?_
      rw [comp_apply, hq0, hbI]
      exact Complex.I_ne_zero
    · exact hc.eventually (hq0.symm ▸ hside)
  obtain ⟨W, hWs, hW, h0W⟩ := _root_.eventually_nhds_iff.1 hev
  have hGd : ContDiffOn ℝ ∞ G W := fun ζ hζ =>
    ((hpd _ (hWs ζ hζ).2.1).comp ζ (hb.contDiffAt.comp ζ
      (hqd ζ (hB ζ (hWs ζ hζ).1)))).contDiffWithinAt
  have hGs : ∀ ζ ∈ W, SignType.sign (G ζ).im = SignType.sign ζ.im := fun ζ hζ => by
    obtain ⟨h1, h2, h3⟩ := hWs ζ hζ
    rw [circleHeight_inv (hB ζ h1), ← hqp _ h2] at h3
    rw [← h3, circleHeight_inv]
    simpa [hp] using h2
  have hG0 : G 0 = 0 := by simp [hG, hp, hq0, hbI]
  -- its differential
  set D : ℂ →L[ℝ] ℂ := fderiv ℝ b Complex.I with hD
  have hGD : HasFDerivAt G D 0 := by
    have h1 : HasFDerivAt q (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have h := ((hasDerivAt_id (0 : ℂ)).sub_const Complex.I).inv (by simp)
      refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have h2 : HasFDerivAt b D (q 0) := hq0.symm ▸ (hb.differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt p (ContinuousLinearMap.id ℝ ℂ) (b (q 0)) := by
      rw [hq0, hbI]
      have h := (hasDerivAt_inv Complex.I_ne_zero).const_add Complex.I
      refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    exact h3.comp 0 (h2.comp 0 h1)
  have hline : ∀ v : ℂ, HasDerivAt (fun t : ℝ => (G (t • v)).im) (D v).im 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt G D ((0 : ℝ) • v) := by rwa [zero_smul]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.comp_hasDerivAt (0 : ℝ) h1))
  have hmem : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ W := fun v => by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this (hW.mem_nhds h0W)
  have hD1 : (D 1).im = 0 := by
    refine (hline 1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hmem 1] with t ht
    have := hGs _ ht
    rw [Complex.smul_im, Complex.one_im, smul_zero, sign_zero] at this
    exact sign_eq_zero_iff.1 this
  have hDI : 0 ≤ (D Complex.I).im := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hline Complex.I)).mono_left
      (nhdsWithin_mono _ fun t ht => (ne_of_gt ht : t ≠ 0) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0)
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hmem Complex.I)] with t ht0 ht
    have h2 := hGs _ ht
    have h3 : 0 < (t • Complex.I).im := by simpa using ht0
    rw [sign_pos h3, sign_eq_one_iff] at h2
    rw [zero_add, zero_smul, hG0, Complex.zero_im, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) h2.le
  -- the extension
  set f : ℝ → ℂ → ℂ := fun s ζ => (1 - s) • ζ + s • G ζ with hf
  have hfd : ∀ s, HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ ℂ + s • D) 0 := fun s =>
    ((hasFDerivAt_id (0 : ℂ)).const_smul (1 - s)).add (hGD.const_smul s)
  obtain ⟨Θ, τ, hΘ, hsides, -, -, hτ1, -, hΘf⟩ :=
    Manifold.exists_supportedFamily_extending (K := {0}) (W := W) (O := ball (0 : ℂ) (1 / 2))
      (V := ∅) (f := f) isCompact_singleton hW (singleton_subset_iff.2 h0W)
      (by
        refine ContDiffOn.add ?_ ?_
        · exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn
        · exact contDiff_fst.contDiffOn.smul (hGd.comp contDiffOn_snd fun x hx => hx.2))
      (fun y _ => by simp [hf]) isOpen_ball isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => injOn_singleton _ _)
      (fun s hs y hy => by
        rw [mem_singleton_iff.1 hy, (hfd s).fderiv]
        have h := injective_blend hdet hD1 hDI hs
        exact ⟨h, LinearMap.surjective_of_injective
          (f := ((1 - s) • ContinuousLinearMap.id ℝ ℂ + s • D).toLinearMap) h⟩)
      (fun s _ y hy => Or.inl (by
        rw [mem_singleton_iff.1 hy]
        simp [hf, hG0]))
  have hkeep : ∀ t ζ, SignType.sign (Θ t ζ).im = SignType.sign ζ.im := fun t ζ => by
    have h := hsides Complex.imCLM 0 Complex.I (by simp) (by simp) (fun r hr y hy => ?_) t ζ
    · simpa using h
    · have h1 := hGs y hy
      show ((1 - r) • y + r • G y).im = 0 ↔ y.im = 0
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
      rcases lt_trichotomy y.im 0 with h0 | h0 | h0
      · rw [sign_neg h0, sign_eq_neg_one_iff] at h1
        refine iff_of_false (fun h2 => ?_) h0.ne
        rcases hr.1.eq_or_lt with h3 | h3
        · rw [← h3] at h2; simp at h2; exact h0.ne h2
        · nlinarith [hr.2, mul_pos_of_neg_of_neg h0 h1]
      · rw [h0, sign_zero, sign_eq_zero_iff] at h1
        simp [h0, h1]
      · rw [sign_pos h0, sign_eq_one_iff] at h1
        refine iff_of_false (fun h2 => ?_) h0.ne'
        rcases hr.1.eq_or_lt with h3 | h3
        · rw [← h3] at h2; simp at h2; exact h0.ne' h2
        · nlinarith [hr.2]
  -- back to the plane of the circle
  have hqi : Injective q := fun ζ ζ' h => by rw [← hpq ζ, ← hpq ζ', h]
  obtain ⟨R, hR, hRq⟩ := hΘ.exists_conj (φ := q) isOpen_ball
    (fun ζ hζ => (hqd ζ (hB ζ hζ)).contDiffWithinAt) hqi.injOn fun ζ hζ => by
      have h : HasDerivAt q (-1 / (ζ - Complex.I) ^ 2) ζ :=
        ((hasDerivAt_id' ζ).sub_const Complex.I).inv (sub_ne_zero.2 (hB ζ hζ))
      have hne : -1 / (ζ - Complex.I) ^ 2 ≠ 0 :=
        div_ne_zero (by simp) (pow_ne_zero 2 (sub_ne_zero.2 (hB ζ hζ)))
      rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact ⟨fun x y h => mul_right_cancel₀ hne (by simpa using h),
        fun y => ⟨y / (-1 / (ζ - Complex.I) ^ 2), by
          simpa using div_mul_cancel₀ y hne⟩⟩
  refine ⟨R, hR.mono (subset_univ _), fun t w => ?_, ?_⟩
  · by_cases hw : w ∈ q '' ball 0 (1 / 2)
    · obtain ⟨ζ, hζ, rfl⟩ := hw
      rw [hRq t ζ hζ, circleHeight_inv (hB _ (hΘ.mapsTo t hζ)), circleHeight_inv (hB ζ hζ), hkeep]
    · rw [hR.eq_of_notMem t hw]
  · have hpI : Tendsto p (𝓝 Complex.I) (𝓝 0) := by
      have h := (hpd Complex.I Complex.I_ne_zero).continuousAt.tendsto
      rwa [show p Complex.I = 0 by simp [hp]] at h
    rw [nhdsSet_singleton] at hΘf
    filter_upwards [hpI hΘf, hpI (hW.mem_nhds h0W), isOpen_ne.mem_nhds Complex.I_ne_zero]
      with w h1 h2 h3
    have h4 : Θ 1 (p w) = G (p w) := by
      rw [show Θ 1 (p w) = f (τ 1) (p w) from h1 1, hτ1]
      simp [hf]
    obtain ⟨h5, h6, -⟩ := hWs _ h2
    have h7 := hRq 1 (p w) h5
    rw [h4, hqp w h3] at h7
    rw [h7, hG]
    simp only
    rw [hqp w h3] at h6 ⊢
    exact hqp _ h6

/-- The differential of an inversion off its centre is bijective. -/
theorem bijective_fderiv_inversion {z₀ z : ℂ} (hz : z ≠ z₀) :
    Bijective (fderiv ℝ (inversion z₀) z) := by
  have hd : ∀ w, w ≠ z₀ → DifferentiableAt ℝ (inversion z₀) w := fun w hw =>
    ((PlaneCurve.contDiffOn_inversion z₀).contDiffAt
      (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
  have h : ∀ w, w ≠ z₀ → ∀ v,
      fderiv ℝ (inversion z₀) (inversion z₀ w) (fderiv ℝ (inversion z₀) w v) = v := fun w hw v => by
    have h1 := ((hd _ (PlaneCurve.inversion_ne hw)).hasFDerivAt).comp w (hd w hw).hasFDerivAt
    rw [(PlaneCurve.inversion_involutive z₀).comp_self] at h1
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique (hasFDerivAt_id w))
  refine ⟨fun v w e => by rw [← h z hz v, e, h z hz w], fun v => ?_⟩
  have h2 := h _ (PlaneCurve.inversion_ne hz) v
  rw [PlaneCurve.inversion_inversion hz] at h2
  exact ⟨_, h2⟩

/-- **A chart below a long curve.**  The lower half plane is carried onto the part of the plane
below the curve, off every connected set above it, and nothing moves far out. -/
theorem IsLongCurve.exists_lowerChart (h : IsLongCurve L) (hE : IsPreconnected E)
    (hd : Disjoint L E) (hray : ∀ y : ℝ, 1 ≤ y → (y : ℂ) * Complex.I ∈ E) :
    ∃ (Φ : ℂ → ℂ) (O : Set ℂ) (ρ : ℝ), IsOpen O ∧ {z | z.im ≤ 0} ⊆ O ∧ ContDiffOn ℝ ∞ Φ O ∧
      InjOn Φ O ∧ (∀ z ∈ O, Bijective (fderiv ℝ Φ z)) ∧ Φ '' {z | z.im = 0} = L ∧
      Disjoint (Φ '' {z | z.im ≤ 0}) E ∧ ∀ z, ρ < ‖z‖ → Φ z = z := by
  have hI : Complex.I ∈ E := by simpa using hray 1 le_rfl
  have hIL : Complex.I ∉ L := fun h => hd.le_bot ⟨h, hI⟩
  set σ := inversion Complex.I
  have hσσ : ∀ z, σ (σ z) = z := PlaneCurve.inversion_involutive _
  have hσ : ∀ z, z ≠ Complex.I → σ z ≠ Complex.I := fun z => PlaneCurve.inversion_ne
  have hσs : ∀ z, z ≠ Complex.I → SignType.sign (circleHeight (σ z)) = SignType.sign z.im :=
    fun z hz => (sign_circleHeight (hσ z hz)).trans (congrArg (fun w => SignType.sign w.im) (hσσ z))
  obtain ⟨γ, hγ, hγi, hγr⟩ := h.exists_jordanCurve hIL
  obtain ⟨b, Ω, hb, hΩ, hsub, hbi, hbd, hbin, hbon, hbI, hdet⟩ := exists_disc hγ hγi hγr
    (fun p hp => h.isCurveAt_closedCurve hp) (mem_insert _ _)
  set Γ := closedCurve L
  have hIΩ : Complex.I ∈ Ω := hsub (by simp [circleHeight])
  -- near the point at infinity the disc keeps the axis and its sides
  obtain ⟨r, hr, hsides⟩ := h.exists_ball_sides hE hd hray
  obtain ⟨r', hr', hon⟩ := h.exists_ball_closedCurve
  have hbt : Tendsto b (𝓝 Complex.I) (𝓝 Complex.I) := by
    have := hb.continuous.tendsto Complex.I
    rwa [hbI] at this
  have hside : ∀ᶠ w in 𝓝 Complex.I,
      SignType.sign (circleHeight (b w)) = SignType.sign (circleHeight w) := by
    filter_upwards [hΩ.mem_nhds hIΩ, hbt (ball_mem_nhds _ hr), hbt (ball_mem_nhds _ hr')]
      with w hw h1 h2
    have h3 := hsides _ h1
    have h4 : b w ∈ Γ ↔ circleHeight (b w) = 0 := hon _ h2
    have h5 : b w ∈ Jordan.inside Γ ↔ circleHeight w < 0 := by
      rw [← hbin]
      exact ⟨fun ⟨v, hv, e⟩ => hbi (hsub (mem_ofPred.2 (le_of_lt hv))) hw e ▸ hv,
        fun h => ⟨w, h, rfl⟩⟩
    have h6 : b w ∈ Γ ↔ circleHeight w = 0 := by
      rw [← hbon]
      exact ⟨fun ⟨v, hv, e⟩ => hbi (hsub (mem_ofPred.2 (le_of_eq hv))) hw e ▸ hv,
        fun h => ⟨w, h, rfl⟩⟩
    have h7 : ¬ (b w ∈ Jordan.inside Γ ∧ b w ∈ Jordan.outside Γ) := fun h =>
      (Jordan.disjoint_inside_outside _).le_bot h
    rcases lt_trichotomy (circleHeight w) 0 with h0 | h0 | h0
    · rw [sign_neg h0, sign_eq_neg_one_iff]
      have h8 := h5.2 h0
      refine lt_of_not_ge fun h9 => ?_
      rcases h9.eq_or_lt with h9 | h9
      exacts [h8.1 (h4.2 h9.symm), h7 ⟨h8, h3.2 h9⟩]
    · rw [h0, sign_zero, sign_eq_zero_iff]
      exact h4.1 (h6.2 h0)
    · rw [sign_pos h0, sign_eq_one_iff]
      refine lt_of_not_ge fun h9 => ?_
      rcases h9.eq_or_lt with h9 | h9
      exacts [h0.ne' (h6.1 (h4.2 h9)), h0.not_gt (h5.1 (h3.1 h9))]
  obtain ⟨R, hR, hRs, hRb⟩ := exists_supportedFamily_germ hb hbI hdet hside
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  have hR's : ∀ w, SignType.sign (circleHeight (R' 1 w)) = SignType.sign (circleHeight w) :=
    fun w => by rw [← hRs 1, (hinv 1 w).2]
  have hRI : R 1 Complex.I = Complex.I := hRb.self_of_nhds.trans hbI
  set b₁ : ℂ → ℂ := b ∘ R' 1
  have hb₁ : ContDiff ℝ ∞ b₁ := hb.comp (hR'.contDiff 1)
  have hR'I : ∀ w, R' 1 w = Complex.I → w = Complex.I := fun w hw => by
    rw [← (hinv 1 w).2, hw, hRI]
  set O : Set ℂ := {Complex.I}ᶜ ∩ σ ⁻¹' (R' 1 ⁻¹' Ω)
  have hO : IsOpen O := (PlaneCurve.continuousOn_inversion _).isOpen_inter_preimage
    isOpen_compl_singleton (hΩ.preimage (hR'.contDiff 1).continuous)
  have hne : ∀ z ∈ O, b₁ (σ z) ≠ Complex.I := fun z hz h =>
    hσ z hz.1 (hR'I _ (hbi hz.2 hIΩ (h.trans hbI.symm)))
  have hlow : ∀ z : ℂ, z.im ≤ 0 → z ∈ O := fun z hz => by
    have h1 : z ≠ Complex.I := by rintro rfl; norm_num at hz
    refine ⟨h1, hsub ?_⟩
    have h2 := (hR's (σ z)).trans (hσs z h1)
    rcases hz.lt_or_eq with h3 | h3
    · rw [sign_neg h3, sign_eq_neg_one_iff] at h2
      exact h2.le
    · rw [h3, sign_zero, sign_eq_zero_iff] at h2
      exact h2.le
  have hσd : ∀ z, z ≠ Complex.I → ContDiffAt ℝ ∞ σ z := fun z hz =>
    (PlaneCurve.contDiffOn_inversion _).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  have hnear : ∀ᶠ w in 𝓝 Complex.I, b₁ w = w := by
    have h1 : Tendsto (R' 1) (𝓝 Complex.I) (𝓝 Complex.I) := by
      have h2 := (hR'.contDiff 1).continuous.tendsto Complex.I
      rwa [show R' 1 Complex.I = Complex.I by
        conv_lhs => rw [← hRI]
        exact (hinv 1 _).1] at h2
    filter_upwards [h1 hRb] with w hw
    exact (show R 1 (R' 1 w) = b (R' 1 w) from hw).symm.trans (hinv 1 w).2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hΦL : ∀ z : ℂ, z.im = 0 → σ (b₁ (σ z)) ∈ L := fun z hz => by
    have hzO := hlow z hz.le
    rw [← mem_closedCurve_iff (hne z hzO)]
    have h2 := (hR's (σ z)).trans (hσs z hzO.1)
    rw [hz, sign_zero, sign_eq_zero_iff] at h2
    exact hbon.le ⟨_, h2, rfl⟩
  refine ⟨fun z => σ (b₁ (σ z)), O, ε⁻¹ + 1, hO, hlow, fun z hz => ?_, fun z hz w hw e => ?_,
    fun z hz => ?_, Subset.antisymm ?_ fun p hp => ?_, Set.disjoint_left.2 ?_, fun z hz => ?_⟩
  · exact ((hσd _ (hne z hz)).comp z (hb₁.contDiffAt.comp z (hσd z hz.1))).contDiffWithinAt
  · have h1 : b₁ (σ z) = b₁ (σ w) := (PlaneCurve.inversion_involutive _).injective e
    have h2 : R' 1 (σ z) = R' 1 (σ w) := hbi hz.2 hw.2 h1
    exact (PlaneCurve.inversion_involutive _).injective ((hR'.bijective 1).1 h2)
  · have h1 := ((hσd z hz.1).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hR'.contDiff 1).differentiable (by simp) (σ z)).hasFDerivAt
    have h3 := (hb.differentiable (by simp) (R' 1 (σ z))).hasFDerivAt
    have h4 := ((hσd _ (hne z hz)).differentiableAt (by simp)).hasFDerivAt
    show Bijective (fderiv ℝ (σ ∘ b ∘ R' 1 ∘ σ) z)
    rw [(h4.comp z (h3.comp z (h2.comp z h1))).fderiv]
    exact (bijective_fderiv_inversion (hne z hz)).comp ((hbd _ hz.2).comp
      ((hR'.bijective_fderiv 1 _).comp (bijective_fderiv_inversion hz.1)))
  · rintro _ ⟨z, hz, rfl⟩
    exact hΦL z hz
  · have hpI : p ≠ Complex.I := ne_of_mem_of_not_mem hp hIL
    have h1 : σ p ∈ Γ := Or.inr ⟨p, hp, rfl⟩
    rw [← hbon] at h1
    obtain ⟨w, hw, hwp⟩ := h1
    have h2 : R 1 w ≠ Complex.I := fun h3 => hσ p hpI (by
      rw [← hwp, ← hbI]
      congr 1
      exact (hR.bijective 1).1 (h3.trans hRI.symm))
    refine ⟨σ (R 1 w), ?_, ?_⟩
    · have h3 := sign_circleHeight h2
      rw [hRs, show circleHeight w = 0 from hw, sign_zero, eq_comm, sign_eq_zero_iff] at h3
      exact h3
    · show σ (b (R' 1 (σ (σ (R 1 w))))) = p
      rw [hσσ, (hinv 1 w).1, hwp, hσσ]
  · rintro _ ⟨z, hz, rfl⟩ hzE
    rcases (show z.im ≤ 0 from hz).lt_or_eq with h1 | h1
    · have hzO := hlow z hz
      have h2 := (hR's (σ z)).trans (hσs z hzO.1)
      rw [sign_neg h1, sign_eq_neg_one_iff] at h2
      have h3 : b₁ (σ z) ∈ Jordan.inside Γ := hbin.le ⟨_, h2, rfl⟩
      have h4 := h.inversion_mem_outside hE hd hI hzE (hσ _ (hne z hzO))
      rw [show inversion Complex.I (σ (b₁ (σ z))) = b₁ (σ z) from hσσ _] at h4
      exact (Jordan.disjoint_inside_outside _).le_bot ⟨h3, h4⟩
    · exact hd.le_bot ⟨hΦL z h1, hzE⟩
  · have hzI : z ≠ Complex.I := by
      rintro rfl
      rw [Complex.norm_I] at hz
      linarith [inv_pos.2 hε]
    have h1 : σ z ∈ ball Complex.I ε := by
      rw [mem_ball_iff_norm, PlaneCurve.norm_inversion_sub]
      refine inv_lt_of_inv_lt₀ hε ?_
      have := norm_sub_norm_le z Complex.I
      rw [Complex.norm_I] at this
      linarith
    show σ (b₁ (σ z)) = z
    rw [hball _ h1, hσσ]

/-- A long curve is pushed down to the graph of a deep function, off every connected set above. -/
theorem IsLongCurve.exists_push (h : IsLongCurve L) (hE : IsPreconnected E) (hEc : IsClosed E)
    (hd : Disjoint L E) (hray : ∀ y : ℝ, 1 ≤ y → (y : ℂ) * Complex.I ∈ E) :
    ∃ ρ : ℝ, ∀ P : ℝ → ℝ, ContDiff ℝ ∞ P → HasCompactSupport P → (∀ x, 0 ≤ P x) →
      (∀ x, |x| ≤ ρ → ρ < P x) → ∃ R : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily Eᶜ R ∧
        R 1 '' L = {z | z.im = -P z.re} := by
  obtain ⟨Φ, O, ρ, hO, hlow, hΦ, hΦi, hΦd, hΦL, hΦE, hΦρ⟩ := h.exists_lowerChart hE hd hray
  refine ⟨|ρ|, fun P hP hPc hP0 hPρ => ?_⟩
  set G : ℝ → ℂ → ℝ := fun t z => z.im + t * P z.re
  obtain ⟨B, hB⟩ := hPc.exists_bound_of_continuous hP.continuous
  set C : Set ℂ := Complex.equivRealProdCLM.symm '' (tsupport P ×ˢ Icc (-B) 0)
  have hC : IsCompact C := (hPc.isCompact.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous
  have hCmem : ∀ z : ℂ, z.re ∈ tsupport P → z.im ∈ Icc (-B) 0 → z ∈ C := fun z h1 h2 =>
    ⟨(z.re, z.im), ⟨h1, h2⟩, Complex.ext rfl rfl⟩
  have hClow : ∀ z ∈ C, z.im ≤ 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
    exact hy.2
  set W : Set ℂ := O ∩ Φ ⁻¹' Eᶜ
  have hW : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage hO hEc.isOpen_compl
  have hlowW : ∀ z : ℂ, z.im ≤ 0 → z ∈ W := fun z hz =>
    ⟨hlow hz, fun h => hΦE.le_bot ⟨⟨z, hz, rfl⟩, h⟩⟩
  have htr : ∀ t z, fderiv ℝ (G t) z Complex.I ≠ 0 := fun t z => by
    have h1 : HasFDerivAt P (fderiv ℝ P z.re) (Complex.reCLM z) :=
      (hP.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (G t) (Complex.imCLM + t • (fderiv ℝ P z.re).comp Complex.reCLM) z :=
      Complex.imCLM.hasFDerivAt.add ((h1.comp z Complex.reCLM.hasFDerivAt).const_mul t)
    rw [h2.fderiv]
    simp
  obtain ⟨Θ, hΘ, hΘG⟩ := Manifold.exists_isSupportedFamily_zeroSet (G := G)
    (by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
      exact h1.add (contDiff_fst.mul (hP.comp h2))) hW hC (fun z hz => hlowW z (hClow z hz))
    (fun t ht z hz => by
      by_cases h0 : P z.re = 0
      · refine Or.inr fun s => ?_
        simp only [G, h0, mul_zero, add_zero] at hz ⊢
        exact hz
      · refine Or.inl (hCmem z (subset_tsupport _ h0) ?_)
        have h1 : z.im = -(t * P z.re) := by
          simp only [G] at hz
          linarith
        have h2 := hB z.re
        rw [Real.norm_of_nonneg (hP0 _)] at h2
        rw [h1]
        exact ⟨by nlinarith [ht.1, ht.2, hP0 z.re], by
          have := mul_nonneg ht.1 (hP0 z.re)
          linarith⟩)
    (v := fun _ => Complex.I) contDiff_const fun t _ z _ _ => htr t z
  obtain ⟨R, hR, hRΦ⟩ := hΘ.exists_conj hW (hΦ.mono inter_subset_left)
    (hΦi.mono inter_subset_left) fun z hz => hΦd z hz.1
  refine ⟨R, hR.mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2), ?_⟩
  have hfar : ∀ z : ℂ, z.im = -P z.re → Φ z = z := fun z hz => hΦρ z (by
    refine (le_abs_self ρ).trans_lt ?_
    rcases le_or_gt |z.re| |ρ| with h1 | h1
    · refine (hPρ _ h1).trans_le ?_
      have := Complex.abs_im_le_norm z
      rwa [hz, abs_neg, abs_of_nonneg (hP0 _)] at this
    · exact h1.trans_le (Complex.abs_re_le_norm z))
  have h1 : ∀ z, (Θ 1 z).im = -P (Θ 1 z).re ↔ z.im = 0 := fun z => by
    have := hΘG 1 ⟨zero_le_one, le_rfl⟩ z
    simp only [G, one_mul, zero_mul, add_zero] at this
    rw [← this, eq_neg_iff_add_eq_zero]
  have h2 : ∀ z ∈ {z : ℂ | z.im = 0}, R 1 (Φ z) = Φ (Θ 1 z) := fun z hz =>
    hRΦ 1 z (hlowW z (le_of_eq hz))
  rw [← hΦL, image_image, image_congr h2]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h2 := (h1 z).2 hz
    show (Φ (Θ 1 z)).im = -P (Φ (Θ 1 z)).re
    rw [hfar _ h2]
    exact h2
  · intro hw
    obtain ⟨z, rfl⟩ := (hΘ.bijective 1).2 w
    exact ⟨z, (h1 z).1 hw, hfar _ hw⟩

/-- **Two long curves below the same connected set are isotopic** off this set, by an isotopy of
the plane with compact support. -/
theorem IsLongCurve.exists_supportedFamily {L' : Set ℂ} (h : IsLongCurve L) (h' : IsLongCurve L')
    (hE : IsPreconnected E) (hEc : IsClosed E) (hd : Disjoint L E) (hd' : Disjoint L' E)
    (hray : ∀ y : ℝ, 1 ≤ y → (y : ℂ) * Complex.I ∈ E) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily Eᶜ Θ ∧ Θ 1 '' L = L' := by
  obtain ⟨ρ, hρ⟩ := h.exists_push hE hEc hd hray
  obtain ⟨ρ', hρ'⟩ := h'.exists_push hE hEc hd' hray
  set r : ℝ := max (max ρ ρ') 0 + 1
  have hr : 0 < r := by positivity
  have hrρ : ρ < r ∧ ρ' < r := by
    have h1 := le_max_left (max ρ ρ') 0
    constructor <;> linarith [le_max_left ρ ρ', le_max_right ρ ρ']
  let χ : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hr, by linarith⟩
  have hχ : ∀ x, |x| ≤ r → r * χ x = r := fun x hx => by
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), mul_one]
  have hP : ContDiff ℝ ∞ fun x => r * χ x := contDiff_const.mul χ.contDiff
  have hPc : HasCompactSupport fun x => r * χ x := χ.hasCompactSupport.mul_left
  have hP0 : ∀ x, 0 ≤ r * χ x := fun x => mul_nonneg hr.le χ.nonneg
  obtain ⟨R, hR, hRL⟩ := hρ _ hP hPc hP0 fun x hx => by
    rw [hχ x (hx.trans hrρ.1.le)]
    exact hrρ.1
  obtain ⟨R', hR', hRL'⟩ := hρ' _ hP hPc hP0 fun x hx => by
    rw [hχ x (hx.trans hrρ.2.le)]
    exact hrρ.2
  obtain ⟨S, hS, hinv⟩ := hR'.exists_inverse
  refine ⟨fun t z => S t (R t z), hS.comp hR, ?_⟩
  rw [← image_image (S 1) (R 1), hRL, ← hRL', image_image]
  simp only [hinv, image_id']

end FurtherProofs.BorderedSlides

end
