/-
Arcs of the half plane made vertical at their ends.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.CellMap
import Canon.Lemmas.FurtherTheory.CurveFloer.UpperArc
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Vertical ends

An arc of the closed half plane crosses the axis at its ends.  Diffeomorphisms of the plane that
fix the axis and keep the two half planes carry vertical segments at the ends onto the arc.

## Main results

* `FurtherTheory.CurveFloer.IsUpperArc.exists_vertical`.
-/

open Complex Set Filter FloerAnalysis.CPT
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

variable {u : ℝ → ℂ} {s t : ℝ}

/-- A diffeomorphism that fixes the axis carries the vertical line at a crossing of a curve onto
the curve. -/
theorem exists_straightenEnd (hu : ContDiff ℝ ∞ u) (h0 : (u s).im = 0)
    (hd : (deriv u s).im ≠ 0) {N : Set ℂ} (hN : IsOpen N) (hsN : u s ∈ N) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily N Θ ∧ (∀ r z, z.im = 0 → Θ r z = z) ∧
      (∀ r z, SignType.sign (Θ r z).im = SignType.sign z.im) ∧
      ∀ᶠ z in 𝓝 (u s), Θ 1 z = u (s + z.im / (deriv u s).im) + (z.re - (u s).re : ℝ) := by
  set κ := (deriv u s).im with hκ
  set E : ℂ → ℂ := fun z => u (s + z.im / κ) + (z.re - (u s).re : ℝ) with hE
  have hin : ContDiff ℝ ∞ fun z : ℂ => s + z.im / κ :=
    contDiff_const.add (imCLM.contDiff.div_const κ)
  have hEs : ContDiff ℝ ∞ E :=
    (hu.comp hin).add (ofRealCLM.contDiff.comp (reCLM.contDiff.sub contDiff_const))
  have hreal : ((u s).re : ℂ) = u s := Complex.ext (by simp) (by simp [h0])
  have hfix : ∀ z : ℂ, z.im = 0 → E z = z := fun z hz => by
    simp only [hE, hz, zero_div, add_zero, ofReal_sub, hreal, add_sub_cancel]
    exact Complex.ext (by simp) (by simp [hz])
  have hEd : HasFDerivAt E ((κ⁻¹ • imCLM).smulRight (deriv u s) + ofRealCLM.comp reCLM) (u s) := by
    have h1 : HasFDerivAt (fun z : ℂ => s + z.im / κ) (κ⁻¹ • imCLM) (u s) := by
      refine (((imCLM.hasFDerivAt (x := u s)).mul_const κ⁻¹).const_add s).congr_fderiv ?_
      rfl
    have h2 : HasDerivAt u (deriv u s) (s + (u s).im / κ) := by
      rw [h0, zero_div, add_zero]
      exact (hu.differentiable (by simp) s).hasDerivAt
    refine ((h2.hasFDerivAt.comp (u s) h1).add (ofRealCLM.hasFDerivAt.comp (u s)
      ((reCLM.hasFDerivAt (x := u s)).sub_const (u s).re))).congr_fderiv ?_
    ext z
    simp [mul_assoc]
  -- the sign of the height
  have hsign : ∀ᶠ z in 𝓝 (u s), SignType.sign (E z).im = SignType.sign z.im := by
    have h1 : HasDerivAt (fun y : ℝ => (u (s + y / κ)).im) 1 0 := by
      have h2 : HasDerivAt (fun y : ℝ => s + y / κ) κ⁻¹ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const κ).const_add s
      have h3 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hu.differentiable (by simp) s).hasDerivAt).scomp_of_eq (0 : ℝ) h2 (by simp))
      refine h3.congr_deriv ?_
      simp [← hκ, hd]
    have h2 := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y : ℝ => (u (s + y / κ)).im)
      (x₀ := 0) (by rw [h1.deriv]; exact one_pos) (by simp [h0])
    have h3 : Tendsto (fun z : ℂ => z.im) (𝓝 (u s)) (𝓝 0) := by
      have := continuous_im.tendsto (u s)
      rwa [h0] at this
    filter_upwards [h3.eventually h2] with z hz
    rw [sub_zero] at hz
    rw [← hz]
    simp [hE]
  obtain ⟨W, hW, hWo, hsW⟩ := _root_.eventually_nhds_iff.1 hsign
  set f : ℝ → ℂ → ℂ := fun r z => z + r • (E z - z) with hf
  have hfs : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ W) :=
    (contDiff_snd.add (contDiff_fst.smul ((hEs.comp contDiff_snd).sub contDiff_snd))).contDiffOn
  have hfd : ∀ r, fderiv ℝ (f r) (u s) = ContinuousLinearMap.id ℝ ℂ + r •
      ((κ⁻¹ • imCLM).smulRight (deriv u s) + ofRealCLM.comp reCLM - ContinuousLinearMap.id ℝ ℂ) :=
    fun r => ((hasFDerivAt_id (u s)).add ((hEd.sub (hasFDerivAt_id (u s))).const_smul r)).fderiv
  obtain ⟨Θ, τ, hΘ, hkeep, -, hax, -, -, hτ, -, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_fixing isCompact_singleton hWo
      (singleton_subset_iff.2 hsW) hfs (fun y _ => by simp [hf]) hN isOpen_empty (by simp)
      (fun r _ => injOn_singleton _ _)
      (fun r hr y hy => by
        rw [mem_singleton_iff.1 hy, hfd]
        refine bijective_of_planeDet_ne_zero ?_
        simp [planeDet, ← hκ, hd])
      (fun r _ y hy => .inl (by rw [mem_singleton_iff.1 hy]; simpa [hf, hfix (u s) h0] using hsN))
      (A₀ := {z | z.im = 0}) (isClosed_eq continuous_im continuous_const)
      (fun r _ y hy => by simp [hf, hfix y hy.1]) (fun r _ y hy _ => mem_singleton_iff.1 hy ▸ h0)
  refine ⟨Θ, hΘ, fun r z hz => hax r z hz, fun r z => ?_, ?_⟩
  · have := hkeep imCLM 0 I (by simp) (by simp [imCLM_norm]) (fun r hr y hy => ?_) r z
    · simpa using this
    have h1 := hW y hy
    have h2 : (f r y).im = (1 - r) * y.im + r * (E y).im := by
      simp only [hf, add_im, smul_im, sub_im, smul_eq_mul]
      ring
    have hr0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
    rw [imCLM_apply, imCLM_apply, h2]
    rcases lt_trichotomy y.im 0 with h3 | h3 | h3
    · rw [sign_neg h3, sign_eq_neg_one_iff] at h1
      exact iff_of_false (ne_of_lt (convex_Iio (0 : ℝ) h3 h1 hr0 hr.1 (by ring))) h3.ne
    · rw [h3, sign_zero, sign_eq_zero_iff] at h1
      simp [h3, h1]
    · rw [sign_pos h3, sign_eq_one_iff] at h1
      exact iff_of_false (ne_of_gt (convex_Ioi (0 : ℝ) h3 h1 hr0 hr.1 (by ring))) h3.ne'
  · rw [nhdsSet_singleton] at hnear
    filter_upwards [hnear] with y hy
    rw [hy 1, hτ]
    simp [hf, hE]

namespace IsUpperArc

/-- A diffeomorphism that fixes the axis carries a vertical segment onto the start of an arc. -/
theorem exists_verticalStart (hu : IsUpperArc u s t) {N : Set ℂ} (hN : IsOpen N) (hsN : u s ∈ N) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily N Θ ∧ (∀ r z, z.im = 0 → Θ r z = z) ∧
      (∀ r z, SignType.sign (Θ r z).im = SignType.sign z.im) ∧
      ∀ᶠ z in 𝓝 (u s), 0 ≤ z.im → (Θ 1 z ∈ u '' uIcc s t ↔ z.re = (u s).re) := by
  obtain ⟨Θ, hΘ, hax, hsign, hnear⟩ :=
    exists_straightenEnd hu.contDiff hu.start_im hu.start_transverse hN hsN
  refine ⟨Θ, hΘ, hax, hsign, ?_⟩
  set κ := (deriv u s).im with hκ
  have hκ0 : κ ≠ 0 := hu.start_transverse
  -- the vertical line, by the times of the arc
  set L : ℝ → ℂ := fun τ => ((u s).re : ℂ) + (κ * (τ - s) : ℝ) * I with hL
  have hLs : L s = u s := Complex.ext (by simp [hL]) (by simp [hL, hu.start_im])
  have hLc : Continuous L := by fun_prop
  have hΘL : ∀ᶠ τ in 𝓝 s, Θ 1 (L τ) = u τ := by
    have h1 : Tendsto L (𝓝 s) (𝓝 (u s)) := hLs ▸ hLc.tendsto s
    filter_upwards [h1.eventually hnear] with τ hτ
    rw [hτ]
    have h2 : (L τ).im = κ * (τ - s) := by simp [hL]
    have h3 : (L τ).re = (u s).re := by simp [hL]
    rw [h2, h3, sub_self, ofReal_zero, add_zero, mul_div_cancel_left₀ _ hκ0, add_sub_cancel]
  -- times after the start have positive height on the line
  have hpos : ∀ᶠ τ in 𝓝 s, τ ∈ uIcc s t ↔ 0 ≤ κ * (τ - s) := by
    have h1 : ∀ᶠ τ in 𝓝 s, SignType.sign (u τ).im = SignType.sign (κ * (τ - s)) := by
      filter_upwards [hΘL] with τ hτ
      rw [← hτ, hsign]
      simp [hL]
    rcases hu.ne.lt_or_gt with hst | hst
    · obtain ⟨τ, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hst)).exists
      rw [sign_pos (hu.im_pos τ (uIoo_of_lt hst ▸ h3)), eq_comm, sign_eq_one_iff] at h2
      have hκp : 0 < κ := pos_of_mul_pos_left h2 (sub_pos.2 h3.1).le
      filter_upwards [Iio_mem_nhds hst] with τ hτ
      rw [uIcc_of_lt hst, mul_nonneg_iff_of_pos_left hκp, sub_nonneg]
      exact ⟨fun h => h.1, fun h => ⟨h, (mem_Iio.1 hτ).le⟩⟩
    · obtain ⟨τ, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hst)).exists
      rw [sign_pos (hu.im_pos τ (uIoo_of_gt hst ▸ h3)), eq_comm, sign_eq_one_iff] at h2
      have hκn : κ < 0 := neg_of_mul_pos_left h2 (sub_neg.2 h3.2).le
      filter_upwards [Ioi_mem_nhds hst] with τ hτ
      rw [uIcc_of_gt hst, ← neg_mul_neg, mul_nonneg_iff_of_pos_left (neg_pos.2 hκn), neg_sub,
        sub_nonneg]
      exact ⟨fun h => h.2, fun h => ⟨(mem_Ioi.1 hτ).le, h⟩⟩
  obtain ⟨T, hT, hTo, hsT⟩ := _root_.eventually_nhds_iff.1 (hΘL.and hpos)
  have hcl : IsClosed (u '' (uIcc s t \ T)) :=
    ((isCompact_uIcc.diff hTo).image hu.contDiff.continuous).isClosed
  have h1 : ∀ᶠ z in 𝓝 (u s), Θ 1 z ∉ u '' (uIcc s t \ T) := by
    refine (hΘ.contDiff 1).continuous.continuousAt.eventually (hcl.isOpen_compl.mem_nhds ?_)
    rw [hax 1 _ hu.start_im]
    rintro ⟨τ, hτ, he⟩
    exact hτ.2 (hu.injOn hτ.1 left_mem_uIcc he ▸ hsT)
  have h2 : ∀ᶠ z in 𝓝 (u s), s + z.im / κ ∈ T := by
    have : Tendsto (fun z : ℂ => s + z.im / κ) (𝓝 (u s)) (𝓝 s) :=
      (by fun_prop : Continuous fun z : ℂ => s + z.im / κ).tendsto' _ _ (by simp [hu.start_im])
    exact this.eventually (hTo.mem_nhds hsT)
  filter_upwards [h1, h2] with z hz1 hz2 hz0
  constructor
  · rintro ⟨τ, hτ, he⟩
    have hτT : τ ∈ T := by_contra fun h => hz1 ⟨τ, ⟨hτ, h⟩, he⟩
    rw [← (hΘ.bijective 1).1 ((hT τ hτT).1.trans he)]
    simp [hL]
  · intro hre
    have hLz : L (s + z.im / κ) = z := by
      refine Complex.ext (by simp [hL, hre]) ?_
      simp only [hL, add_sub_cancel_left, mul_div_cancel₀ _ hκ0]
      simp
    have h3 := hT _ hz2
    rw [hLz, add_sub_cancel_left, mul_div_cancel₀ _ hκ0] at h3
    exact ⟨_, h3.2.2 hz0, h3.1.symm⟩

/-- **Vertical ends.**  A diffeomorphism that fixes the axis and keeps the half planes carries
vertical segments at both ends onto the arc. -/
theorem exists_vertical (hu : IsUpperArc u s t) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧ (∀ r z, z.im = 0 → Θ r z = z) ∧
      (∀ r z, SignType.sign (Θ r z).im = SignType.sign z.im) ∧
      (∀ᶠ z in 𝓝 (u s), 0 ≤ z.im → (Θ 1 z ∈ u '' uIcc s t ↔ z.re = (u s).re)) ∧
      ∀ᶠ z in 𝓝 (u t), 0 ≤ z.im → (Θ 1 z ∈ u '' uIcc s t ↔ z.re = (u t).re) := by
  obtain ⟨N, N', hN, hN', hsN, htN', hNN⟩ := t2_separation hu.apply_ne
  obtain ⟨Θ, hΘ, h1, h2, h3⟩ := hu.exists_verticalStart hN hsN
  obtain ⟨Θ', hΘ', h1', h2', h3'⟩ := hu.symm.exists_verticalStart hN' htN'
  rw [uIcc_comm] at h3'
  refine ⟨fun r z => Θ r (Θ' r z), (hΘ.mono (subset_univ _)).comp (hΘ'.mono (subset_univ _)),
    fun r z hz => (congrArg (Θ r) (h1' r z hz)).trans (h1 r z hz),
    fun r z => (h2 r _).trans (h2' r z), ?_, ?_⟩
  · filter_upwards [h3, hN.mem_nhds hsN] with z hz hzN
    rwa [hΘ'.eq_of_notMem 1 (disjoint_left.1 hNN hzN)]
  · filter_upwards [h3', hN'.mem_nhds htN'] with z hz hzN
    rwa [hΘ.eq_of_notMem 1 (disjoint_right.1 hNN ((hΘ'.mem_iff 1 z).2 hzN))]

end IsUpperArc

end FurtherTheory.CurveFloer
