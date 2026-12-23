import Canon.Lemmas.SharedLemmasB.Proofs.LinkingMatrices
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.Knot.TubeTwist
import Canon.Models.FramedUnlinkSigned

/-!
# The tube of the unknot with framing one

The official `FramedLink.positiveUnknot` is a closed tube around the round circle of the plane.
It is part of a tubular neighbourhood `Published2.Links.FramedUnknot.positiveTube` of the official
`Knot.unknot`, whose parallel has linking number one with the circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.Links.FramedUnknot

/-- A smooth increasing function that is the identity to the right of `-1` and greater than `-3`
everywhere. -/
def profile (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 2) * x + (1 - Real.smoothTransition (x + 2)) * (Real.exp x - 3)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have hs : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (x + 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact (hs.mul contDiff_id).add ((contDiff_const.sub hs).mul (Real.contDiff_exp.sub contDiff_const))

/-- The profile is the identity to the right of `-1`. -/
theorem profile_of_le {x : ℝ} (h : -1 ≤ x) : profile x = x := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The profile is greater than `-3`. -/
theorem neg_three_lt_profile (x : ℝ) : -3 < profile x := by
  have h0 := Real.smoothTransition.nonneg (x + 2)
  have h1 := Real.smoothTransition.le_one (x + 2)
  have he := Real.exp_pos x
  rcases le_or_gt x (-2) with h | h
  · rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · rw [profile]
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ x + 2), mul_nonneg (sub_nonneg.2 h1) he.le]

/-- The derivative of the profile is positive. -/
theorem deriv_profile_pos (x : ℝ) : 0 < deriv profile x := by
  have hτ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (x + 2)) (x + 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hs : HasDerivAt (fun x : ℝ => Real.smoothTransition (x + 2))
      (deriv Real.smoothTransition (x + 2)) x := hτ.comp_add_const x 2
  have h : HasDerivAt profile (deriv Real.smoothTransition (x + 2) * x +
      Real.smoothTransition (x + 2) * 1 + (-deriv Real.smoothTransition (x + 2) * (Real.exp x - 3) +
        (1 - Real.smoothTransition (x + 2)) * Real.exp x)) x :=
    (hs.mul (hasDerivAt_id x)).add ((hs.const_sub 1).mul ((Real.hasDerivAt_exp x).sub_const 3))
  rw [h.deriv]
  have h0 := Real.smoothTransition.nonneg (x + 2)
  have h1 := Real.smoothTransition.le_one (x + 2)
  have hm : 0 ≤ deriv Real.smoothTransition (x + 2) := Real.smoothTransition.monotone.deriv_nonneg
  have he := Real.exp_pos x
  have key : 0 ≤ deriv Real.smoothTransition (x + 2) * (x - Real.exp x + 3) := by
    rcases le_or_gt x (-2) with hx | hx
    · have : deriv Real.smoothTransition (x + 2) = 0 := IsLocalMin.deriv_eq_zero
        (Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
          exact Real.smoothTransition.nonneg y)
      rw [this, zero_mul]
    rcases le_or_gt (-1) x with hx' | hx'
    · have : deriv Real.smoothTransition (x + 2) = 0 := IsLocalMax.deriv_eq_zero
        (Filter.Eventually.of_forall fun y => by
          rw [Real.smoothTransition.one_of_one_le (x := x + 2) (by linarith)]
          exact Real.smoothTransition.le_one y)
      rw [this, zero_mul]
    · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact mul_nonneg hm (by linarith)
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) he.le]

/-- The profile is injective. -/
theorem profile_injective : Function.Injective profile :=
  (strictMono_of_deriv_pos deriv_profile_pos).injective

/-- A tube whose discs are mapped into themselves by a smooth injective map `e` of the plane with
injective differential that fixes zero. -/
def discMap {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (e : ℂ → ℂ) (he : ContDiff ℝ ∞ e)
    (hi : Function.Injective e) (hd : ∀ w, Function.Injective (fderiv ℝ e w)) (h0 : e 0 = 0) :
    Knot.Tube L where
  toFun i p := T i (p.1, e p.2)
  contMDiff' i := by
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, e q.2) :=
      contDiff_fst.prodMk (he.comp contDiff_snd)
    have h := (T.contMDiff_self i).comp hg.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hp : HasFDerivAt (fun q : ℝ × ℂ => (q.1, e q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ e p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk
        (((he.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun q : ℝ × ℂ => (q.1, e q.2)) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, e p.2)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, e q.2)) p) :=
      mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
        hp.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hp.fderiv] at hc
    intro v v' hv
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun q : ℝ × ℂ => (q.1, e q.2)) p v =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun q : ℝ × ℂ => (q.1, e q.2)) p v' := hv
    rw [hc] at h2
    have h3 : ((v.1, fderiv ℝ e p.2 v.2) : ℝ × ℂ) = (v'.1, fderiv ℝ e p.2 v'.2) :=
      T.mfderiv_self_injective i _ h2
    exact Prod.ext (congrArg Prod.fst h3 :) (hd _ (congrArg Prod.snd h3))
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, hk⟩ := T.injective h
    exact ⟨hij, hi hw, hk⟩
  core' i t := by rw [h0, T.core]

/-- The map of the plane that turns the exponential tube of the circle into a tube of the shape of
the official positive unknot. -/
def discCoord (v : ℂ) : ℂ := ⟨Real.log (1 + profile v.re / 4), v.im / 4⟩

/-- The distance from the axis is positive. -/
theorem radius_pos (x : ℝ) : 0 < 1 + profile x / 4 := by
  linarith [neg_three_lt_profile x]

/-- The map of the plane is smooth. -/
theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord := by
  have h : discCoord = fun v => Complex.equivRealProdCLM.symm
      (Real.log (1 + profile v.re / 4), v.im / 4) := rfl
  rw [h]
  refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · exact ContDiff.log (contDiff_const.add
      ((contDiff_profile.comp Complex.reCLM.contDiff).div_const 4)) fun v => (radius_pos _).ne'
  · exact Complex.imCLM.contDiff.div_const 4

/-- The map of the plane is injective. -/
theorem discCoord_injective : Function.Injective discCoord := fun v v' h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have h1 := Real.log_injOn_pos (radius_pos v.re) (radius_pos v'.re) hre
  exact Complex.ext (profile_injective (by linarith)) (by simpa [discCoord] using him)

/-- The differential of the map of the plane is injective. -/
theorem fderiv_discCoord_injective (v : ℂ) : Function.Injective (fderiv ℝ discCoord v) := by
  have h1 : HasFDerivAt (fun v : ℂ => Real.log (1 + profile v.re / 4))
      ((deriv profile v.re / 4 / (1 + profile v.re / 4)) • Complex.reCLM) v := by
    have h := (((contDiff_profile.differentiable (by simp) v.re).hasDerivAt.div_const 4).const_add
      1).log (radius_pos v.re).ne'
    exact h.comp_hasFDerivAt v Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun v : ℂ => v.im / 4) ((4 : ℝ)⁻¹ • Complex.imCLM) v := by
    have h := Complex.imCLM.hasFDerivAt (x := v) |>.const_smul (4 : ℝ)⁻¹
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp [div_eq_inv_mul])
  have h : HasFDerivAt discCoord _ v :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt).comp v (h1.prodMk h2)
  rw [h.fderiv, injective_iff_map_eq_zero]
  intro u hu
  have h3 := (Complex.equivRealProdCLM.symm.map_eq_zero_iff).1 hu
  have hre : deriv profile v.re / 4 / (1 + profile v.re / 4) * u.re = 0 := congrArg Prod.fst h3
  have him : (4 : ℝ)⁻¹ * u.im = 0 := congrArg Prod.snd h3
  refine Complex.ext ((mul_eq_zero.1 hre).resolve_left ?_) ((mul_eq_zero.1 him).resolve_left ?_)
  · exact (div_pos (div_pos (deriv_profile_pos _) four_pos) (radius_pos _)).ne'
  · norm_num

/-- The map of the plane fixes zero. -/
theorem discCoord_zero : discCoord 0 = 0 := by
  have h : profile (0 : ℂ).re = 0 := profile_of_le (by norm_num)
  refine Complex.ext ?_ (zero_div 4)
  show Real.log (1 + profile (0 : ℂ).re / 4) = 0
  rw [h, zero_div, add_zero, Real.log_one]

/-- A tubular neighbourhood of the round circle whose discs turn once, against the direction of the
circle. -/
def positiveTube : Knot.Tube Knot.unknot :=
  (discMap FoamCat.KirbyColour.HandledUnknot.unknotTube discCoord contDiff_discCoord
    discCoord_injective fderiv_discCoord_injective discCoord_zero).twist fun _ => -1

/-- Near the circle the turning tube is affine in the disc coordinate. -/
theorem positiveTube_apply (t a b : ℝ) (h : -1 ≤ a * Real.cos t + b * Real.sin t) :
    positiveTube 0 (t, ⟨a, b⟩) =
      !₂[(1 + (Real.cos t * a + Real.sin t * b) / 4) * Real.cos t,
        (1 + (Real.cos t * a + Real.sin t * b) / 4) * Real.sin t,
        (Real.cos t * b - Real.sin t * a) / 4] := by
  have hv : Complex.exp (((-1 : ℤ) : ℂ) * t * Complex.I) * ⟨a, b⟩ =
      ⟨Real.cos t * a + Real.sin t * b, Real.cos t * b - Real.sin t * a⟩ := by
    have he : Complex.exp (((-1 : ℤ) : ℂ) * t * Complex.I) = ⟨Real.cos t, -Real.sin t⟩ := by
      rw [show ((-1 : ℤ) : ℂ) * t = ((-t : ℝ) : ℂ) by push_cast; ring]
      refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [he]
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  show FoamCat.KirbyColour.HandledUnknot.unknotTube 0
    (t, discCoord (Complex.exp (((-1 : ℤ) : ℂ) * t * Complex.I) * ⟨a, b⟩)) = _
  rw [hv, FoamCat.KirbyColour.HandledUnknot.unknotTube_apply, discCoord]
  simp only
  rw [Real.exp_log (radius_pos _), profile_of_le (by linarith)]

/-- **The framed link that the turning tube cuts out is the official positive unknot.** -/
theorem tubeFramedLink_positiveTube (x : Circle × unitInterval × unitInterval) :
    (SharedLemmasB.tubeFramedLink positiveTube).toFun (0 : Fin 1) x =
      FramedLink.positiveUnknot.toFun () x := by
  obtain ⟨z, s, u⟩ := x
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  have hs := s.2
  have hu := u.2
  have ha : |(s : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb : |(u : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have key : -1 ≤ ((s : ℝ) - 1 / 2) * Real.cos t + ((u : ℝ) - 1 / 2) * Real.sin t := by
    have h1 : |((s : ℝ) - 1 / 2) * Real.cos t| ≤ 1 / 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul ha (Real.abs_cos_le_one t) (abs_nonneg _) (by norm_num)
    have h2 : |((u : ℝ) - 1 / 2) * Real.sin t| ≤ 1 / 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hb (Real.abs_sin_le_one t) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  show Knot.coords3 (SharedLemmasB.tubeMap positiveTube (0, Circle.exp t,
    ⟨(s : ℝ) - 1 / 2, (u : ℝ) - 1 / 2⟩)) = _
  rw [SharedLemmasB.tubeMap_exp, positiveTube_apply t _ _ key, Knot.coords3_apply]
  simp [FramedLink.positiveUnknot, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The official positive unknot has framing number one. -/
theorem isFramingNumber_positiveUnknot (k : FramedLink.positiveUnknot.ι) :
    FramedLink.positiveUnknot.IsFramingNumber k 1 := by
  refine FramedUnlink.isFramingNumber_of_band
    (FramedUnlink.shiftBand SlabUnknotModel.slabBand !₂[0, 0, -(1 / 2)])
    (FramedUnlink.isSelfLinkingNumber_shiftBand _ SlabUnknotModel.isSelfLinkingNumber_slabBand)
    fun z s => ?_
  have h := SlabUnknotModel.bandMap_eq_toFun z s
  simp only [Prod.ext_iff, SlabUnknotModel.liftedUnknot, ContinuousMap.coe_mk, Prod.fst_add,
    Prod.snd_add] at h
  obtain ⟨h0, h1, h2⟩ := h
  simp [Prod.ext_iff, FramedLink.ribbonMap, FramedUnlink.shiftBand, SlabUnknotModel.slabBand,
    h0, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- The parallel of the turning tube has linking number one with the circle. -/
theorem linkingNumber_positiveTube : (positiveTube.corePair 0).linkingNumber 0 1 = 1 := by
  obtain ⟨b, hb, h⟩ := isFramingNumber_positiveUnknot ()
  refine (SharedLemmasB.eq_linkingNumber_of_isFramingNumber positiveTube (k := 0) ⟨b, hb, ?_⟩).symm
  rw [h]
  exact congrArg range (funext fun p => (tubeFramedLink_positiveTube _).symm)

end Published2.Links.FramedUnknot
