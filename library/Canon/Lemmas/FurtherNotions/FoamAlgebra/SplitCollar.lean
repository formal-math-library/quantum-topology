/-
The segments of a split diagram as a chart of the ball.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.SideChart
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Lasagna.Twist.Base.SphereShift

/-!
# The collar of a split diagram

The surface of a split diagram consists of segments which continue the radii of its two balls as
far as the outer sphere.  All such segments that end off the hyperplane `x₀ = 0` make a chart of
the ball.  Charts of this kind are carried by maps of the ball that keep the norm and by families
of maps of space.

## Main definition and results

* `FurtherNotions.FoamAlgebra.coneRay`: the segments over one ball.
* `FurtherNotions.FoamAlgebra.splitRay_eq`: they are the segments of split diagrams.
* `FurtherNotions.FoamAlgebra.isCollarChart_coneRay`: the chart.
* `FurtherNotions.FoamAlgebra.isCollarChart_carried`: charts carried by maps.
-/

open Set Function Filter Metric Knot Lasagna FurtherTheory.TreeChart
open scoped ContDiff Topology Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- The differentials of maps with smooth inverses are bijective. -/
private theorem bijective_fderiv_of_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hgf : LeftInverse g f) (hfg : RightInverse g f) (x : E) :
    Bijective (fderiv ℝ f x) := by
  let Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg
      contMDiff_toFun := contMDiff_iff_contDiff.2 hf
      contMDiff_invFun := contMDiff_iff_contDiff.2 hg }
  have h := (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have e : ⇑(Φ.mfderivToContinuousLinearEquiv (by simp) x) = fderiv ℝ f x := by
    rw [← mfderiv_eq_fderiv]
    rfl
  exact e ▸ h

/-- **Charts carried by maps.**  A family of maps of space moves the levels of the chart and a map
that keeps the norm moves its values. -/
theorem isCollarChart_carried {Q Q' : Set R3} {U U' : Set (R3 × ℝ)} {Φ : R3 × ℝ → R4}
    (h : IsCollarChart Q' U' Φ) (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    {F F' : ℝ → R3 → R3} (hF : ContDiff ℝ ∞ (uncurry F)) (hF' : ContDiff ℝ ∞ (uncurry F'))
    (hinv : ∀ t x, F' t (F t x) = x ∧ F t (F' t x) = x)
    (hUF : ∀ q ∈ U, (F q.2 q.1, q.2) ∈ U') (hQF : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (F t) Q Q')
    {ψ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4} (hψ : ∀ x, ‖ψ x‖ = ‖x‖) :
    IsCollarChart Q U fun q => ψ (Φ (F q.2 q.1, q.2)) := by
  let T : R3 × ℝ → R3 × ℝ := fun q => (F q.2 q.1, q.2)
  have hsw : ContDiff ℝ ∞ fun q : R3 × ℝ => (q.2, q.1) := contDiff_snd.prodMk contDiff_fst
  have hT : ContDiff ℝ ∞ T := (hF.comp hsw).prodMk contDiff_snd
  have hTb : ∀ q, Bijective (fderiv ℝ T q) :=
    bijective_fderiv_of_inverse hT (g := fun q => (F' q.2 q.1, q.2))
      ((hF'.comp hsw).prodMk contDiff_snd) (fun q => Prod.ext (hinv _ _).1 rfl)
      fun q => Prod.ext (hinv _ _).2 rfl
  have hψs : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψb : ∀ y, Bijective (fderiv ℝ ψ y) :=
    bijective_fderiv_of_inverse hψs (contMDiff_iff_contDiff.1 ψ.symm.contMDiff)
      ψ.symm_apply_apply ψ.apply_symm_apply
  have hmem : ∀ q ∈ Q ×ˢ Icc (0 : ℝ) 1, T q ∈ Q' ×ˢ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨hQF _ hq.2 hq.1, hq.2⟩
  refine ⟨hQ, hU, hQU, hψs.comp_contDiffOn (h.contDiffOn.comp hT.contDiffOn hUF),
    fun q hq q' hq' e => ?_, fun q hq => ?_, fun x hx => ?_, fun x hx t ht => ?_⟩
  · have e' := h.injOn (hmem q hq) (hmem q' hq') (ψ.injective e)
    have h2 : q.2 = q'.2 := (Prod.ext_iff.1 e').2
    have h1 : F q.2 q.1 = F q'.2 q'.1 := (Prod.ext_iff.1 e').1
    refine Prod.ext ?_ h2
    rw [← (hinv q.2 q.1).1, h1, h2, (hinv q'.2 q'.1).1]
  · have hd : HasFDerivAt (fun q => ψ (Φ (F q.2 q.1, q.2)))
        ((fderiv ℝ ψ (Φ (T q))).comp ((fderiv ℝ Φ (T q)).comp (fderiv ℝ T q))) q :=
      (hψs.differentiable (by simp) _).hasFDerivAt.comp q
        ((h.differentiableAt (hUF q (hQU hq))).hasFDerivAt.comp q
          (hT.differentiable (by simp) q).hasFDerivAt)
    rw [hd.fderiv]
    exact (hψb _).comp ((h.bijective _ (hmem q hq)).comp (hTb q))
  · rw [hψ]
    exact h.norm_top _ (hUF _ hx)
  · rw [hψ]
    exact h.norm_lt _ (hQF t ⟨ht.1, ht.2.le⟩ hx) t ht

/-- The segments that continue the radii of the ball of radius `1/4` about `c` as far as the unit
sphere, by their end points in coordinates of space. -/
def coneRay (c : R4) (q : R3 × ℝ) : R4 :=
  c + ((1 - q.2) / (4 * ‖(stereoInv q.1 : R4) - c‖) + q.2) • ((stereoInv q.1 : R4) - c)

variable {c : R4}

/-- The centre is far from the sphere. -/
private theorem half_le_norm (hc : ‖c‖ = 1 / 2) (x : R3) : 1 / 2 ≤ ‖(stereoInv x : R4) - c‖ := by
  have h := norm_sub_norm_le (stereoInv x : R4) c
  rw [norm_eq_of_mem_sphere, hc] at h
  linarith

/-- The relative height on a segment. -/
private def height (c : R4) (q : R3 × ℝ) : ℝ :=
  (1 - q.2) / (4 * ‖(stereoInv q.1 : R4) - c‖) + q.2

private theorem contDiff_height (hc : ‖c‖ = 1 / 2) : ContDiff ℝ ∞ (height c) := by
  have h0 : ∀ q : R3 × ℝ, (stereoInv q.1 : R4) - c ≠ 0 := fun q h => by
    have := half_le_norm hc q.1
    rw [h, norm_zero] at this
    linarith
  have h1 : ContDiff ℝ ∞ fun q : R3 × ℝ => (stereoInv q.1 : R4) - c :=
    (contDiff_coe_stereoInv.comp contDiff_fst).sub contDiff_const
  exact ((contDiff_const.sub contDiff_snd).div (contDiff_const.mul (h1.norm ℝ h0))
    fun q => mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (h0 q))).add contDiff_snd

/-- The relative height is affine in the height. -/
private theorem height_eq (c : R4) (q : R3 × ℝ) :
    height c q = 1 - (1 - q.2) * (1 - 1 / (4 * ‖(stereoInv q.1 : R4) - c‖)) := by
  rw [height]
  ring

private theorem slope_mem (hc : ‖c‖ = 1 / 2) (x : R3) :
    1 - 1 / (4 * ‖(stereoInv x : R4) - c‖) ∈ Ico (1 / 2 : ℝ) 1 := by
  have h := half_le_norm hc x
  have h1 : 1 / (4 * ‖(stereoInv x : R4) - c‖) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 < 1 / (4 * ‖(stereoInv x : R4) - c‖) := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem height_pos (hc : ‖c‖ = 1 / 2) {q : R3 × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    0 < height c q := by
  have h := slope_mem hc q.1
  rw [height_eq]
  nlinarith [h.1, h.2, hq.1, hq.2]

private theorem height_lt_one (hc : ‖c‖ = 1 / 2) {q : R3 × ℝ} (hq : q.2 < 1) :
    height c q < 1 := by
  have h := slope_mem hc q.1
  rw [height_eq]
  nlinarith [h.1]

/-- Points of the unit sphere on one ray from `c` are equal. -/
private theorem eq_of_smul_eq (hc : ‖c‖ = 1 / 2) {x y : R3} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s • ((stereoInv x : R4) - c) = t • ((stereoInv y : R4) - c)) : x = y := by
  obtain ⟨g, -, hg⟩ := exists_centreShift (c := c) (by rw [hc]; norm_num)
  have key : ∀ (v : R4) (s : ℝ), 0 < s → ‖s • v‖⁻¹ • (s • v) = ‖v‖⁻¹ • v := fun v s hs => by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  refine stereoInv_injective (g.injective (Subtype.ext ((hg _).trans (.trans ?_ (hg _).symm))))
  rw [← key _ s hs, h, key _ t ht]

private theorem injOn_coneRay (hc : ‖c‖ = 1 / 2) : InjOn (coneRay c) (univ ×ˢ Icc 0 1) :=
  fun q hq q' hq' h => by
    have h' : height c q • ((stereoInv q.1 : R4) - c) = height c q' • ((stereoInv q'.1 : R4) - c) :=
      add_left_cancel h
    have h1 : q.1 = q'.1 := eq_of_smul_eq hc (height_pos hc hq.2) (height_pos hc hq'.2) h'
    have h0 : (stereoInv q'.1 : R4) - c ≠ 0 := fun e => by
      have := half_le_norm hc q'.1
      rw [e, norm_zero] at this
      linarith
    rw [h1] at h'
    have h2 := smul_left_injective ℝ h0 h'
    simp only [height_eq, h1] at h2
    have := (slope_mem hc q'.1).1
    refine Prod.ext h1 ?_
    nlinarith

private theorem bijective_fderiv_coneRay (hc : ‖c‖ = 1 / 2) (q : R3 × ℝ)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) : Bijective (fderiv ℝ (coneRay c) q) := by
  have hh := ((contDiff_height hc).differentiable (by simp) q).hasFDerivAt
  have hu : HasFDerivAt (fun q : R3 × ℝ => (stereoInv q.1 : R4) - c)
      ((fderiv ℝ (fun x : R3 => (stereoInv x : R4)) q.1).comp (ContinuousLinearMap.fst ℝ R3 ℝ)) q :=
    ((contDiff_coe_stereoInv.differentiable (by simp) q.1).hasFDerivAt.comp q
      hasFDerivAt_fst).sub_const c
  have hd : HasFDerivAt (coneRay c) _ q := (hh.smul hu).const_add c
  have hinj : Injective (fderiv ℝ (coneRay c) q) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hd.fderiv] at hw
    have hw : height c q • fderiv ℝ (fun x : R3 => (stereoInv x : R4)) q.1 w.1 +
      fderiv ℝ (height c) q w • ((stereoInv q.1 : R4) - c) = 0 := hw
    have h1 := congrArg (fun v => ⟪(stereoInv q.1 : R4), v⟫_ℝ) hw
    simp only [inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, inner_stereoInv_fderiv, inner_zero_right] at h1
    have h2 := real_inner_le_norm (stereoInv q.1 : R4) c
    rw [norm_eq_of_mem_sphere, hc] at h2
    have h3 : fderiv ℝ (height c) q w = 0 := by
      have : fderiv ℝ (height c) q w * (1 - ⟪(stereoInv q.1 : R4), c⟫_ℝ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [h3, zero_smul, add_zero] at hw
    have h4 : w.1 = 0 := fderiv_coe_stereoInv_injective q.1
      (((smul_eq_zero.1 hw).resolve_left (height_pos hc hq).ne').trans (map_zero _).symm)
    have h5 : HasDerivAt (fun t => height c (q.1, t)) (fderiv ℝ (height c) q ((0 : R3), (1 : ℝ)))
        q.2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t => (q.1, t)) q.2 hh
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h6 : HasDerivAt (fun t => height c (q.1, t))
        (1 - 1 / (4 * ‖(stereoInv q.1 : R4) - c‖)) q.2 := by
      simp only [height_eq]
      simpa using (((hasDerivAt_id q.2).const_sub 1).mul_const
        (1 - 1 / (4 * ‖(stereoInv q.1 : R4) - c‖))).const_sub 1
    have h7 : w = w.2 • ((0 : R3), (1 : ℝ)) := Prod.ext (by simp [h4]) (by simp)
    rw [h7, map_smul, h5.unique h6, smul_eq_mul] at h3
    exact Prod.ext h4 ((mul_eq_zero.1 h3).resolve_right (by linarith [(slope_mem hc q.1).1]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (coneRay c) q : R3 × ℝ →ₗ[ℝ] R4)) (by simp)).1 hinj⟩

theorem coneRay_one (c : R4) (x : R3) : coneRay c (x, 1) = stereoInv x := by
  simp [coneRay]

private theorem norm_coneRay_lt (hc : ‖c‖ = 1 / 2) (x : R3) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖coneRay c (x, t)‖ < 1 := by
  have h1 := height_pos hc (q := (x, t)) ⟨ht.1, ht.2.le⟩
  have h2 := height_lt_one hc (q := (x, t)) ht.2
  have e : coneRay c (x, t) = (1 - height c (x, t)) • c + height c (x, t) • (stereoInv x : R4) := by
    show c + height c (x, t) • ((stereoInv x : R4) - c) = _
    module
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, hc, Real.norm_of_nonneg h1.le,
    Real.norm_of_nonneg (sub_nonneg.2 h2.le)]
  linarith

private theorem contDiff_coneRay (hc : ‖c‖ = 1 / 2) : ContDiff ℝ ∞ (coneRay c) :=
  contDiff_const.add ((contDiff_height hc).smul
    ((contDiff_coe_stereoInv.comp contDiff_fst).sub contDiff_const))

/-- The segment of a split diagram that ends in a given point of the sphere. -/
theorem splitRay_eq {b : Bool} {z : R3} {p : R4}
    (h : ‖(stereoInv z : R4) - splitCentre b‖⁻¹ • ((stereoInv z : R4) - splitCentre b) = p) :
    splitRay b p = {y | ∃ t ∈ Icc (0 : ℝ) 1, y = coneRay (splitCentre b) (z, t)} := by
  have hc := norm_splitCentre b
  have hr := half_le_norm hc z
  set c := splitCentre b
  set r := ‖(stereoInv z : R4) - c‖ with hrdef
  have hr0 : r ≠ 0 := by linarith
  have hu : (stereoInv z : R4) - c = r • p := by rw [← h, smul_inv_smul₀ hr0]
  have hz : (stereoInv z : R4) = c + r • p := by rw [← hu, add_sub_cancel]
  have hray : ∀ t, coneRay c (z, t) = c + ((1 - t) / 4 + t * r) • p := fun t => by
    show c + ((1 - t) / (4 * r) + t) • ((stereoInv z : R4) - c) = _
    rw [hu, smul_smul]
    congr 2
    field_simp
  ext y
  constructor
  · rintro ⟨hy, s, hs, rfl⟩
    have hsr : s ≤ r := by
      by_contra hlt
      rw [not_le] at hlt
      have hs0 : 0 < s := by linarith
      have e : (stereoInv z : R4) = (1 - r / s) • c + (r / s) • (c + s • p) := by
        rw [hz, smul_add, smul_smul, div_mul_cancel₀ _ hs0.ne']
        module
      have h1 := congrArg norm e
      rw [norm_eq_of_mem_sphere] at h1
      have h2 := norm_add_le ((1 - r / s) • c) ((r / s) • (c + s • p))
      have h3 : r / s < 1 := (div_lt_one hs0).2 hlt
      have h4 : 0 < r / s := by positivity
      rw [← h1, norm_smul, norm_smul, hc, Real.norm_of_nonneg h4.le,
        Real.norm_of_nonneg (sub_nonneg.2 h3.le)] at h2
      nlinarith
    have h1 : 0 < r - 1 / 4 := by linarith
    refine ⟨(s - 1 / 4) / (r - 1 / 4), ⟨div_nonneg (by linarith) h1.le,
      (div_le_one h1).2 (by linarith)⟩, ?_⟩
    rw [hray]
    congr 2
    linear_combination -div_mul_cancel₀ (s - 1 / 4) h1.ne'
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, (1 - t) / 4 + t * r, by nlinarith [ht.1], hray t⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [coneRay_one, norm_eq_of_mem_sphere]
    · exact (norm_coneRay_lt hc z ⟨ht.1, h1⟩).le

/-- **The segments of a split diagram make a chart of the ball.** -/
theorem isCollarChart_coneRay {Q : Set R3} (hQ : IsCompact Q) (hQ0 : ∀ x ∈ Q, x 0 ≠ 0) :
    IsCollarChart Q {q | q.1 0 ≠ 0} fun q => coneRay (splitCentre (side q.1)) q :=
  isCollarChart_of_sides hQ hQ0 (fun b => contDiff_coneRay (norm_splitCentre b))
    (fun b => injOn_coneRay (norm_splitCentre b))
    (fun b => bijective_fderiv_coneRay (norm_splitCentre b)) (fun _ => coneRay_one _)
    (fun b x t ht => norm_coneRay_lt (norm_splitCentre b) x ht) fun q hq hq' => by
      have h1 := height_pos (norm_splitCentre (side q.1)) hq'
      have h2 : height (splitCentre (side q.1)) q ≤ 1 := by
        rcases hq'.2.eq_or_lt with h | h
        · rw [height_eq, h]
          simp
        · exact (height_lt_one (norm_splitCentre _) h).le
      have h3 := inSplitHemisphere_stereoInv hq
      have e : coneRay (splitCentre (side q.1)) q = (1 - height (splitCentre (side q.1)) q) •
          splitCentre (side q.1) + height (splitCentre (side q.1)) q • (stereoInv q.1 : R4) := by
        show _ + height _ q • ((stereoInv q.1 : R4) - _) = _
        module
      rw [InSplitHemisphere] at h3 ⊢
      rw [e, inner_add_right, inner_smul_right, inner_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h2) real_inner_self_nonneg)
        (mul_pos h1 h3)

end FurtherNotions.FoamAlgebra

end
