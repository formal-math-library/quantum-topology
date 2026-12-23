/-
The level of a slab surface as an oriented three-manifold and the surface at its end.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.LevineTristram.LevelOrientation
import Canon.Lemmas.LevineTristram.LevelTube
import Canon.Lemmas.LevineTristram.SlabHeight
import Canon.Lemmas.LevineTristram.SpaceTime

/-!
# The level and its end

Let `w` be the level function of a slab surface and `D = Knot.slabHeight`.  The level
`{im w = 0, re w < 0}` is oriented, and for small `c > 0` the end `Knot.endLevel w c`, the zero
set of `w + c exp D`, is a compact oriented surface in it.

## Main results

* `Knot.exists_isOrientation_level`: the level is oriented.
* `Knot.exists_isOrientation_endLevel`: so is the end.
* `Knot.isCompact_slabRegion`: the level is compact away from the end.
-/

open Set Filter Topology AlgebraicTopology Module
open scoped ContDiff

noncomputable section

namespace Knot

/-- The dimension of space and height. -/
theorem finrank_slabSpace : finrank ℝ SpaceTime = 4 := by simp

/-- Near the zeros the differential is surjective. -/
theorem exists_pos_surjective_small {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hsurj : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → ‖w p‖ ≤ η →
      Function.Surjective (fderiv ℝ w p) := by
  obtain ⟨R, hR⟩ := hfar
  let Z : Set SpaceTime := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (0 : ℝ) 1) ∩
    {p | ¬Function.Surjective (fderiv ℝ w p)}
  have hZ : IsCompact Z := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    ((isOpen_surjective_toComplex.preimage (hw.continuous_fderiv (by simp))).isClosed_compl)
  have hout : ∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → ¬Function.Surjective (fderiv ℝ w p) →
      ‖w p‖ < 1 → p ∈ Z := fun p hp hns hlt => by
    refine ⟨⟨mem_closedBall_zero_iff.2 (le_of_not_ge fun h => ?_), hp⟩, hns⟩
    rw [hR p.1 p.2 h, norm_one] at hlt
    exact lt_irrefl _ hlt
  rcases Z.eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, fun p hp hn => not_not.1 fun hns =>
      Set.eq_empty_iff_forall_notMem.1 h p (hout p hp hns (by linarith))⟩
  obtain ⟨q, hq, hmin⟩ := hZ.exists_isMinOn h (hw.continuous.norm.continuousOn)
  have hq0 : 0 < ‖w q‖ := norm_pos_iff.2 fun h0 => hq.2 (hsurj q h0)
  refine ⟨min (1 / 2) (‖w q‖ / 2), by positivity, fun p hp hn => not_not.1 fun hns => ?_⟩
  have h1 : ‖w q‖ ≤ ‖w p‖ := hmin (hout p hp hns (by linarith [min_le_left (1 / 2) (‖w q‖ / 2)]))
  linarith [min_le_right (1 / 2) (‖w q‖ / 2)]

/-- The end of the level at `c`. -/
def endLevel (w : SpaceTime → ℂ) (c : ℝ) : Set SpaceTime :=
  {p | w p + ((c * Real.exp (slabHeight p.2) : ℝ) : ℂ) = 0}

/-- The equations of the end. -/
theorem mem_endLevel {w : SpaceTime → ℂ} {c : ℝ} {p : SpaceTime} :
    p ∈ endLevel w c ↔ (w p).im = 0 ∧ (w p).re = -(c * Real.exp (slabHeight p.2)) := by
  simp [endLevel, Complex.ext_iff, Complex.exp_ofReal_re, add_eq_zero_iff_eq_neg, and_comm]

/-- The end lies in the level. -/
theorem endLevel_subset {w : SpaceTime → ℂ} {c : ℝ} (hc : 0 < c) :
    endLevel w c ⊆ {p | (w p).im = 0 ∧ (w p).re < 0} := fun p hp => by
  obtain ⟨h1, h2⟩ := mem_endLevel.1 hp
  exact ⟨h1, h2 ▸ neg_neg_of_pos (mul_pos hc (Real.exp_pos _))⟩

/-- The part of the level where `-re w` is at least `a exp D` is compact. -/
theorem isCompact_slabRegion {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1) {a : ℝ} (ha : 0 < a) :
    IsCompact {p : SpaceTime | (w p).im = 0 ∧ (w p).re + a * Real.exp (slabHeight p.2) ≤ 0} := by
  obtain ⟨R, hR⟩ := hfar
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + endGrowthInv (max (B / a) 0) := ⟨_, rfl⟩
  have hcont : Continuous fun p : SpaceTime => (w p).re + a * Real.exp (slabHeight p.2) :=
    (Complex.continuous_re.comp hw.continuous).add (continuous_const.mul
      (Real.continuous_exp.comp (contDiff_slabHeight.continuous.comp continuous_snd)))
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).prod
    (isCompact_Icc (a := -T) (b := T))).of_isClosed_subset
    ((isClosed_eq (Complex.continuous_im.comp hw.continuous) continuous_const).inter
      (isClosed_le hcont continuous_const)) ?_
  rintro ⟨x, t⟩ ⟨-, (h2 : (w (x, t)).re + a * Real.exp (slabHeight t) ≤ 0)⟩
  have hpos : 0 < a * Real.exp (slabHeight t) := mul_pos ha (Real.exp_pos _)
  have hx : ‖x‖ ≤ R := le_of_not_ge fun h => by
    rw [hR x t h, Complex.one_re] at h2
    linarith
  refine ⟨mem_closedBall_zero_iff.2 hx, abs_le.1 (hT ▸ abs_le_of_slabHeight_le ?_)⟩
  have hb : |(w (x, t)).re| ≤ B := by
    rw [← eq_slabClamp hlo hhi x t]
    exact (Complex.abs_re_le_norm _).trans (hB _ ⟨mem_closedBall_zero_iff.2 hx, slabClamp_mem t⟩)
  rw [le_div_iff₀ ha]
  have h3 := Real.add_one_le_exp (slabHeight t)
  nlinarith [abs_le.1 hb, slabHeight_nonneg t]

/-- The end is compact. -/
theorem isCompact_endLevel {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1) {c : ℝ} (hc : 0 < c) :
    IsCompact (endLevel w c) := by
  refine (isCompact_slabRegion hw hlo hhi hfar hc).of_isClosed_subset ?_ fun p hp => ?_
  · exact isClosed_eq (hw.continuous.add (Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (contDiff_slabHeight.continuous.comp continuous_snd)))))
      continuous_const
  · obtain ⟨h1, h2⟩ := mem_endLevel.1 hp
    exact ⟨h1, by rw [h2]; simp⟩

/-- A complex number with non-zero imaginary part and a real one span the plane. -/
theorem surjective_of_apply_im_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V →ₗ[ℝ] ℂ} {u v : V} {a : ℝ} (ha : a ≠ 0) (hu : L u = a) (hv : (L v).im ≠ 0) :
    Function.Surjective L := fun z => by
  refine ⟨(z.im / (L v).im) • v + ((z.re - z.im / (L v).im * (L v).re) / a) • u, ?_⟩
  rw [map_add, map_smul, map_smul, hu]
  refine Complex.ext ?_ ?_ <;> simp [ha, hv]

/-- The end is a regular level. -/
theorem isSubmersiveLevelSet_endLevel {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hreg : ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hsmall : ∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → ‖w p‖ ≤ c →
      Function.Surjective (fderiv ℝ w p)) :
    Manifold.IsSubmersiveLevelSet (endLevel w c)
      fun p => w p + ((c * Real.exp (slabHeight p.2) : ℝ) : ℂ) := by
  have hD := contDiff_slabHeight.differentiable (by simp)
  refine ⟨fun p => Iff.rfl, hw.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_slabHeight.comp contDiff_snd).exp)), fun p hp => ?_⟩
  have h := (hw.differentiable (by simp) p).hasFDerivAt.add (Complex.ofRealCLM.hasFDerivAt.comp p
    ((((hD p.2).hasDerivAt.exp).const_mul c).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))))
  obtain ⟨h1, h2⟩ := mem_endLevel.1 hp
  rw [show fderiv ℝ (fun p : SpaceTime => w p + ((c * Real.exp (slabHeight p.2) : ℝ) : ℂ)) p = _
    from h.fderiv]
  by_cases hin : p.2 ∈ Icc (0 : ℝ) 1
  · have h0 : deriv slabHeight p.2 = 0 := by
      have hmin : IsLocalMin slabHeight p.2 :=
        Eventually.of_forall fun s => slabHeight_of_mem hin ▸ slabHeight_nonneg s
      exact hmin.deriv_eq_zero
    intro z
    obtain ⟨v, hv⟩ := hsmall p hin (by
      rw [show w p = ((-c : ℝ) : ℂ) from Complex.ext (by simp [h2, slabHeight_of_mem hin]) h1,
        Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos hc]) z
    exact ⟨v, by simp [h0, hv]⟩
  · have hne := hreg p h1 (h2 ▸ neg_nonpos.2 (mul_pos hc (Real.exp_pos _)).le)
    obtain ⟨v, hv⟩ : ∃ v, (fderiv ℝ w p v).im ≠ 0 := by
      by_contra! hall
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      rw [show (fun q => (w q).im) = Complex.imCLM ∘ w from rfl,
        (Complex.imCLM.hasFDerivAt.comp p (hw.differentiable (by simp) p).hasFDerivAt).fderiv]
      exact hall v
    have hout : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
      by_contra! h
      exact hin ⟨h.1.le, h.2.le⟩
    have hvert := fderiv_vertical_eq_zero hw hlo hhi hout
    exact surjective_of_apply_im_ne_zero (u := ((0, 1) : SpaceTime)) (v := v)
      (a := c * (Real.exp (slabHeight p.2) * deriv slabHeight p.2))
      (mul_ne_zero hc.ne' (mul_ne_zero (Real.exp_ne_zero _) (deriv_slabHeight_ne_zero hin)))
      (by simp [hvert]) (by simpa using hv)

/-- The end is oriented. -/
theorem exists_isOrientation_endLevel {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hreg : ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hsmall : ∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → ‖w p‖ ≤ c →
      Function.Surjective (fderiv ℝ w p)) :
    ∃ O : singularChain (endLevel w c) 2 → endLevel w c → Prop, IsOrientation O :=
  (isSubmersiveLevelSet_endLevel hw hlo hhi hreg hc hsmall).exists_isOrientation finrank_slabSpace
    two_ne_zero

/-- The level is oriented. -/
theorem exists_isOrientation_level {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hreg : ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0) :
    ∃ O : singularChain {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0} 3 →
      {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0} → Prop, IsOrientation O := by
  obtain ⟨G, hG⟩ : ∃ G : SpaceTime × ℝ → ℂ, G = fun q =>
      ((Real.exp q.2 * (w q.1).re + 1 : ℝ) : ℂ) + ((w q.1).im : ℂ) * Complex.I := ⟨_, rfl⟩
  have hwd := hw.differentiable (by simp)
  have hzero : ∀ q, G q = 0 ↔ Real.exp q.2 * (w q.1).re = -1 ∧ (w q.1).im = 0 := fun q => by
    simp [hG, Complex.ext_iff, Complex.exp_ofReal_re, add_eq_zero_iff_eq_neg]
  have hZ : Manifold.IsSubmersiveLevelSet {q | G q = 0} G := by
    refine ⟨fun q => Iff.rfl, ?_, fun q (hq : G q = 0) => ?_⟩
    · rw [hG]
      exact (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.exp.mul (Complex.reCLM.contDiff.comp
        (hw.comp contDiff_fst))).add contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp
          (Complex.imCLM.contDiff.comp (hw.comp contDiff_fst))).mul contDiff_const)
    obtain ⟨hq1, hq2⟩ := (hzero q).1 hq
    have hlt : (w q.1).re < 0 := by nlinarith [Real.exp_pos q.2]
    have hw' := (hwd q.1).hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    have hre := Complex.reCLM.hasFDerivAt.comp q hw'
    have him := Complex.imCLM.hasFDerivAt.comp q hw'
    have h := (Complex.ofRealCLM.hasFDerivAt.comp q
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).exp.mul hre).add_const 1)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp q him).mul_const Complex.I)
    rw [show G = _ from hG]
    rw [show fderiv ℝ (fun q : SpaceTime × ℝ => ((Real.exp q.2 * (w q.1).re + 1 : ℝ) : ℂ) +
      ((w q.1).im : ℂ) * Complex.I) q = _ from h.fderiv]
    obtain ⟨v, hv⟩ : ∃ v, (fderiv ℝ w q.1 v).im ≠ 0 := by
      by_contra! hall
      refine hreg q.1 hq2 hlt.le (ContinuousLinearMap.ext fun v => ?_)
      rw [show (fun q => (w q).im) = Complex.imCLM ∘ w from rfl,
        (Complex.imCLM.hasFDerivAt.comp q.1 (hwd q.1).hasFDerivAt).fderiv]
      exact hall v
    exact surjective_of_apply_im_ne_zero (u := ((0, 1) : SpaceTime × ℝ)) (v := (v, 0))
      (a := Real.exp q.2 * (w q.1).re) (mul_ne_zero (Real.exp_ne_zero _) hlt.ne)
      (by simp [mul_comm]) (by simpa using hv)
  obtain ⟨O, hO⟩ := hZ.exists_isOrientation (n := 3)
    (by rw [finrank_prod, finrank_slabSpace, finrank_self]) (by norm_num)
  let M : Set SpaceTime := {p | (w p).im = 0 ∧ (w p).re < 0}
  have hcont : Continuous fun p : M => (w p).re :=
    Complex.continuous_re.comp (hw.continuous.comp continuous_subtype_val)
  let e : M ≃ₜ {q | G q = 0} :=
    { toFun := fun p => ⟨(p, -Real.log (-(w p).re)), (hzero _).2 ⟨by
        show Real.exp (-Real.log (-(w p).re)) * (w p).re = -1
        rw [Real.exp_neg, Real.exp_log (neg_pos.2 p.2.2)]
        field_simp [p.2.2.ne], p.2.1⟩⟩
      invFun := fun q => ⟨q.1.1, ((hzero _).1 q.2).2, by
        nlinarith [Real.exp_pos q.1.2, ((hzero _).1 q.2).1]⟩
      left_inv := fun p => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by
        show -Real.log (-(w q.1.1).re) = q.1.2
        have h1 := ((hzero _).1 q.2).1
        rw [show -(w q.1.1).re = Real.exp (-q.1.2) by
          rw [Real.exp_neg]; field_simp; linarith, Real.log_exp, neg_neg]))
      continuous_toFun := (continuous_subtype_val.prodMk ((hcont.neg.log fun p =>
        (neg_pos.2 p.2.2).ne').neg)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨_, IsOrientation.pullback (p := ⟨e, e.continuous⟩) e.isLocalHomeomorph hO⟩

end Knot

end
