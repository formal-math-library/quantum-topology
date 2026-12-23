/-
Space-time as the closed four-ball less a point of its boundary.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.GlTwo.Coned.Coordinates
import Canon.Lemmas.Lasagna.Pole.Rotation
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.TopManifold.Inversion

/-!
# The model of space-time in the ball

The inversion about the pole, after the mirror of space, carries the lower half of space-time to
the closed unit ball less the pole.  With the time pressed flat at `0` it becomes a smooth map of
all of space-time which is constant in time above `0`, where it is the inverse stereographic
projection of the mirror image, and a diffeomorphism onto the open ball below.

## Main definitions and results

* `Lasagna.GlTwo.pressTime`, `Lasagna.GlTwo.lowerToBall`, `Lasagna.GlTwo.spaceToBall`: the maps.
* `Lasagna.GlTwo.spaceToBall_of_nonneg`: above `0` it is the stereographic projection.
* `Lasagna.GlTwo.exists_dist_spaceToBall_lt`: far away it is near the pole.
* `Lasagna.GlTwo.ballToSpace`: the inverse on the open ball.
* `Lasagna.GlTwo.bijective_fderiv_spaceToBall`: below `0` it is a local diffeomorphism.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The time pressed flat at `0`: below `0` an increasing function, `0` above. -/
def pressTime (t : ℝ) : ℝ := t * expNegInvGlue (-t)

theorem pressTime_of_nonneg {t : ℝ} (ht : 0 ≤ t) : pressTime t = 0 := by
  simp [pressTime, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 ht)]

theorem pressTime_neg {t : ℝ} (ht : t < 0) : pressTime t < 0 :=
  mul_neg_of_neg_of_pos ht (expNegInvGlue.pos_of_pos (neg_pos.2 ht))

theorem pressTime_nonpos (t : ℝ) : pressTime t ≤ 0 :=
  (lt_or_ge t 0).elim (fun h => (pressTime_neg h).le) fun h => (pressTime_of_nonneg h).le

theorem contDiff_pressTime : ContDiff ℝ ∞ pressTime :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp contDiff_neg)

theorem exists_hasDerivAt_pressTime {t : ℝ} (ht : t < 0) :
    ∃ c > 0, HasDerivAt pressTime c t := by
  refine ⟨Real.exp t⁻¹ * (1 - t⁻¹), mul_pos (Real.exp_pos _) (by linarith [inv_lt_zero.2 ht]), ?_⟩
  have hev : pressTime =ᶠ[𝓝 t] fun s => s * Real.exp s⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [pressTime, expNegInvGlue, if_neg (by linarith [show s < 0 from hs]), inv_neg, neg_neg]
  refine (((hasDerivAt_id' t).mul (hasDerivAt_inv ht.ne).exp).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  ring

theorem strictMonoOn_pressTime : StrictMonoOn pressTime (Iio 0) :=
  strictMonoOn_of_deriv_pos (convex_Iio 0) contDiff_pressTime.continuous.continuousOn fun t ht => by
    rw [interior_Iio] at ht
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pressTime ht
    rwa [hd.deriv]

/-- Below `-1` the pressed time is at most a fixed multiple of the time. -/
theorem pressTime_le {t : ℝ} (ht : t ≤ -1) : pressTime t ≤ t * Real.exp (-1) := by
  refine mul_le_mul_of_nonpos_left ?_ (by linarith)
  rw [expNegInvGlue, if_neg (by linarith), inv_neg, neg_neg]
  refine Real.exp_le_exp.2 ?_
  rw [le_inv_of_neg (by norm_num) (by linarith)]
  simpa using ht

theorem exists_pressTime_eq {s : ℝ} (hs : s < 0) : ∃ t < 0, pressTime t = s := by
  set a := min (-1) (s / Real.exp (-1))
  have ha : pressTime a ≤ s := (pressTime_le (min_le_left _ _)).trans <|
    (le_div_iff₀ (Real.exp_pos _)).1 (min_le_right _ _)
  have ha0 : a ≤ 0 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc ha0 contDiff_pressTime.continuous.continuousOn
    ⟨ha, (pressTime_of_nonneg le_rfl).symm ▸ hs.le⟩
  exact ⟨t, ht.2.lt_of_ne fun h => hs.ne (by rw [← e, h, pressTime_of_nonneg le_rfl]), e⟩

/-- The lower half of space-time into the ball: the mirror, then the inversion about the pole. -/
def lowerToBall (z : R3 × ℝ) : E4 :=
  TopManifold.inversion (-(Pole.pole : E4)) (spaceTime.symm (Knot.mirrorMap z.1, z.2))

/-- Its inverse. -/
def ballToLower (y : E4) : R3 × ℝ :=
  (Knot.mirrorMap.symm (spaceTime (TopManifold.inversion (-(Pole.pole : E4)) y)).1,
    (spaceTime (TopManifold.inversion (-(Pole.pole : E4)) y)).2)

theorem spaceTime_symm_apply (z : R3 × ℝ) : spaceTime.symm z = !₂[z.1 0, z.1 1, z.1 2, z.2] := rfl

theorem norm_mirrorMap (x : R3) : ‖Knot.mirrorMap x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_three,
    Knot.norm_sq_eq_sum_three, Knot.mirrorMap_apply]
  simp

theorem norm_spaceTime_symm_sub_pole_sq (z : R3 × ℝ) :
    ‖spaceTime.symm z - Pole.pole‖ ^ 2 = ‖z.1‖ ^ 2 + (z.2 - 1) ^ 2 := by
  rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_three, spaceTime_symm_apply]
  simp [Pole.pole]

theorem spaceTime_symm_ne_pole {z : R3 × ℝ} (hz : z.2 < 1) :
    spaceTime.symm z ≠ (Pole.pole : E4) := fun h => by
  have h' := norm_spaceTime_symm_sub_pole_sq z
  rw [h, sub_self, norm_zero] at h'
  nlinarith [sq_nonneg ‖z.1‖]

theorem contDiffOn_inversion (p : E4) :
    ContDiffOn ℝ ∞ (TopManifold.inversion p) {x | x ≠ -p} := by
  unfold TopManifold.inversion
  intro x hx
  exact (contDiffAt_const.add ((contDiffAt_const.div ((contDiffAt_id.add contDiffAt_const).norm_sq ℝ)
    (pow_ne_zero 2 (TopManifold.norm_add_ne_zero_of_ne_neg hx))).smul
      (contDiffAt_id.add contDiffAt_const))).contDiffWithinAt

theorem contDiffOn_lowerToBall : ContDiffOn ℝ ∞ lowerToBall {z | z.2 < 1} :=
  (contDiffOn_inversion _).comp
    (spaceTime.symm.contDiff.comp ((Knot.mirrorMap.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).contDiffOn fun z hz => by
      rw [mem_ofPred_eq, neg_neg]
      exact spaceTime_symm_ne_pole hz

theorem contDiffOn_ballToLower : ContDiffOn ℝ ∞ ballToLower {y | y ≠ (Pole.pole : E4)} := by
  have h : ContDiffOn ℝ ∞
      (fun y => spaceTime (TopManifold.inversion (-(Pole.pole : E4)) y))
      {y | y ≠ (Pole.pole : E4)} :=
    spaceTime.contDiff.comp_contDiffOn
      ((contDiffOn_inversion _).mono fun y hy => by simpa using hy)
  exact (Knot.mirrorMap.symm.contDiff.comp_contDiffOn h.fst).prodMk h.snd

theorem ballToLower_lowerToBall {z : R3 × ℝ} (hz : z.2 < 1) :
    ballToLower (lowerToBall z) = z := by
  simp only [ballToLower, lowerToBall]
  rw [TopManifold.inversion_inversion (by rw [neg_neg]; exact spaceTime_symm_ne_pole hz)]
  simp

theorem lowerToBall_ne_pole {z : R3 × ℝ} (hz : z.2 < 1) : lowerToBall z ≠ (Pole.pole : E4) := by
  have h := TopManifold.inversion_ne (p := -(Pole.pole : E4))
    (x := spaceTime.symm (Knot.mirrorMap z.1, z.2))
    (by rw [neg_neg]; exact spaceTime_symm_ne_pole hz)
  rwa [neg_neg] at h

theorem lowerToBall_ballToLower {y : E4} (hy : y ≠ Pole.pole) :
    lowerToBall (ballToLower y) = y := by
  simp only [ballToLower, lowerToBall, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta]
  exact TopManifold.inversion_inversion (by rwa [neg_neg])

/-- The defect from the sphere in terms of the height. -/
theorem norm_lowerToBall_sq {z : R3 × ℝ} (hz : z.2 < 1) :
    ‖lowerToBall z‖ ^ 2 = 1 + 4 * z.2 / (‖z.1‖ ^ 2 + (z.2 - 1) ^ 2) := by
  set w := spaceTime.symm (Knot.mirrorMap z.1, z.2)
  set p := -(Pole.pole : E4)
  have hp : ‖p‖ = 1 := by simp [p, Pole.pole]
  have hw : w ≠ -p := by rw [neg_neg]; exact spaceTime_symm_ne_pole hz
  have h := TopManifold.inner_inversion hp (TopManifold.inversion_ne hw)
  rw [TopManifold.inversion_inversion hw, TopManifold.norm_inversion_add_sq hw] at h
  have hD : ‖w + p‖ ^ 2 = ‖z.1‖ ^ 2 + (z.2 - 1) ^ 2 := by
    rw [← sub_eq_add_neg, norm_spaceTime_symm_sub_pole_sq, norm_mirrorMap]
  have hi : ⟪w, p⟫ = -z.2 := by
    rw [inner_neg_right, Pole.pole, EuclideanSpace.inner_single_right]
    simp [w, spaceTime_symm_apply]
  have hpos : 0 < ‖z.1‖ ^ 2 + (z.2 - 1) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg (by linarith))
  rw [hD, hi] at h
  show ‖TopManifold.inversion p w‖ ^ 2 = _
  field_simp at h ⊢
  linarith

/-- Space-time into the ball: constant in time above `0`. -/
def spaceToBall (z : R3 × ℝ) : E4 := lowerToBall (z.1, pressTime z.2)

theorem contDiff_spaceToBall : ContDiff ℝ ∞ spaceToBall :=
  contDiffOn_lowerToBall.comp_contDiff
    (contDiff_fst.prodMk (contDiff_pressTime.comp contDiff_snd)) fun z =>
      (pressTime_nonpos z.2).trans_lt one_pos

theorem spaceToBall_ne_pole (z : R3 × ℝ) : spaceToBall z ≠ (Pole.pole : E4) :=
  lowerToBall_ne_pole ((pressTime_nonpos z.2).trans_lt one_pos)

/-- Above `0` it is the inverse stereographic projection of the mirror image. -/
theorem spaceToBall_of_nonneg {z : R3 × ℝ} (hz : 0 ≤ z.2) :
    spaceToBall z = Knot.stereoInv (Knot.mirrorMap z.1) := by
  have hD := norm_spaceTime_symm_sub_pole_sq (Knot.mirrorMap z.1, 0)
  have hN : ‖z.1‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [norm_mirrorMap, zero_sub, neg_sq, one_pow] at hD
  rw [spaceToBall, pressTime_of_nonneg hz, Knot.stereoInv_coe, lowerToBall, TopManifold.inversion,
    neg_neg, ← sub_eq_add_neg, hD, norm_mirrorMap, spaceTime_symm_apply, Knot.stereoVec]
  ext i
  fin_cases i <;> simp [Pole.pole, norm_mirrorMap] <;> field_simp
  ring

theorem norm_spaceToBall_eq_one {z : R3 × ℝ} (hz : 0 ≤ z.2) : ‖spaceToBall z‖ = 1 := by
  rw [spaceToBall_of_nonneg hz]
  exact mem_sphere_zero_iff_norm.1 (Knot.stereoInv _).2

theorem norm_spaceToBall_lt_one {z : R3 × ℝ} (hz : z.2 < 0) : ‖spaceToBall z‖ < 1 := by
  refine (sq_lt_one_iff₀ (norm_nonneg _)).1 ?_
  have ht := pressTime_neg hz
  rw [spaceToBall, norm_lowerToBall_sq (ht.trans one_pos)]
  simp only [add_lt_iff_neg_left]
  exact div_neg_of_neg_of_pos (by linarith)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg (by linarith)))

theorem norm_spaceToBall_le_one (z : R3 × ℝ) : ‖spaceToBall z‖ ≤ 1 :=
  (lt_or_ge z.2 0).elim (fun h => (norm_spaceToBall_lt_one h).le)
    fun h => (norm_spaceToBall_eq_one h).le

/-- Far away in space or in the past the map is near the pole. -/
theorem exists_dist_spaceToBall_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ z : R3 × ℝ, R ≤ ‖z.1‖ ∨ z.2 ≤ -R → dist (spaceToBall z) (Pole.pole : E4) < ε := by
  refine ⟨max 1 (3 / ε / Real.exp (-1)), fun z hz => ?_⟩
  set w := spaceTime.symm (Knot.mirrorMap z.1, pressTime z.2)
  have hw : w ≠ -(-(Pole.pole : E4)) := by
    rw [neg_neg]
    exact spaceTime_symm_ne_pole ((pressTime_nonpos z.2).trans_lt one_pos)
  have h := TopManifold.norm_inversion_add_sq hw
  have hD : ‖w + -(Pole.pole : E4)‖ ^ 2 = ‖z.1‖ ^ 2 + (pressTime z.2 - 1) ^ 2 := by
    rw [← sub_eq_add_neg, norm_spaceTime_symm_sub_pole_sq, norm_mirrorMap]
  rw [hD, ← sub_eq_add_neg] at h
  rw [dist_eq_norm, show spaceToBall z = TopManifold.inversion (-(Pole.pole : E4)) w from rfl,
    ← abs_norm, ← abs_of_pos hε, ← sq_lt_sq, h, div_lt_iff₀
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_neg (by linarith [pressTime_nonpos z.2])))]
  have hbig : 3 / ε ≤ ‖z.1‖ ∨ 3 / ε ≤ 1 - pressTime z.2 := by
    rcases hz with hz | hz
    · refine Or.inl (le_trans ?_ ((le_max_right _ _).trans hz))
      rw [le_div_iff₀ (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by norm_num))
    · have h1 : z.2 ≤ -1 := hz.trans (neg_le_neg (le_max_left _ _))
      have h2 : 3 / ε / Real.exp (-1) ≤ -z.2 :=
        le_trans (le_max_right 1 _) (le_neg.2 hz)
      rw [div_le_iff₀ (Real.exp_pos _)] at h2
      exact Or.inr (by linarith [pressTime_le h1])
  have h3 : 0 ≤ 3 / ε := by positivity
  have h9 : (3 / ε) ^ 2 * ε ^ 2 = 9 := by
    rw [← mul_pow, div_mul_cancel₀ _ hε.ne']
    norm_num
  rcases hbig with h4 | h4
  · nlinarith [pow_le_pow_left₀ h3 h4 2, mul_nonneg (sq_nonneg ε) (sq_nonneg (pressTime z.2 - 1))]
  · nlinarith [pow_le_pow_left₀ h3 h4 2, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖z.1‖)]

theorem injOn_spaceToBall : InjOn spaceToBall {z | z.2 < 0} := by
  intro a ha b hb h
  have h' := congrArg ballToLower h
  simp only [spaceToBall] at h'
  rw [ballToLower_lowerToBall ((pressTime_neg ha).trans one_pos),
    ballToLower_lowerToBall ((pressTime_neg hb).trans one_pos), Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (strictMonoOn_pressTime.injOn ha hb h'.2)

theorem exists_spaceToBall_eq {y : E4} (hy : ‖y‖ < 1) : ∃ z, z.2 < 0 ∧ spaceToBall z = y := by
  have hyp : y ≠ Pole.pole := fun h => by simp [h, Pole.pole] at hy
  have hip : ‖-(Pole.pole : E4)‖ = 1 := by simp [Pole.pole]
  have h := (TopManifold.inner_inversion_pos_iff hip (by rwa [neg_neg])).2 hy
  rw [inner_neg_right, Pole.pole, EuclideanSpace.inner_single_right] at h
  obtain ⟨t, ht, hts⟩ := exists_pressTime_eq (s := (ballToLower y).2)
    (show (TopManifold.inversion (-(Pole.pole : E4)) y) 3 < 0 by simpa [Pole.pole] using h)
  exact ⟨((ballToLower y).1, t), ht,
    by rw [spaceToBall, hts]; exact lowerToBall_ballToLower hyp⟩

theorem injective_fderiv_lowerToBall {z : R3 × ℝ} (hz : z.2 < 1) :
    Injective (fderiv ℝ lowerToBall z) := by
  have ho : IsOpen {w : R3 × ℝ | w.2 < 1} := isOpen_lt continuous_snd continuous_const
  have h1 : DifferentiableAt ℝ lowerToBall z :=
    (contDiffOn_lowerToBall.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ ballToLower (lowerToBall z) :=
    (contDiffOn_ballToLower.contDiffAt
      (isOpen_ne.mem_nhds (lowerToBall_ne_pole hz))).differentiableAt (by simp)
  have he : ballToLower ∘ lowerToBall =ᶠ[𝓝 z] id :=
    eventually_of_mem (ho.mem_nhds hz) fun w hw => ballToLower_lowerToBall hw
  have h := fderiv_comp z h2 h1
  rw [he.fderiv_eq, fderiv_id] at h
  intro a b hab
  have h' := congrArg (fderiv ℝ ballToLower (lowerToBall z)) hab
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at h'

theorem fderiv_spaceToBall (z : R3 × ℝ) (v : R3 × ℝ) :
    fderiv ℝ spaceToBall z v =
      fderiv ℝ lowerToBall (z.1, pressTime z.2) (v.1, deriv pressTime z.2 * v.2) := by
  have hd : HasFDerivAt (fun w : R3 × ℝ => (w.1, pressTime w.2))
      ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
        (deriv pressTime z.2 • ContinuousLinearMap.snd ℝ R3 ℝ)) z :=
    hasFDerivAt_fst.prodMk (((contDiff_pressTime.differentiable (by simp)) _).hasDerivAt
      |>.comp_hasFDerivAt z hasFDerivAt_snd)
  have ho : IsOpen {w : R3 × ℝ | w.2 < 1} := isOpen_lt continuous_snd continuous_const
  have hl : HasFDerivAt lowerToBall (fderiv ℝ lowerToBall (z.1, pressTime z.2))
      (z.1, pressTime z.2) :=
    ((contDiffOn_lowerToBall.contDiffAt (ho.mem_nhds
      ((pressTime_nonpos z.2).trans_lt one_pos))).differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ spaceToBall z = _ from (hl.comp z hd).fderiv]
  simp

theorem bijective_fderiv_spaceToBall {z : R3 × ℝ} (hz : z.2 < 0) :
    Bijective (fderiv ℝ spaceToBall z) := by
  have hinj : Injective (fderiv ℝ spaceToBall z) := fun a b h => by
    rw [fderiv_spaceToBall, fderiv_spaceToBall] at h
    have h' := injective_fderiv_lowerToBall ((pressTime_neg hz).trans one_pos) h
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pressTime hz
    rw [hd.deriv, Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (mul_left_cancel₀ hc.ne' h'.2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ spaceToBall z).toLinearMap) (by simp [finrank_prod])).1 hinj⟩

theorem injective_horizontal (z : R3 × ℝ) :
    Injective fun a : R3 => fderiv ℝ spaceToBall z (a, 0) := fun a b h => by
  simp only [fderiv_spaceToBall, mul_zero] at h
  exact congrArg Prod.fst
    (injective_fderiv_lowerToBall ((pressTime_nonpos z.2).trans_lt one_pos) h)

/-- The inverse on the open ball. -/
def ballToSpace : E4 → R3 × ℝ := Function.invFunOn spaceToBall {z | z.2 < 0}

theorem ballToSpace_spec {y : E4} (hy : ‖y‖ < 1) :
    (ballToSpace y).2 < 0 ∧ spaceToBall (ballToSpace y) = y :=
  ⟨Function.invFunOn_mem (exists_spaceToBall_eq hy),
    Function.invFunOn_eq (exists_spaceToBall_eq hy)⟩

theorem contDiffOn_ballToSpace : ContDiffOn ℝ ∞ ballToSpace (ball 0 1) := by
  intro y hy
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  obtain ⟨hz, hzy⟩ := ballToSpace_spec hy'
  have ho : IsOpen {w : R3 × ℝ | w.2 < 0} := isOpen_lt continuous_snd continuous_const
  have hd := (contDiff_spaceToBall.differentiable (by simp) (ballToSpace y)).hasFDerivAt
  obtain ⟨Γ, hzΓ, hΓs, hΓ, -, hΓi⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn ho hz
    contDiff_spaceToBall.contDiffOn
    (A := (LinearEquiv.ofBijective (fderiv ℝ spaceToBall (ballToSpace y)).toLinearMap
      (bijective_fderiv_spaceToBall hz)).toContinuousLinearEquiv) hd
  have hyΓ : y ∈ Γ.target := by
    rw [← hzy, ← hΓ]
    exact Γ.map_source hzΓ
  refine ((hΓi.contDiffAt (Γ.open_target.mem_nhds hyΓ)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Γ.open_target.mem_nhds hyΓ] with w hw
  have hmem := hΓs (Γ.map_target hw)
  have he : spaceToBall (Γ.symm w) = w := by rw [← hΓ, Γ.right_inv hw]
  exact injOn_spaceToBall (Function.invFunOn_mem ⟨_, hmem, he⟩) hmem
    ((Function.invFunOn_eq ⟨_, hmem, he⟩).trans he.symm)

end Lasagna.GlTwo

end
