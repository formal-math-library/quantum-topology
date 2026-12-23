/-
An annulus of the slice with a small handle, as a level sheet.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.HandleModel
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface

/-!
# Annuli and handled annuli in the slice

In the slice `ℂ × ℝ` the plane `x = 0` over the ring `1/2 ≤ |w| ≤ 1` is an annulus, and with the
plane with a handle, scaled by a small factor to the point `3/4`, it is an annulus with a handle.
Both are framed level sheets, and at the two circles they are the plane, with either orientation.

## Main definitions and results

* `Lasagna.LevelSheet.ringFun`: it is not negative exactly on the ring.
* `Lasagna.LevelSheet.IsAnnulusLevel G`: the equation `G` of such a sheet.
* `Lasagna.LevelSheet.handleLevel ε`: the equation of the handled annulus.
* `Lasagna.LevelSheet.IsAnnulusLevel.exists_sheet`: the surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open FoamCat.KirbyColour (HandleModel.planeFactor HandleModel.modelFun HandleModel.modelFun_far)
open FoamCat.KirbyColour.HandledUnknot (planeHandle distSq)

noncomputable section

namespace Lasagna.LevelSheet

/-- It is not negative exactly for `1/2 ≤ |w| ≤ 1`. -/
def ringFun (q : Slice) : ℝ :=
  (q.1.re ^ 2 + q.1.im ^ 2 - 1 / 4) * (1 - (q.1.re ^ 2 + q.1.im ^ 2))

theorem contDiff_ringFun : ContDiff ℝ ∞ ringFun := by
  have hr : ContDiff ℝ ∞ fun q : Slice => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ∞ fun q : Slice => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact (((hr.pow 2).add (hi.pow 2)).sub contDiff_const).mul
    (contDiff_const.sub ((hr.pow 2).add (hi.pow 2)))

theorem ringFun_eq (q : Slice) : ringFun q = (‖q.1‖ ^ 2 - 1 / 4) * (1 - ‖q.1‖ ^ 2) := by
  rw [ringFun, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem ringFun_nonneg_iff {q : Slice} : 0 ≤ ringFun q ↔ 1 / 2 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 := by
  rw [ringFun_eq]
  have hn := norm_nonneg q.1
  constructor
  · intro h
    constructor <;> by_contra hc
    · have h1 : ‖q.1‖ ^ 2 < 1 / 4 := by nlinarith
      nlinarith
    · have h1 : 1 < ‖q.1‖ ^ 2 := by nlinarith
      nlinarith
  · rintro ⟨h1, h2⟩
    exact mul_nonneg (by nlinarith) (by nlinarith)

theorem ringFun_eq_zero_iff {q : Slice} : ringFun q = 0 ↔ ‖q.1‖ = 1 / 2 ∨ ‖q.1‖ = 1 := by
  have hn := norm_nonneg q.1
  rw [ringFun_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_eq_sq₀ hn (by norm_num), sq_eq_one_iff]
  exact or_congr Iff.rfl (or_iff_left fun h => by linarith)

/-- **An equation of an annulus**: regular, with bounded zeros over the ring, and over the two
circles zero exactly on the plane, where it grows upwards. -/
structure IsAnnulusLevel (G : Slice → ℝ) : Prop where
  /-- The equation is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The zero set is regular. -/
  regular : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0
  /-- The zeros over the ring are bounded. -/
  bounded : ∀ q, G q = 0 → 0 ≤ ringFun q → |q.2| ≤ 1
  /-- Over the circles the zero set is the plane. -/
  zero_iff : ∀ q, ringFun q = 0 → (G q = 0 ↔ q.2 = 0)
  /-- There the equation grows upwards. -/
  rising : ∀ w : ℂ, ringFun (w, 0) = 0 →
    ∃ c > 0, ∀ v : Slice, fderiv ℝ G (w, 0) v = c * v.2

/-- The equation of the flat annulus. -/
theorem isAnnulusLevel_snd : IsAnnulusLevel fun q : Slice => q.2 := by
  have hd : ∀ q, fderiv ℝ (fun q : Slice => q.2) q = ContinuousLinearMap.snd ℝ ℂ ℝ := fun q =>
    hasFDerivAt_snd.fderiv
  refine ⟨contDiff_snd, fun q _ h => ?_, fun q h _ => by simp [show q.2 = 0 from h],
    fun q _ => Iff.rfl, fun w _ => ⟨1, one_pos, fun v => by rw [hd, one_mul]; rfl⟩⟩
  rw [hd] at h
  simpa using DFunLike.congr_fun h ((0 : ℂ), (1 : ℝ))

/-- The coordinates of the plane with a handle, scaled by `ε` to the point `3/4`. -/
def handleCoord (ε : ℝ) (q : Slice) : ℝ × ℝ × ℝ :=
  (ε⁻¹ * (q.1.re - 3 / 4), ε⁻¹ * q.1.im, ε⁻¹ * q.2)

/-- The equation of the handled annulus. -/
def handleLevel (ε : ℝ) (q : Slice) : ℝ := planeHandle (handleCoord ε q)

/-- Beyond the handle it is the plane. -/
theorem handleLevel_eq_zero_iff_of_far {ε : ℝ} (hε : 0 < ε) {q : Slice}
    (h : 6 / 25 ≤ distSq (handleCoord ε q)) : handleLevel ε q = 0 ↔ q.2 = 0 := by
  obtain ⟨e, hpos⟩ := HandleModel.modelFun_far
    (Q := FoamCat.KirbyColour.HandleModel.swapTime (handleCoord ε q))
    (by rwa [FoamCat.KirbyColour.HandleModel.distSq_swapTime])
  have e' : handleLevel ε q = ε⁻¹ * q.2 *
      HandleModel.planeFactor (FoamCat.KirbyColour.HandleModel.swapTime (handleCoord ε q)) := by
    rw [HandleModel.modelFun, neg_inj] at e
    exact e
  rw [e', mul_eq_zero, or_iff_left hpos.ne', mul_eq_zero, or_iff_right (inv_ne_zero hε.ne')]

/-- Away from the point `3/4` the handle is over. -/
theorem far_handleCoord {ε : ℝ} (hε : 0 < ε) {q : Slice}
    (h : ε ^ 2 ≤ (q.1.re - 3 / 4) ^ 2 + q.1.im ^ 2 + q.2 ^ 2) :
    1 ≤ distSq (handleCoord ε q) := by
  have e : distSq (handleCoord ε q) =
      ((q.1.re - 3 / 4) ^ 2 + q.1.im ^ 2 + q.2 ^ 2) / ε ^ 2 := by
    simp only [distSq, handleCoord]
    field_simp
  rw [e, le_div_iff₀ (by positivity), one_mul]
  exact h

/-- A zero of the handled annulus is on the plane or within `ε` of it. -/
theorem abs_le_of_handleLevel_eq_zero {ε : ℝ} (hε : 0 < ε) {q : Slice}
    (h : handleLevel ε q = 0) : |q.2| ≤ ε := by
  rcases lt_or_ge ((q.1.re - 3 / 4) ^ 2 + q.1.im ^ 2 + q.2 ^ 2) (ε ^ 2) with hq | hq
  · exact abs_le_of_sq_le_sq (by nlinarith) hε.le
  · rw [(handleLevel_eq_zero_iff_of_far hε (by linarith [far_handleCoord hε hq])).1 h, abs_zero]
    exact hε.le

/-- Near the circles there is no handle. -/
theorem far_of_margin {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {q : Slice}
    (h : ‖q.1‖ ≤ 5 / 8 ∨ 7 / 8 ≤ ‖q.1‖) : 1 ≤ distSq (handleCoord ε q) := by
  refine far_handleCoord hε ?_
  have h1 : ‖q.1 - (3 / 4 : ℝ)‖ ^ 2 = (q.1.re - 3 / 4) ^ 2 + q.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h2 : 1 / 8 ≤ ‖q.1 - (3 / 4 : ℝ)‖ := by
    refine le_trans ?_ (abs_norm_sub_norm_le _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rcases h with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  nlinarith [sq_nonneg q.2]

theorem isAnnulusLevel_handleLevel {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 32) :
    IsAnnulusLevel (handleLevel ε) := by
  let Λ : Slice →L[ℝ] ℝ × ℝ × ℝ := ε⁻¹ • ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
    ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)))
  have hc : ∀ q, handleCoord ε q = Λ q - (ε⁻¹ * (3 / 4), 0, 0) := fun q => by
    simp [handleCoord, Λ, mul_sub]
  have hcd : ∀ q, HasFDerivAt (handleCoord ε) Λ q := fun q => by
    rw [show handleCoord ε = fun q => Λ q - (ε⁻¹ * (3 / 4), 0, 0) from funext hc]
    exact Λ.hasFDerivAt.sub_const _
  have hs : ContDiff ℝ ∞ (handleLevel ε) := by
    refine FoamCat.KirbyColour.HandledUnknot.contDiff_planeHandle.comp ?_
    rw [show handleCoord ε = fun q => Λ q - (ε⁻¹ * (3 / 4), 0, 0) from funext hc]
    exact Λ.contDiff.sub contDiff_const
  have hd : ∀ q, fderiv ℝ (handleLevel ε) q = (fderiv ℝ planeHandle (handleCoord ε q)).comp Λ :=
    fun q => ((FoamCat.KirbyColour.HandledUnknot.contDiff_planeHandle.differentiable (by simp)
      _).hasFDerivAt.comp q (hcd q)).fderiv
  have hmargin : ∀ q : Slice, ringFun q = 0 → 1 ≤ distSq (handleCoord ε q) := fun q hq =>
    far_of_margin hε hε' ((ringFun_eq_zero_iff.1 hq).imp (fun h => by rw [h]; norm_num)
      fun h => by rw [h]; norm_num)
  refine ⟨hs, fun q hq h => ?_, fun q hq _ => ?_, fun q hq => ?_, fun w hw => ?_⟩
  · refine FoamCat.KirbyColour.HandledUnknot.fderiv_planeHandle_ne_zero hq
      (ContinuousLinearMap.ext fun v => ?_)
    have hv := DFunLike.congr_fun h ((⟨v.1, v.2.1⟩ : ℂ), v.2.2)
    rw [hd] at hv
    simpa [Λ, hε.ne'] using hv
  · linarith [abs_le_of_handleLevel_eq_zero hε hq]
  · exact handleLevel_eq_zero_iff_of_far hε (by linarith [hmargin q hq])
  · set Q := FoamCat.KirbyColour.HandleModel.swapTime (handleCoord ε (w, 0)) with hQ
    have hQN : 1 ≤ distSq Q := by
      rw [hQ, FoamCat.KirbyColour.HandleModel.distSq_swapTime]
      exact hmargin _ hw
    obtain ⟨-, hpos⟩ := HandleModel.modelFun_far (Q := Q) (by linarith)
    let g : Slice → ℝ := fun q =>
      HandleModel.planeFactor (FoamCat.KirbyColour.HandleModel.swapTime (handleCoord ε q))
    have hg : DifferentiableAt ℝ g (w, 0) := by
      have hN : 10 * distSq Q ≠ 0 := by linarith
      have hN' : DifferentiableAt ℝ (fun P => 10 * distSq P) Q :=
        (FoamCat.KirbyColour.HandledUnknot.contDiff_distSq.differentiable
          (by simp) Q).const_mul 10
      have hH : DifferentiableAt ℝ HandleModel.planeFactor Q := by
        unfold FoamCat.KirbyColour.HandleModel.planeFactor
        simp only [div_eq_mul_inv]
        exact ((differentiableAt_const (2 : ℝ)).fun_add
          (differentiableAt_snd.fst.fun_mul (hN'.fun_inv hN))).fun_mul (hN'.fun_inv hN)
      exact hH.comp (w, (0 : ℝ)) ((ContinuousLinearMap.differentiableAt
        FoamCat.KirbyColour.HandleModel.swapTime).comp (w, (0 : ℝ)) (hcd _).differentiableAt)
    have hev : handleLevel ε =ᶠ[𝓝 (w, 0)] fun q => ε⁻¹ * q.2 * g q := by
      have hc' : ContinuousAt (fun q => distSq (handleCoord ε q)) (w, 0) :=
        FoamCat.KirbyColour.HandledUnknot.contDiff_distSq.continuous.continuousAt.comp
          (hcd _).continuousAt
      filter_upwards [continuousAt_const.eventually_lt hc'
        (show (6 / 25 : ℝ) < distSq (handleCoord ε (w, 0)) by linarith [hmargin _ hw])] with q hq
      obtain ⟨e, -⟩ := HandleModel.modelFun_far
        (Q := FoamCat.KirbyColour.HandleModel.swapTime (handleCoord ε q))
        (by rw [FoamCat.KirbyColour.HandleModel.distSq_swapTime]; exact hq.le)
      rw [HandleModel.modelFun, neg_inj] at e
      exact e
    refine ⟨ε⁻¹ * g (w, 0), mul_pos (inv_pos.2 hε) hpos, fun v => ?_⟩
    have h := ((hasFDerivAt_snd (p := ((w, 0) : Slice))).const_mul ε⁻¹).mul hg.hasFDerivAt
    rw [(h.congr_of_eventuallyEq hev).fderiv]
    simp
    ring

namespace IsAnnulusLevel

variable {G : Slice → ℝ}

/-- **The sheet**, with either orientation. -/
theorem exists_sheet (hG : IsAnnulusLevel G) {s : ℝ} (hs : s * s = 1) :
    ∃ S : Surface 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ),
      S.carrier = lift '' {q | G q = 0 ∧ 0 ≤ ringFun q} ∧
      S.boundary = lift '' {q | q.2 = 0 ∧ ringFun q = 0} ∧
      S.normal = fieldVec '' {q | G q = 0 ∧ 0 ≤ ringFun q} ∧
      ∀ w u v : ℂ, ringFun (w, 0) = 0 → 0 < s * (u.re * v.im - u.im * v.re) →
        (liftVec (w, 0) (u, 0), liftVec (w, 0) (v, 0)) ∈ S.frames := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hd : ∀ q v, fderiv ℝ (fun q => s * G q) q v = s * fderiv ℝ G q v := fun q v => by
    have h := ((hG.contDiff.differentiable (by simp) q).hasFDerivAt).const_mul s
    rw [h.fderiv]
    rfl
  have hz : {q : Slice | s * G q = 0 ∧ 0 ≤ ringFun q} = {q | G q = 0 ∧ 0 ≤ ringFun q} := by
    simp [hs0]
  have hK : IsCompact {q : Slice | G q = 0 ∧ 0 ≤ ringFun q} := by
    refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      |>.of_isClosed_subset ((isClosed_eq hG.contDiff.continuous continuous_const).inter
        (isClosed_le continuous_const contDiff_ringFun.continuous)) fun q hq => ⟨?_, ?_⟩
    · exact mem_closedBall_zero_iff.2 (ringFun_nonneg_iff.1 hq.2).2
    · exact abs_le.1 (hG.bounded q hq.1 hq.2)
  obtain ⟨S, hc, hb, hf, hn⟩ := exists_levelSurface (G := fun q => s * G q) (H := ringFun)
    (contDiff_const.mul hG.contDiff) contDiff_ringFun
    (fun q hq h => by
      refine hG.regular q (by simpa [hs0] using hq) (ContinuousLinearMap.ext fun v => ?_)
      simpa [hd, hs0] using DFunLike.congr_fun h v)
    (hz ▸ hK) fun q hq hq' => by
      have hG0 : G q = 0 := by simpa [hs0] using hq
      obtain ⟨w, x⟩ := q
      obtain rfl : x = 0 := (hG.zero_iff _ hq').1 hG0
      obtain ⟨c, -, hc⟩ := hG.rising w hq'
      refine ⟨(w, 0), by rw [hd, hc]; simp, ?_⟩
      have hline : HasDerivAt (fun t : ℝ => ((1 + t) • w, (0 : ℝ))) ((w, 0) : Slice) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have hH : HasFDerivAt ringFun (fderiv ℝ ringFun (w, 0))
          ((fun t : ℝ => ((1 + t) • w, (0 : ℝ))) 0) := by
        simpa using (contDiff_ringFun.differentiable (by simp) (w, 0)).hasFDerivAt
      have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((1 + t) • w, (0 : ℝ))) (0 : ℝ)
        hH hline
      have hp : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖w‖ ^ 2) (2 * ‖w‖ ^ 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖w‖ ^ 2)
      have h2 := (hp.sub_const (1 / 4)).mul (hp.const_sub 1)
      have e := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        rw [Function.comp_apply, ringFun_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rfl))
      intro h0
      rw [h0] at e
      simp at e
      rcases ringFun_eq_zero_iff.1 hq' with h | h <;> rw [show ‖w‖ = _ from h] at e <;>
        norm_num at e
  rw [hz] at hc hf hn
  refine ⟨S, hc, hb.trans (congrArg (lift '' ·) ?_), hn, fun w u v hw huv => ?_⟩
  · ext q
    simp only [mem_ofPred_eq, mul_eq_zero, hs0, false_or]
    exact and_congr_left fun h => hG.zero_iff q h
  · rw [hf]
    obtain ⟨c, hc0, hc'⟩ := hG.rising w hw
    have hw0 : G (w, 0) = 0 := (hG.zero_iff _ hw).2 rfl
    refine ⟨(w, 0), (u, 0), (v, 0), ⟨hw0, hw.ge⟩, by simp [hw0], by simp [hd, hc'],
      by simp [hd, hc'], ?_, rfl⟩
    refine (sliceDet_pos_iff (n := ((0 : ℂ), s)) ?_ (by simp [hd, hc']) (by simp [hd, hc'])).2 ?_
    · rw [hd, hc', show s * (c * ((0 : ℂ), s).2) = c * (s * s) by ring, hs, mul_one]
      exact hc0
    · rw [sliceDet_apply]
      simpa using huv

end IsAnnulusLevel

end Lasagna.LevelSheet

end
