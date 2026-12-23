/-
A handled cylinder over a parallel of the round unknot.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Lemmas.FoamCategories.Kirby.FlatSpotTorus
import Canon.Lemmas.FoamCategories.Kirby.PlaneLevel
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Tangle.StringLinkClosure

/-!
# A handle on a parallel of the unknot

In coordinates that straighten an arc of the parallel of the unknot, the inversion in the flat
spot of a torus with a flat spot is a plane with a handle.  Put into a ball that meets the
cylinder over the parallel in a disc, it gives a link cobordism that is the cylinder with a handle.

## Main results

* `FoamCat.KirbyColour.HandledUnknot.exists_isHandledCylinder`: the cylinder with a handle exists.
-/

open scoped Manifold ContDiff Topology
open Filter Set Metric Knot FoamCat.FlatSpotTorus

noncomputable section

namespace FoamCat.KirbyColour.HandledUnknot

/-- The square of the radius of the parallel. -/
def radiusSq : ℝ := Real.exp 1

theorem radiusSq_bounds : 27 / 10 < radiusSq ∧ radiusSq < 28 / 10 :=
  ⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩

/-- A cut-off square: `u²` up to `|u| = 1`, at most `2`. -/
def cutSq (u : ℝ) : ℝ := u ^ 2 * (1 - Real.smoothTransition (u ^ 2 - 1))

theorem cutSq_le (u : ℝ) : cutSq u ≤ 2 := by
  rcases le_or_gt (u ^ 2) 2 with h | h
  · exact (mul_le_of_le_one_right (sq_nonneg u)
      (by linarith [Real.smoothTransition.nonneg (u ^ 2 - 1)])).trans h
  · simp [cutSq, Real.smoothTransition.one_of_one_le (show 1 ≤ u ^ 2 - 1 by linarith)]

/-- The lower arc of the parallel as a graph. -/
def arcGraph (u : ℝ) : ℝ := -√(radiusSq - cutSq u)

theorem contDiff_arcGraph : ContDiff ℝ ∞ arcGraph := by
  have h : ContDiff ℝ ∞ fun u : ℝ => radiusSq - cutSq u :=
    contDiff_const.sub ((contDiff_id.pow 2).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))))
  exact (h.sqrt fun u => by linarith [cutSq_le u, radiusSq_bounds.1]).neg

theorem arcGraph_le (u : ℝ) : arcGraph u ≤ -(3 / 4) := by
  refine neg_le_neg (Real.le_sqrt_of_sq_le ?_)
  linarith [cutSq_le u, radiusSq_bounds.1]

theorem arcGraph_sq {u : ℝ} (h : u ^ 2 ≤ 1) : u ^ 2 + arcGraph u ^ 2 = radiusSq := by
  rw [arcGraph, neg_sq, Real.sq_sqrt (by linarith [cutSq_le u, radiusSq_bounds.1]), cutSq,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The coordinates in which the arc is straight. -/
def straight (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, 4 * (x.2.2 - 1 / 2), x.2.1 - arcGraph x.1)

/-- The point with given straight coordinates. -/
def bend (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, arcGraph q.1 + q.2.2, 1 / 2 + q.2.1 / 4)

theorem straight_bend (q : ℝ × ℝ × ℝ) : straight (bend q) = q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [straight, bend] <;> ring

theorem bend_straight (x : ℝ × ℝ × ℝ) : bend (straight x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [straight, bend] <;> ring

theorem contDiff_straight : ContDiff ℝ ∞ straight := by
  have := contDiff_arcGraph
  unfold straight
  fun_prop

theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have := contDiff_arcGraph
  unfold bend
  fun_prop

/-- The square of the distance to the origin. -/
def distSq (q : ℝ × ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2

theorem distSq_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ distSq q := by unfold distSq; positivity

theorem contDiff_distSq : ContDiff ℝ ∞ distSq := by unfold distSq; fun_prop

/-- The inversion that carries the origin to infinity and infinity to the flat spot. -/
def invert (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 + q.1 / (10 * distSq q), q.2.1 / (10 * distSq q), 1 + q.2.2 / (10 * distSq q))

/-- The inverse of the inversion. -/
def uninvert (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((y.1 - 2) / (10 * distSq (y.1 - 2, y.2.1, y.2.2 - 1)),
    y.2.1 / (10 * distSq (y.1 - 2, y.2.1, y.2.2 - 1)),
    (y.2.2 - 1) / (10 * distSq (y.1 - 2, y.2.1, y.2.2 - 1)))

theorem spot_dist_invert (q : ℝ × ℝ × ℝ) :
    ((invert q).1 - 2) ^ 2 + (invert q).2.1 ^ 2 + ((invert q).2.2 - 1) ^ 2 =
      1 / (100 * distSq q) := by
  rcases eq_or_ne (distSq q) 0 with h | h
  · simp [invert, h]
  simp only [invert, add_sub_cancel_left]
  field_simp
  simp only [distSq]
  ring

theorem distSq_uninvert (y : ℝ × ℝ × ℝ) :
    distSq (uninvert y) = 1 / (100 * distSq (y.1 - 2, y.2.1, y.2.2 - 1)) := by
  rcases eq_or_ne (distSq (y.1 - 2, y.2.1, y.2.2 - 1)) 0 with h | h
  · simp [uninvert, distSq] at h ⊢
    simp [h]
  simp only [uninvert]
  rw [distSq]
  field_simp
  simp only [distSq]
  ring

theorem uninvert_invert {q : ℝ × ℝ × ℝ} (h : distSq q ≠ 0) : uninvert (invert q) = q := by
  have e : distSq ((invert q).1 - 2, (invert q).2.1, (invert q).2.2 - 1) = 1 / (100 * distSq q) :=
    spot_dist_invert q
  simp only [uninvert, e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [invert] <;> field_simp <;> ring

theorem invert_uninvert {y : ℝ × ℝ × ℝ} (h : distSq (y.1 - 2, y.2.1, y.2.2 - 1) ≠ 0) :
    invert (uninvert y) = y := by
  simp only [invert, distSq_uninvert]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [uninvert] <;> field_simp <;> ring

/-- The torus lies within distance `5` of its flat spot. -/
theorem torusFun_invert_pos {q : ℝ × ℝ × ℝ} (h0 : distSq q ≠ 0) (h : distSq q < 1 / 2500) :
    0 < torusFun (invert q) := by
  by_contra hle
  obtain ⟨b1, b2⟩ := bounds (not_lt.1 hle)
  have hd := spot_dist_invert q
  have hpos := lt_of_le_of_ne (distSq_nonneg q) (Ne.symm h0)
  have : 25 < 1 / (100 * distSq q) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hr : (invert q).1 ^ 2 + (invert q).2.1 ^ 2 < 6 := by nlinarith
  have hx : -3 ≤ (invert q).1 := by nlinarith
  have hz : -1 ≤ (invert q).2.2 := by nlinarith
  nlinarith

/-- Beyond `N = 6/25` the inverted equation is a positive multiple of the height. -/
theorem torusFun_invert_far {q : ℝ × ℝ × ℝ} (h : 6 / 25 ≤ distSq q) :
    torusFun (invert q) = q.2.2 * ((2 + q.2.2 / (10 * distSq q)) / (10 * distSq q)) := by
  rw [torusFun_eq_of_near]
  · simp only [invert]
    ring
  · rw [spot_dist_invert, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- The cut-off at the origin. -/
def coreCutoff (N : ℝ) : ℝ := Real.smoothTransition ((N - 1 / 20000) * (20000 / 3))

/-- The equation of the plane with a handle. -/
def planeHandle (q : ℝ × ℝ × ℝ) : ℝ :=
  coreCutoff (distSq q) * torusFun (invert q) + (1 - coreCutoff (distSq q))

theorem planeHandle_pos {q : ℝ × ℝ × ℝ} (h : distSq q < 1 / 2500) : 0 < planeHandle q := by
  rcases eq_or_ne (distSq q) 0 with h0 | h0
  · rw [planeHandle, coreCutoff, Real.smoothTransition.zero_of_nonpos (by rw [h0]; norm_num)]
    norm_num
  have := torusFun_invert_pos h0 h
  have h1 := Real.smoothTransition.le_one ((distSq q - 1 / 20000) * (20000 / 3))
  have h2 := Real.smoothTransition.nonneg ((distSq q - 1 / 20000) * (20000 / 3))
  rcases h2.lt_or_eq with h3 | h3
  · exact add_pos_of_pos_of_nonneg (mul_pos h3 this) (by unfold coreCutoff; linarith)
  · rw [planeHandle, coreCutoff, ← h3]
    norm_num

theorem planeHandle_eq {q : ℝ × ℝ × ℝ} (h : 1 / 5000 ≤ distSq q) :
    planeHandle q = torusFun (invert q) := by
  rw [planeHandle, coreCutoff, Real.smoothTransition.one_of_one_le
    (show 1 ≤ (distSq q - 1 / 20000) * (20000 / 3) by linarith)]
  ring

theorem contDiff_planeHandle : ContDiff ℝ ∞ planeHandle := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge (distSq q) (1 / 20000) with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [contDiff_distSq.continuous.continuousAt.eventually_lt continuousAt_const h]
      with p hp
    rw [planeHandle, coreCutoff, Real.smoothTransition.zero_of_nonpos
      (show (distSq p - 1 / 20000) * (20000 / 3) ≤ 0 by linarith)]
    ring
  · have h10 : 10 * distSq q ≠ 0 := by linarith
    have hN := contDiff_distSq.contDiffAt (x := q)
    have hd : ContDiffAt ℝ ∞ (fun q => (10 * distSq q)⁻¹) q := (contDiffAt_const.mul hN).inv h10
    have hinv : ContDiffAt ℝ ∞ invert q := by
      unfold invert
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.add (contDiffAt_fst.mul hd)).prodMk
        (((contDiffAt_fst.comp q contDiffAt_snd).mul hd).prodMk
          (contDiffAt_const.add ((contDiffAt_snd.comp q contDiffAt_snd).mul hd)))
    have hc : ContDiffAt ℝ ∞ (fun q => coreCutoff (distSq q)) q :=
      Real.smoothTransition.contDiffAt.comp q ((hN.sub contDiffAt_const).mul contDiffAt_const)
    exact (hc.mul (contDiff_torusFun.contDiffAt.comp q hinv)).add (contDiffAt_const.sub hc)

/-- The zero level of the plane with a handle is regular. -/
theorem fderiv_planeHandle_ne_zero {q : ℝ × ℝ × ℝ} (hq : planeHandle q = 0) :
    fderiv ℝ planeHandle q ≠ 0 := by
  intro h0
  have hlow : 1 / 2500 ≤ distSq q := not_lt.1 fun hs => (planeHandle_pos hs).ne' hq
  have hne : distSq q ≠ 0 := by linarith
  have hd : HasFDerivAt planeHandle (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) q :=
    h0 ▸ (contDiff_planeHandle.differentiable (by simp)).differentiableAt.hasFDerivAt
  set y := invert q with hy
  have hyne : distSq (y.1 - 2, y.2.1, y.2.2 - 1) ≠ 0 := by
    rw [show distSq (y.1 - 2, y.2.1, y.2.2 - 1) = 1 / (100 * distSq q) from spot_dist_invert q]
    positivity
  have hΔ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => distSq (z.1 - 2, z.2.1, z.2.2 - 1) := by
    unfold distSq; fun_prop
  have hu : ContDiffAt ℝ ∞ uninvert y := by
    have hd' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ =>
        (10 * distSq (z.1 - 2, z.2.1, z.2.2 - 1))⁻¹) y :=
      (contDiffAt_const.mul hΔ.contDiffAt).inv (by simpa using hyne)
    unfold uninvert
    simp only [div_eq_mul_inv]
    exact ((contDiffAt_fst.sub contDiffAt_const).mul hd').prodMk
      (((contDiffAt_fst.comp y contDiffAt_snd).mul hd').prodMk
        (((contDiffAt_snd.comp y contDiffAt_snd).sub contDiffAt_const).mul hd'))
  have hval : uninvert y = q := uninvert_invert hne
  have hev : (fun z => planeHandle (uninvert z)) =ᶠ[𝓝 y] torusFun := by
    have hc : ContinuousAt (fun z => distSq (uninvert z)) y :=
      contDiff_distSq.continuous.continuousAt.comp hu.continuousAt
    filter_upwards [continuousAt_const.eventually_lt hc
        (show 1 / 5000 < distSq (uninvert y) by rw [hval]; linarith),
      hΔ.continuous.continuousAt.eventually_ne hyne] with z hz1 hz2
    rw [planeHandle_eq hz1.le, invert_uninvert hz2]
  have hcomp := HasFDerivAt.comp (f := uninvert) y (hval.symm ▸ hd)
    (hu.differentiableAt (by simp)).hasFDerivAt
  rw [ContinuousLinearMap.zero_comp] at hcomp
  refine fderiv_torusFun_ne_zero (y := y) ?_ (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  show torusFun y = 0
  rw [← hev.self_of_nhds]
  exact (congrArg planeHandle hval).trans hq

/-- The equation of the cylinder over the parallel. -/
def circleFun (x : ℝ × ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 - radiusSq

/-- The weight of the handle. -/
def handleWeight (N : ℝ) : ℝ := 1 - Real.smoothTransition (4 * N - 1)

/-- The equation of the cylinder with a handle. -/
def levelFun (x : ℝ × ℝ × ℝ) : ℝ :=
  handleWeight (distSq (straight x)) * -planeHandle (straight x) +
    (1 - handleWeight (distSq (straight x))) * circleFun x

theorem contDiff_levelFun : ContDiff ℝ ∞ levelFun := by
  have hN := contDiff_distSq.comp contDiff_straight
  have hw : ContDiff ℝ ∞ fun x => handleWeight (distSq (straight x)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hN).sub contDiff_const))
  have hc : ContDiff ℝ ∞ circleFun := by unfold circleFun; fun_prop
  exact (hw.mul (contDiff_planeHandle.comp contDiff_straight).neg).add
    ((contDiff_const.sub hw).mul hc)

theorem levelFun_inner {x : ℝ × ℝ × ℝ} (h : distSq (straight x) ≤ 1 / 4) :
    levelFun x = -planeHandle (straight x) := by
  simp [levelFun, handleWeight, Real.smoothTransition.zero_of_nonpos
    (show 4 * distSq (straight x) - 1 ≤ 0 by linarith)]

theorem levelFun_outer {x : ℝ × ℝ × ℝ} (h : 1 / 2 ≤ distSq (straight x)) :
    levelFun x = circleFun x := by
  simp [levelFun, handleWeight, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 4 * distSq (straight x) - 1 by linarith)]

/-- The factor beside the straightened height. -/
def heightFactor (x : ℝ × ℝ × ℝ) : ℝ :=
  -(handleWeight (distSq (straight x)) *
      ((2 + (straight x).2.2 / (10 * distSq (straight x))) / (10 * distSq (straight x)))) +
    (1 - handleWeight (distSq (straight x))) * (2 * arcGraph x.1 + (straight x).2.2)

theorem levelFun_middle {x : ℝ × ℝ × ℝ} (h0 : 6 / 25 ≤ distSq (straight x))
    (h1 : distSq (straight x) ≤ 1) :
    levelFun x = (straight x).2.2 * heightFactor x ∧ heightFactor x < 0 := by
  have hq : (straight x).1 ^ 2 ≤ 1 ∧ (straight x).2.2 ^ 2 ≤ 1 := by
    constructor <;> unfold distSq at h1 <;>
      nlinarith [sq_nonneg (straight x).1, sq_nonneg (straight x).2.1, sq_nonneg (straight x).2.2]
  have hsq := arcGraph_sq (show x.1 ^ 2 ≤ 1 from hq.1)
  refine ⟨?_, ?_⟩
  · rw [levelFun, planeHandle_eq (by linarith), torusFun_invert_far h0]
    have hc : circleFun x = (straight x).2.2 * (2 * arcGraph x.1 + (straight x).2.2) := by
      simp only [circleFun, straight]
      linear_combination hsq
    rw [hc, heightFactor]
    ring
  · have hw0 : 0 ≤ handleWeight (distSq (straight x)) := by
      linarith [Real.smoothTransition.le_one (4 * distSq (straight x) - 1),
        show handleWeight (distSq (straight x)) =
          1 - Real.smoothTransition (4 * distSq (straight x) - 1) from rfl]
    have hw1 : handleWeight (distSq (straight x)) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg (4 * distSq (straight x) - 1),
        show handleWeight (distSq (straight x)) =
          1 - Real.smoothTransition (4 * distSq (straight x) - 1) from rfl]
    obtain ⟨hl, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq (hq.2.trans_eq (one_pow 2).symm) zero_le_one)
    have hA : 0 < (2 + (straight x).2.2 / (10 * distSq (straight x))) /
        (10 * distSq (straight x)) := by
      refine div_pos ?_ (by linarith)
      have : -1 ≤ (straight x).2.2 / (10 * distSq (straight x)) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hB : 2 * arcGraph x.1 + (straight x).2.2 < 0 := by linarith [arcGraph_le x.1]
    rcases hw0.lt_or_eq with hw | hw
    · rw [heightFactor]
      nlinarith [mul_pos hw hA]
    · rw [heightFactor, ← hw]
      linarith

/-- Inside the ball the surface is the image of the torus. -/
theorem levelFun_eq_zero_iff {q : ℝ × ℝ × ℝ} (h : distSq q ≤ 1) :
    levelFun (bend q) = 0 ↔ distSq q ≠ 0 ∧ torusFun (invert q) = 0 := by
  rcases le_or_gt (distSq q) (6 / 25) with hq | hq
  · rw [levelFun_inner (by rw [straight_bend]; linarith), straight_bend, neg_eq_zero]
    rcases lt_or_ge (distSq q) (1 / 2500) with hs | hs
    · exact iff_of_false (planeHandle_pos hs).ne' fun ⟨h0, h1⟩ =>
        (torusFun_invert_pos h0 hs).ne' h1
    · rw [planeHandle_eq (by linarith)]
      exact ⟨fun h1 => ⟨by linarith, h1⟩, And.right⟩
  · obtain ⟨he, hne⟩ := levelFun_middle (x := bend q) (by rw [straight_bend]; linarith)
      (by rw [straight_bend]; exact h)
    rw [he, straight_bend, torusFun_invert_far hq.le]
    have hA : (2 + q.2.2 / (10 * distSq q)) / (10 * distSq q) ≠ 0 := by
      refine (div_pos ?_ (by linarith)).ne'
      have hz : q.2.2 ^ 2 ≤ 1 := by
        unfold distSq at h; nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
      obtain ⟨hl, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (hz.trans_eq (one_pow 2).symm) zero_le_one)
      have : -1 ≤ q.2.2 / (10 * distSq q) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      linarith
    rw [mul_eq_zero, mul_eq_zero, or_iff_left hne.ne, or_iff_left hA]
    exact ⟨fun h1 => ⟨by linarith, h1⟩, And.right⟩

/-- The zero level is regular. -/
theorem fderiv_levelFun_ne_zero {x : ℝ × ℝ × ℝ} (hx : levelFun x = 0) :
    fderiv ℝ levelFun x ≠ 0 := by
  intro h0
  have hd : HasFDerivAt levelFun (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) x :=
    h0 ▸ (contDiff_levelFun.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hN : Continuous fun x => distSq (straight x) :=
    contDiff_distSq.continuous.comp contDiff_straight.continuous
  rcases le_or_gt (distSq (straight x)) (6 / 25) with hi | hm
  · have hq : planeHandle (straight x) = 0 := by
      rw [levelFun_inner (by linarith)] at hx
      exact neg_eq_zero.1 hx
    have hev : (fun q => levelFun (bend q)) =ᶠ[𝓝 (straight x)] fun q => -planeHandle q := by
      filter_upwards [contDiff_distSq.continuous.continuousAt.eventually_lt continuousAt_const
        (show distSq (straight x) < 1 / 4 by linarith)] with q hq
      rw [levelFun_inner (by rw [straight_bend]; exact hq.le), straight_bend]
    have hcomp := HasFDerivAt.comp (f := bend) (straight x) ((bend_straight x).symm ▸ hd)
      (contDiff_bend.differentiable (by simp) _).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at hcomp
    have hneg := (hcomp.congr_of_eventuallyEq hev.symm).neg
    rw [neg_zero] at hneg
    exact fderiv_planeHandle_ne_zero hq
      (hneg.congr_of_eventuallyEq (Eventually.of_forall fun q => (neg_neg _).symm)).fderiv
  rcases lt_or_ge (distSq (straight x)) 1 with h1 | h1
  · obtain ⟨he, hne⟩ := levelFun_middle hm.le h1.le
    rw [hx, eq_comm, mul_eq_zero, or_iff_left hne.ne] at he
    have hq : (straight x).2.2 = x.2.1 - arcGraph x.1 := rfl
    have hline : HasDerivAt (fun s : ℝ => ((x.1, x.2.1 + s, x.2.2) : ℝ × ℝ × ℝ))
        ((0, 1, 0) : ℝ × ℝ × ℝ) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add x.2.1) (hasDerivAt_const _ _))
    have hlc : ContinuousAt (fun s : ℝ => ((x.1, x.2.1 + s, x.2.2) : ℝ × ℝ × ℝ)) 0 :=
      hline.continuousAt
    have hz := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((x.1, x.2.1 + s, x.2.2) : ℝ × ℝ × ℝ))
      (0 : ℝ) (show HasFDerivAt levelFun 0 (x.1, x.2.1 + 0, x.2.2) by simpa using hd) hline
    have hb : DifferentiableAt ℝ heightFactor x := by
      have hN' := contDiff_distSq.comp contDiff_straight
      have hw : ContDiff ℝ ∞ fun x => handleWeight (distSq (straight x)) :=
        contDiff_const.sub (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul hN').sub contDiff_const))
      have hq' : ContDiff ℝ ∞ fun x => (straight x).2.2 :=
        (contDiff_snd.comp contDiff_snd).comp contDiff_straight
      have hden : ContDiffAt ℝ ∞ (fun x => (10 * distSq (straight x))⁻¹) x :=
        (contDiffAt_const.mul hN'.contDiffAt).inv (by
          show 10 * distSq (straight x) ≠ 0
          linarith)
      refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
      unfold heightFactor
      simp only [div_eq_mul_inv]
      exact (hw.contDiffAt.mul ((contDiffAt_const.add (hq'.contDiffAt.mul hden)).mul hden)).neg.add
        ((contDiff_const.sub hw).mul
          ((contDiff_const.mul (contDiff_arcGraph.comp contDiff_fst)).add hq')).contDiffAt
    have hg : HasDerivAt (fun s : ℝ => heightFactor (x.1, x.2.1 + s, x.2.2))
        (fderiv ℝ heightFactor x (0, 1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((x.1, x.2.1 + s, x.2.2) : ℝ × ℝ × ℝ))
        (0 : ℝ) (show HasFDerivAt heightFactor (fderiv ℝ heightFactor x)
          (x.1, x.2.1 + 0, x.2.2) by simpa using hb.hasFDerivAt) hline
    have hprod := (hasDerivAt_id (0 : ℝ)).mul hg
    have hev : (levelFun ∘ fun s : ℝ => ((x.1, x.2.1 + s, x.2.2) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 0]
        fun s => id s * heightFactor (x.1, x.2.1 + s, x.2.2) := by
      have hc : ContinuousAt (fun s : ℝ => distSq (straight (x.1, x.2.1 + s, x.2.2))) 0 :=
        hN.continuousAt.comp hlc
      filter_upwards [continuousAt_const.eventually_lt hc
          (show 6 / 25 < distSq (straight (x.1, x.2.1 + 0, x.2.2)) by simpa using hm),
        hc.eventually_lt continuousAt_const
          (show distSq (straight (x.1, x.2.1 + 0, x.2.2)) < 1 by simpa using h1)] with s hs hs'
      obtain ⟨he', -⟩ := levelFun_middle hs.le hs'.le
      rw [Function.comp_apply, he']
      congr 1
      simp only [straight] at he ⊢
      simp
      linarith
    have := hprod.unique ((hz.congr_of_eventuallyEq hev.symm))
    simp [hne.ne] at this
  · rw [levelFun_outer (by linarith)] at hx
    have hev : levelFun =ᶠ[𝓝 x] circleFun := by
      filter_upwards [continuousAt_const.eventually_lt hN.continuousAt
        (show 1 / 2 < distSq (straight x) by linarith)] with z hz
      exact levelFun_outer hz.le
    have hline : HasDerivAt (fun s : ℝ => ((s * x.1, s * x.2.1, x.2.2) : ℝ × ℝ × ℝ))
        ((1 * x.1, 1 * x.2.1, 0) : ℝ × ℝ × ℝ) 1 :=
      HasDerivAt.prodMk ((hasDerivAt_id (1 : ℝ)).mul_const x.1)
        (HasDerivAt.prodMk ((hasDerivAt_id (1 : ℝ)).mul_const x.2.1) (hasDerivAt_const _ _))
    have hz := HasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => ((s * x.1, s * x.2.1, x.2.2) : ℝ × ℝ × ℝ)) (1 : ℝ)
      (by simpa using hd.congr_of_eventuallyEq hev.symm) hline
    have hf : HasDerivAt (fun s : ℝ => s ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2) - radiusSq)
        (2 * (x.1 ^ 2 + x.2.1 ^ 2)) 1 := by
      refine ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const _).sub_const radiusSq).congr_deriv ?_
      simp
    have e : (circleFun ∘ fun s : ℝ => ((s * x.1, s * x.2.1, x.2.2) : ℝ × ℝ × ℝ)) =
        fun s => s ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2) - radiusSq := by
      funext s; simp [circleFun]; ring
    rw [e] at hz
    have := hf.unique hz
    simp only [circleFun] at hx
    simp at this
    linarith [radiusSq_bounds.1]

/-! ### The cobordism -/

/-- The point of space-time with given straightened coordinates and given height over the plane
`x₂ = 0`. -/
def bendSpace (z : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[z.1 0, arcGraph (z.1 0) + z.1 2, z.2], 1 / 2 + z.1 1 / 4)

/-- Straightened coordinates of space-time. -/
def straightSpace (w : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[w.1 0, 4 * (w.2 - 1 / 2), w.1 1 - arcGraph (w.1 0)], w.1 2)

theorem straightSpace_bendSpace (z : EuclideanSpace ℝ (Fin 3) × ℝ) :
    straightSpace (bendSpace z) = z := by
  refine Prod.ext ?_ (by simp [straightSpace, bendSpace])
  ext i
  fin_cases i <;> simp [straightSpace, bendSpace] <;> ring

theorem bendSpace_straightSpace (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    bendSpace (straightSpace w) = w := by
  refine Prod.ext ?_ (by simp [straightSpace, bendSpace])
  ext i
  fin_cases i <;> simp [straightSpace, bendSpace]

theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × ℝ => z.1 i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst

theorem contDiff_bendSpace : ContDiff ℝ ∞ bendSpace := by
  refine ContDiff.prodMk ?_ (contDiff_const.add ((contDiff_coord 1).div_const _))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_coord 0
  · simpa using (contDiff_arcGraph.comp (contDiff_coord 0)).add (contDiff_coord 2)
  · simpa using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ))

theorem contDiff_straightSpace : ContDiff ℝ ∞ straightSpace := by
  refine ContDiff.prodMk ?_ (contDiff_coord 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_coord 0
  · simpa using contDiff_const.mul ((contDiff_snd :
      ContDiff ℝ ∞ (Prod.snd : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)).sub contDiff_const)
  · simpa using (contDiff_coord 1).sub (contDiff_arcGraph.comp (contDiff_coord 0))

/-- The diffeomorphism that bends the model ball around the arc. -/
def bendDiffeo : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun := bendSpace
  invFun := straightSpace
  left_inv := straightSpace_bendSpace
  right_inv := bendSpace_straightSpace
  contMDiff_toFun := contDiff_bendSpace.contMDiff
  contMDiff_invFun := contDiff_straightSpace.contMDiff

theorem bendDiffeo_apply (z : EuclideanSpace ℝ (Fin 3) × ℝ) : bendDiffeo z = bendSpace z := rfl

theorem mem_image_bendDiffeo {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {w : EuclideanSpace ℝ (Fin 3) × ℝ} : w ∈ bendDiffeo '' C ↔ straightSpace w ∈ C := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    change straightSpace (bendSpace z) ∈ C
    rwa [straightSpace_bendSpace]
  · exact fun h => ⟨_, h, bendSpace_straightSpace w⟩

open TangleB (toSpace)

theorem norm_sq_eq_distSq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = distSq (v 0, v 1, v 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, distSq]

/-- The straightened coordinates of a point of space-time. -/
theorem straight_coord (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    straight (w.1 0, w.1 1, w.2) =
      ((straightSpace w).1 0, (straightSpace w).1 1, (straightSpace w).1 2) := by
  simp [straight, straightSpace]

theorem distSq_straight_le_one {w : EuclideanSpace ℝ (Fin 3) × ℝ} :
    distSq (straight (w.1 0, w.1 1, w.2)) ≤ 1 ↔ ‖(straightSpace w).1‖ ≤ 1 := by
  rw [straight_coord, ← norm_sq_eq_distSq, sq_le_one_iff₀ (norm_nonneg _)]

/-- In the ball the cylinder is the straightened plane. -/
theorem circleFun_eq_zero_iff {x : ℝ × ℝ × ℝ} (h : distSq (straight x) ≤ 1) :
    circleFun x = 0 ↔ (straight x).2.2 = 0 := by
  have h0 : (straight x).1 ^ 2 ≤ 1 ∧ (straight x).2.2 ^ 2 ≤ 1 := by
    constructor <;> unfold distSq at h <;>
      nlinarith [sq_nonneg (straight x).1, sq_nonneg (straight x).2.1, sq_nonneg (straight x).2.2]
  have e : circleFun x = (straight x).2.2 * (2 * arcGraph x.1 + (straight x).2.2) := by
    have := arcGraph_sq (show x.1 ^ 2 ≤ 1 from h0.1)
    simp only [circleFun, straight]
    linear_combination this
  obtain ⟨-, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq (h0.2.trans_eq (one_pow 2).symm) zero_le_one)
  rw [e, mul_eq_zero, or_iff_left (ne_of_lt (by linarith [arcGraph_le x.1]))]

/-- The multiplicities `1`. -/
abbrev single : Fin 1 → ℕ := fun _ => 1

/-- The parallel. -/
abbrev theParallel : Parallel single := ⟨0, 0⟩

theorem parallel_eq (b : Parallel single) : b = theParallel := by
  obtain ⟨i, j⟩ := b
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

/-- The radius of the parallel. -/
def radius : ℝ := Real.exp (1 / 2)

theorem radius_sq : radius ^ 2 = radiusSq := by
  rw [radius, radiusSq, ← Real.exp_nat_mul]
  norm_num

theorem parallelCurve_eq (t : ℝ) :
    parallelCurve unknotTube theParallel t =
      !₂[radius * Real.cos t, radius * Real.sin t, 0] := by
  simp [parallelCurve, parallelSign, Lasagna.copyRadius, unknotTube_apply, radius]

theorem cable_apply (k : Fin (Fintype.card (Parallel single))) (t : ℝ) :
    alternatingCable unknotTube single k t =
      !₂[radius * Real.cos t, radius * Real.sin t, 0] := by
  rw [show alternatingCable unknotTube single k t =
    parallelCurve unknotTube ((Fintype.equivFin (Parallel single)).symm k) t from rfl]
  rw [parallel_eq ((Fintype.equivFin (Parallel single)).symm k), parallelCurve_eq]

theorem mem_cable_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (alternatingCable unknotTube single).carrier ↔
      x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = radiusSq := by
  constructor
  · intro hx
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    rw [cable_apply]
    refine ⟨by simp, ?_⟩
    simp only [← radius_sq]
    simp
    linear_combination radius ^ 2 * Real.cos_sq_add_sin_sq t
  · rintro ⟨h2, h⟩
    refine mem_iUnion.2 ⟨Fintype.equivFin _ theParallel, Complex.arg ⟨x 0, x 1⟩, ?_⟩
    have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = radius := by
      rw [Complex.norm_def, Complex.normSq_mk,
        show x 0 * x 0 + x 1 * x 1 = radius ^ 2 by rw [radius_sq]; linarith]
      exact Real.sqrt_sq (Real.exp_pos (1 / 2)).le
    rw [cable_apply, ← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i <;> simp [h2]

theorem mem_range_parallel_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ Set.range (parallelCurve unknotTube theParallel) ↔
      x ∈ (alternatingCable unknotTube single).carrier := by
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨Fintype.equivFin _ theParallel, t, by rw [cable_apply, parallelCurve_eq]⟩
  · intro h
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    exact ⟨t, by rw [cable_apply, parallelCurve_eq]⟩

/-- Outside the times `[1/4, 3/4]` the surface is the cylinder. -/
theorem half_le_distSq {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t) (a b : ℝ) :
    1 / 2 < distSq (straight (a, b, t)) := by
  have : 1 / 16 < (t - 1 / 2) ^ 2 := by rcases ht with h | h <;> nlinarith
  simp only [distSq, straight]
  nlinarith [sq_nonneg a, sq_nonneg (b - arcGraph a)]

theorem fderiv_circleFun (Q v : ℝ × ℝ × ℝ) :
    fderiv ℝ circleFun Q v = 2 * Q.1 * v.1 + 2 * Q.2.1 * v.2.1 := by
  have h1 : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) Q :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun P : ℝ × ℝ × ℝ => P.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) Q :=
    hasFDerivAt_fst.comp Q hasFDerivAt_snd
  have h : HasFDerivAt circleFun _ Q := ((h1.pow 2).add (h2.pow 2)).sub_const radiusSq
  rw [h.fderiv]
  simp

/-- At the ends the coframe is that of the collar. -/
theorem coframe_end {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t)
    (k : Fin (Fintype.card (Parallel single))) (s : ℝ) :
    PlaneLevel.coframe levelFun (alternatingCable unknotTube single k s, t) =
      collarCoframe (deriv (alternatingCable unknotTube single k) s) := by
  have hfun : (alternatingCable unknotTube single k : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun u => (radius * Real.cos u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (radius * Real.sin u) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext u
    rw [cable_apply]
    ext i
    fin_cases i <;> simp
  have hd : deriv (alternatingCable unknotTube single k) s =
      !₂[-(radius * Real.sin s), radius * Real.cos s, 0] := by
    rw [hfun, ((((Real.hasDerivAt_cos s).const_mul radius).smul_const _).fun_add
      (((Real.hasDerivAt_sin s).const_mul radius).smul_const _)).deriv]
    ext i
    fin_cases i <;> simp
  have hev : ∀ Q : ℝ × ℝ × ℝ, 1 / 2 < distSq (straight Q) →
      fderiv ℝ levelFun Q = fderiv ℝ circleFun Q := fun Q hQ => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [continuousAt_const.eventually_lt
      (contDiff_distSq.continuous.comp contDiff_straight.continuous).continuousAt hQ] with z hz
    exact levelFun_outer hz.le
  rw [hd, PlaneLevel.coframe, saddlePlaneCoord_apply]
  simp only [PlaneLevel.grad, hev _ (half_le_distSq ht _ _), fderiv_circleFun, cable_apply]
  rw [if_neg]
  · congr 1
    ext i
    fin_cases i <;> simp <;> ring
  · simp only [mul_one, mul_zero, add_zero, zero_add]
    intro h
    have := Real.sin_sq_add_cos_sq s
    simp [radius] at h
    rw [h.1, h.2] at this
    norm_num at this

/-- The cylinder over the parallel with a handle. -/
def cobordism : Knot.LinkCobordism (alternatingCable unknotTube single)
    (alternatingCable unknotTube single) where
  carrier := PlaneLevel.carrier levelFun
  coframe := PlaneLevel.coframe levelFun
  exists_chart' x hx := PlaneLevel.exists_chart contDiff_levelFun hx
    (fderiv_levelFun_ne_zero hx.2)
  isCompact' := by
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
      exact (isClosed_eq (contDiff_coord 2).continuous continuous_const).inter
        (isClosed_eq (contDiff_levelFun.continuous.comp
          ((contDiff_coord 0).continuous.prodMk
            ((contDiff_coord 1).continuous.prodMk continuous_snd))) continuous_const)
    · rintro ⟨x, t⟩ ⟨⟨h2, h⟩, ht⟩
      refine ⟨?_, ht⟩
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_distSq]
      simp only at h2 h
      simp only [distSq, h2]
      rcases le_or_gt (1 / 2) (distSq (straight (x 0, x 1, t))) with hN | hN
      · rw [levelFun_outer hN, circleFun] at h
        nlinarith [radiusSq_bounds.2]
      · simp only [distSq, straight] at hN
        have hg0 := arcGraph_le (x 0)
        have hg : arcGraph (x 0) ^ 2 ≤ 3 := by
          rw [arcGraph, neg_sq, Real.sq_sqrt (by linarith [cutSq_le (x 0), radiusSq_bounds.1])]
          have : 0 ≤ cutSq (x 0) := mul_nonneg (sq_nonneg _)
            (by linarith [Real.smoothTransition.le_one (x 0 ^ 2 - 1)])
          linarith [radiusSq_bounds.2]
        nlinarith [sq_nonneg (x 1 - 2 * arcGraph (x 0)), sq_nonneg (4 * (t - 1 / 2))]
  bottom' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => by
    rw [mem_cable_iff]
    show (x 2 = 0 ∧ levelFun (x 0, x 1, t) = 0) ↔ _
    rw [levelFun_outer (half_le_distSq (Or.inl ht) _ _).le, circleFun, sub_eq_zero],
    fun k s => coframe_end (Or.inl ht) k s⟩⟩
  top' := ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => by
    rw [mem_cable_iff]
    show (x 2 = 0 ∧ levelFun (x 0, x 1, t) = 0) ↔ _
    rw [levelFun_outer (half_le_distSq (Or.inr (by linarith)) _ _).le, circleFun, sub_eq_zero],
    fun k s => coframe_end (Or.inr (by linarith)) k s⟩⟩

/-- The points of the model ball as a set of space-time. -/
def modelBall : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}

theorem frontier_modelBall {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ frontier modelBall ↔ p ∈ modelBall ∧ (‖p.1‖ = 1 ∨ |p.2| = 1) := by
  have e : modelBall = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext q
    simp [modelBall, abs_le]
  rw [e, frontier_prod_eq, isClosed_Icc.closure_eq, isClosed_closedBall.closure_eq,
    frontier_closedBall _ one_ne_zero, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [mem_union, mem_prod, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff,
    mem_insert_iff, mem_singleton_iff, mem_Icc, abs_eq (zero_le_one (α := ℝ))]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by rw [h2]; norm_num⟩, Or.inr (Or.inr h2)⟩
    · exact ⟨⟨h1, by rw [h2]; norm_num⟩, Or.inr (Or.inl h2)⟩
    · exact ⟨⟨h1.le, h2⟩, Or.inl h1⟩
  · rintro ⟨⟨h1, h2⟩, h | h | h⟩
    · exact Or.inr ⟨h, h2⟩
    · exact Or.inl ⟨h1, Or.inr h⟩
    · exact Or.inl ⟨h1, Or.inl h⟩

/-- The point of the standard handle over a point of the punctured torus. -/
def toHandle (y : punctured) : EuclideanSpace ℝ (Fin 3) × ℝ := (toSpace (uninvert y.1.1), 0)

/-- The image of the punctured torus in space-time. -/
def toPiece (y : punctured) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  bendDiffeo (toSpace (uninvert y.1.1), 0)

theorem toSpace_sub_flatSpot (y : ℝ × ℝ × ℝ) :
    toSpace y - flatSpot = toSpace (y.1 - 2, y.2.1, y.2.2 - 1) := by
  ext i
  fin_cases i <;> simp [toSpace, flatSpot]

theorem norm_toSpace_sq (q : ℝ × ℝ × ℝ) : ‖toSpace q‖ ^ 2 = distSq q := by
  rw [norm_sq_eq_distSq]
  simp [toSpace]

theorem toSpace_uninvert (y : ℝ × ℝ × ℝ) :
    toSpace (uninvert y) = (10 * ‖toSpace y - flatSpot‖ ^ 2)⁻¹ • (toSpace y - flatSpot) := by
  rw [toSpace_sub_flatSpot, norm_toSpace_sq]
  ext i
  fin_cases i <;> simp [toSpace, uninvert, div_eq_inv_mul]

theorem toSpace_mem_flatTorus_iff (y : ℝ × ℝ × ℝ) : toSpace y ∈ flatTorus ↔ y ∈ torus := by
  show _ = _ ↔ torusFun y = 0
  simp [toSpace, torusFun, bump, sub_eq_zero]

theorem far_iff (y : ℝ × ℝ × ℝ) :
    1 / 10 ≤ ‖toSpace y - flatSpot‖ ↔
      1 / 100 ≤ (y.1 - 2) ^ 2 + y.2.1 ^ 2 + (y.2.2 - 1) ^ 2 := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), toSpace_sub_flatSpot, norm_toSpace_sq]
  norm_num [distSq]

/-- The standard handle is the inverted punctured torus. -/
theorem range_toHandle : Set.range toHandle = standardHandle := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨y, rfl⟩
    exact ⟨toSpace y.1.1, ⟨(toSpace_mem_flatTorus_iff _).2 y.1.2, (far_iff _).2 y.2⟩,
      Prod.ext (toSpace_uninvert _).symm rfl⟩
  · rintro _ ⟨v, ⟨hv, hd⟩, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q, toSpace q = v :=
      ⟨(v 0, v 1, v 2), by ext i; fin_cases i <;> simp [toSpace]⟩
    exact ⟨⟨⟨q, (toSpace_mem_flatTorus_iff q).1 hv⟩, (far_iff q).1 hd⟩,
      Prod.ext (toSpace_uninvert q) rfl⟩

theorem saddlePlaneCoord_bend (q : ℝ × ℝ × ℝ) :
    ((bendDiffeo (toSpace q, 0)).1 0, (bendDiffeo (toSpace q, 0)).1 1,
      (bendDiffeo (toSpace q, 0)).2) = bend q := by
  simp [bendDiffeo_apply, bendSpace, bend, toSpace]

theorem spot_dist_pos (y : punctured) :
    1 / 100 ≤ distSq (y.1.1.1 - 2, y.1.1.2.1, y.1.1.2.2 - 1) := by
  have h : (1 : ℝ) / 100 ≤ _ := y.2
  simpa [distSq] using h

theorem toPiece_mem (y : punctured) :
    toPiece y ∈ cobordism.carrier ∩ bendDiffeo '' modelBall := by
  have hd := spot_dist_pos y
  have hne : distSq (y.1.1.1 - 2, y.1.1.2.1, y.1.1.2.2 - 1) ≠ 0 := by linarith
  have hN : distSq (uninvert y.1.1) ≤ 1 := by
    rw [distSq_uninvert, div_le_one (by linarith)]
    linarith
  refine ⟨⟨by simp [toPiece, bendDiffeo_apply, bendSpace], ?_⟩,
    ⟨_, ⟨?_, by simp⟩, rfl⟩⟩
  · rw [toPiece, saddlePlaneCoord_bend, levelFun_eq_zero_iff hN]
    refine ⟨?_, by rw [invert_uninvert hne]; exact y.1.2⟩
    rw [distSq_uninvert]
    positivity
  · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_distSq]
    simpa [toSpace] using hN

theorem toPiece_surjective {w : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hw : w ∈ cobordism.carrier ∩ bendDiffeo '' modelBall) : ∃ y, toPiece y = w := by
  obtain ⟨⟨h2, h⟩, hb⟩ := hw
  obtain ⟨hn, -⟩ := mem_image_bendDiffeo.1 hb
  set q := straight (w.1 0, w.1 1, w.2) with hq
  have hN : distSq q ≤ 1 := distSq_straight_le_one.2 hn
  rw [show (w.1 0, w.1 1, w.2) = bend q from (bend_straight _).symm,
    levelFun_eq_zero_iff hN] at h
  have hp : (⟨invert q, h.2⟩ : torus) ∈ punctured := by
    show (1 : ℝ) / 100 ≤ _
    rw [spot_dist_invert, div_le_div_iff₀ (by norm_num)
      (by have := (distSq_nonneg q).lt_of_ne (Ne.symm h.1); positivity)]
    linarith
  refine ⟨⟨⟨invert q, h.2⟩, hp⟩, ?_⟩
  show bendDiffeo (toSpace (uninvert (invert q)), 0) = w
  rw [uninvert_invert h.1]
  refine Eq.trans ?_ (bendSpace_straightSpace w)
  show bendSpace _ = bendSpace _
  refine congrArg bendSpace (Prod.ext ?_ h2.symm)
  rw [hq, straight_coord]
  ext i
  fin_cases i <;> simp [toSpace]

theorem continuous_toPiece : Continuous toPiece := by
  have hΔ : ∀ y : punctured, 10 * distSq (y.1.1.1 - 2, y.1.1.2.1, y.1.1.2.2 - 1) ≠ 0 :=
    fun y => by have := spot_dist_pos y; linarith
  have h0 : Continuous fun y : punctured => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hd : Continuous fun y : punctured =>
      10 * distSq (y.1.1.1 - 2, y.1.1.2.1, y.1.1.2.2 - 1) :=
    continuous_const.mul (contDiff_distSq.continuous.comp
      (((continuous_fst.comp h0).sub continuous_const).prodMk
        ((continuous_fst.comp (continuous_snd.comp h0)).prodMk
          ((continuous_snd.comp (continuous_snd.comp h0)).sub continuous_const))))
  have hu : Continuous fun y : punctured => uninvert y.1.1 :=
    (((continuous_fst.comp h0).sub continuous_const).div hd hΔ).prodMk
      (((continuous_fst.comp (continuous_snd.comp h0)).div hd hΔ).prodMk
        (((continuous_snd.comp (continuous_snd.comp h0)).sub continuous_const).div hd hΔ))
  have hs : Continuous toSpace := by
    unfold toSpace
    fun_prop
  exact contDiff_bendSpace.continuous.comp ((hs.comp hu).prodMk continuous_const)

theorem toPiece_injective : Function.Injective toPiece := by
  intro y y' h
  have h1 := congrArg Prod.fst (bendDiffeo.injective h)
  have h2 : uninvert y.1.1 = uninvert y'.1.1 :=
    Prod.ext (by simpa [toSpace] using congrArg (fun v => v 0) h1)
      (Prod.ext (by simpa [toSpace] using congrArg (fun v => v 1) h1)
        (by simpa [toSpace] using congrArg (fun v => v 2) h1))
  have h3 := congrArg invert h2
  rw [invert_uninvert (by linarith [spot_dist_pos y]),
    invert_uninvert (by linarith [spot_dist_pos y'])] at h3
  exact Subtype.ext (Subtype.ext h3)

/-- **A cylinder with a handle.**  The surface is the cylinder over the parallel with a handle in
the bent ball. -/
theorem isHandledCylinder_cobordism :
    IsHandledCylinder unknotTube single theParallel cobordism := by
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 3) × ℝ,
      w.1 ∈ (alternatingCable unknotTube single).carrier ↔
        w.1 2 = 0 ∧ circleFun (w.1 0, w.1 1, w.2) = 0 := fun w => by
    rw [mem_cable_iff, circleFun, sub_eq_zero]
  refine ⟨bendDiffeo, fun p hp => ?_, ?_, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨hn, -⟩ := hp
    have h1 : |p.1 1| ≤ 1 := (PiLp.norm_apply_le p.1 1).trans hn
    obtain ⟨l, r⟩ := abs_le.1 h1
    simp only [bendDiffeo_apply, bendSpace]
    constructor <;> linarith
  · ext w
    constructor
    · rintro ⟨hb, hf⟩
      obtain ⟨hn, -⟩ := mem_image_bendDiffeo.1 hb
      obtain ⟨h2, hc⟩ := (hmem w).1 hf
      rw [circleFun_eq_zero_iff (distSq_straight_le_one.2 hn)] at hc
      refine mem_image_bendDiffeo.2 ⟨hn, ?_, h2⟩
      simpa [straightSpace, straight] using hc
    · intro hd
      obtain ⟨hn, hz, hs⟩ := mem_image_bendDiffeo.1 hd
      refine ⟨mem_image_bendDiffeo.2 ⟨hn, by rw [hs]; norm_num⟩, (hmem w).2 ⟨hs, ?_⟩⟩
      rw [circleFun_eq_zero_iff (distSq_straight_le_one.2 hn)]
      simpa [straightSpace, straight] using hz
  · obtain ⟨hn, hz, hs⟩ := hp
    rw [mem_range_parallel_iff, hmem]
    refine ⟨by simpa [bendDiffeo_apply, bendSpace] using hs, ?_⟩
    have h0 : straightSpace (bendDiffeo p) = p := straightSpace_bendSpace p
    rw [circleFun_eq_zero_iff (distSq_straight_le_one.2 (by rw [h0]; exact hn)), straight_coord,
      h0]
    exact hz
  · ext w
    refine and_congr_left fun hb => ?_
    show (w.1 2 = 0 ∧ levelFun (w.1 0, w.1 1, w.2) = 0) ↔ _
    rw [mem_ofPred_eq, hmem]
    refine and_congr_right fun h2 => ?_
    have hN : ¬ distSq (straight (w.1 0, w.1 1, w.2)) ≤ 1 := fun h =>
      hb (mem_image_bendDiffeo.2 ⟨distSq_straight_le_one.1 h,
        by simp [straightSpace, h2]⟩)
    rw [levelFun_outer (by linarith)]
  · change cobordism.carrier ∩ bendDiffeo '' modelBall = bendDiffeo '' standardHandle
    rw [← range_toHandle, ← Set.range_comp]
    exact Set.eq_of_subset_of_subset (fun w hw => toPiece_surjective hw)
      (range_subset_iff.2 toPiece_mem)

/-- The standard handle lies in the slice of the model ball. -/
theorem standardHandle_subset : standardHandle ⊆ modelBall ∩ {p | p.2 = 0} := by
  rw [← range_toHandle, range_subset_iff]
  intro y
  obtain ⟨-, q, hq, e⟩ := toPiece_mem y
  rw [bendDiffeo.injective e] at hq
  exact ⟨hq, rfl⟩

/-- The standard handle meets the boundary of the ball in the equator. -/
theorem standardHandle_inter_frontier :
    standardHandle ∩ frontier modelBall = {p | ‖p.1‖ = 1 ∧ p.1 2 = 0 ∧ p.2 = 0} := by
  ext p
  rw [mem_inter_iff, frontier_modelBall, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, -, hor⟩
    obtain ⟨v, ⟨hv, hd⟩, rfl⟩ := hp
    have hn : ‖(10 * ‖v - flatSpot‖ ^ 2)⁻¹ • (v - flatSpot)‖ = 1 :=
      hor.resolve_right (by simp)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)] at hn
    have h0 : (0 : ℝ) < ‖v - flatSpot‖ := by linarith
    have h1 : ‖v - flatSpot‖ = 1 / 10 := by
      field_simp at hn
      linarith
    obtain ⟨q, rfl⟩ : ∃ q, toSpace q = v :=
      ⟨(v 0, v 1, v 2), by ext i; fin_cases i <;> simp [toSpace]⟩
    have h2 := congrArg (· ^ 2) h1
    simp only [toSpace_sub_flatSpot, norm_toSpace_sq, distSq] at h2
    have h3 := torusFun_eq_of_near (y := q) (by linarith)
    rw [(toSpace_mem_flatTorus_iff q).1 hv] at h3
    have hz : q.2.2 = 1 := by
      rcases sq_eq_one_iff.1 (by linarith : q.2.2 ^ 2 = 1) with e | e
      · exact e
      · rw [e] at h2; nlinarith [sq_nonneg (q.1 - 2), sq_nonneg q.2.1]
    refine ⟨?_, ?_, rfl⟩
    · show ‖_ • _‖ = 1
      rw [h1, norm_smul, h1]
      norm_num
    · simp [toSpace, flatSpot, hz]
  · rintro ⟨hn, h2, hs⟩
    obtain ⟨x, t⟩ := p
    obtain rfl : t = 0 := hs
    refine ⟨⟨flatSpot + (1 / 10 : ℝ) • x, ⟨?_, ?_⟩, ?_⟩, ⟨hn.le, by simp⟩, Or.inl hn⟩
    · have hx := norm_sq_eq_distSq x
      rw [show ‖x‖ = 1 from hn] at hx
      simp only at h2
      simp only [distSq, h2] at hx
      obtain ⟨q, hq⟩ : ∃ q, toSpace q = flatSpot + (1 / 10 : ℝ) • x :=
        ⟨(2 + x 0 / 10, x 1 / 10, 1), by
          ext i; fin_cases i <;> simp [toSpace, flatSpot, h2] <;> ring⟩
      rw [← hq, toSpace_mem_flatTorus_iff]
      have e := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hq
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      simp [toSpace, flatSpot, h2] at e0 e1 e2
      show torusFun q = 0
      rw [torusFun_eq_of_near, e2]
      · norm_num
      · rw [e0, e1, e2]
        nlinarith
    · rw [add_sub_cancel_left, norm_smul, show ‖x‖ = 1 from hn]
      norm_num
    · refine Prod.ext ?_ rfl
      show (10 * ‖flatSpot + (1 / 10 : ℝ) • x - flatSpot‖ ^ 2)⁻¹ • _ = x
      rw [add_sub_cancel_left, norm_smul, show ‖x‖ = 1 from hn, smul_smul]
      norm_num

/-- The standard handle is connected. -/
theorem isConnected_standardHandle : IsConnected standardHandle := by
  have h := isConnected_punctured
  rw [isConnected_iff_connectedSpace] at h
  rw [← range_toHandle]
  refine isConnected_range ?_
  exact (contDiff_straightSpace.continuous.comp continuous_toPiece).congr fun y =>
    straightSpace_bendSpace _

/-- The standard handle has the Euler characteristic of a punctured torus. -/
theorem eulerCharacteristic_standardHandle :
    AlgebraicTopology.eulerCharacteristic standardHandle = -1 := by
  have : CompactSpace punctured := isCompact_iff_compactSpace.1 isClosed_punctured.isCompact
  have hr : Set.range toPiece = bendDiffeo '' standardHandle := by
    rw [← range_toHandle, ← Set.range_comp]
    rfl
  have e : punctured ≃ₜ ↥(bendDiffeo '' standardHandle) :=
    (continuous_toPiece.subtype_mk fun y => hr ▸ mem_range_self y).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun y => (⟨toPiece y, hr ▸ mem_range_self y⟩ : ↥(bendDiffeo '' standardHandle)))
        ⟨fun y y' h => toPiece_injective (congrArg Subtype.val h),
          fun ⟨w, hw⟩ => (hr.symm.subset hw).imp fun y h => Subtype.ext h⟩)
  exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (e.trans (bendDiffeo.toHomeomorph.image standardHandle).symm).symm).trans
    eulerCharacteristic_punctured

/-- The cylinder over a parallel with a handle exists. -/
theorem exists_isHandledCylinder :
    ∃ S, IsHandledCylinder unknotTube single theParallel S :=
  ⟨cobordism, isHandledCylinder_cobordism⟩

end FoamCat.KirbyColour.HandledUnknot

end
