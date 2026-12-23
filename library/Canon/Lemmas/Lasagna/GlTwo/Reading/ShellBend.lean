/-
Times and factors between those of the reading of a shell and those of the view of a ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellFamily
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellFrame
import Canon.Lemmas.Lasagna.GlTwo.Twist.Squeeze
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The bend of a shell into the view of a ball

Over the height of the place the reading of a shell, rescaled, and the straightened view of the
concentric ball both give a time and a factor of space.  Their convex combinations are regular in
a narrow cone over the place: near the place the factor is that of the radial blend, at
nonnegative heights it is constant and in between the times rise wherever they are not at a time
of rest.

## Main definitions and results

* `Lasagna.GlTwo.ShellWidths.viewTime`: the time of the view.
* `ShellWidths.bendFactor`, `ShellWidths.bendPlace`, `ShellWidths.bendTime`: the combinations.
* `ShellWidths.exists_bend_regular`: they are regular in a narrow cone.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem contDiff_pushProfile (δ : ℝ) : ContDiff ℝ ∞ (pushProfile δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

/-- The factor that matches the shell scaled to the place with the view near it. -/
def bendStretch : ℝ := (centreRate * (1 + √2) * -centreHeight)⁻¹

theorem bendStretch_pos : 0 < bendStretch :=
  inv_pos.2 (mul_pos (mul_pos centreRate_pos (by positivity)) (neg_pos.2 centreHeight_neg))

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} {h : IsShellOver E r S} (W : ShellWidths h)

namespace ShellWidths

include W

/-- The time of the straightened view pushed off the ball. -/
def viewTime (z : R3 × ℝ) : ℝ :=
  (r * pushProfile W.width ‖viewVec r W.radius z‖ - r) / (1 - r)

/-- The factor of space between the rescaled shell and the view. -/
def bendFactor (q : ℝ × (R3 × ℝ)) : ℝ :=
  (1 - q.1) * (bendStretch / shellScale (q.2.2 / -centreHeight)) +
    q.1 * viewFactor r W.radius q.2

/-- The point of space between them. -/
def bendPlace (q : ℝ × (R3 × ℝ)) : R3 := W.bendFactor q • q.2.1

/-- The time between them, the shell taking the heights from `-η`. -/
def bendTime (η : ℝ) (q : ℝ × (R3 × ℝ)) : ℝ :=
  (1 - q.1) * shellTime (q.2.2 / η) + q.1 * W.viewTime q.2

omit W in
theorem ne_place_of_lt {z : R3 × ℝ} (ht : centreHeight < z.2) : z ≠ ((0 : R3), centreHeight) :=
  fun e => ht.ne' (congrArg Prod.snd e)

/-- At nonnegative heights the view is the point itself, one time later. -/
theorem view_of_nonneg {z : R3 × ℝ} (hz : 0 ≤ z.2) :
    viewFactor r W.radius z = 1 ∧ W.viewTime z = 1 := by
  have hr := h.radius_pos
  have hw : viewWeight W.radius z = 1 := viewWeight_of_nonneg W.radius_pos W.radius_le_depth' hz
  have hp : pressTime z.2 = 0 := pressTime_of_nonneg hz
  have hD : modelDenom z = ‖z.1‖ ^ 2 + 1 := by simp [modelDenom, hp]
  have hside : viewSide r W.radius z = 2 / (r * (‖z.1‖ ^ 2 + 1)) := by
    simp [viewSide, hw, hD]
  have hdown : viewDown r W.radius z = (‖z.1‖ ^ 2 - 1) / (r * (‖z.1‖ ^ 2 + 1)) := by
    simp [viewDown, hw, modelDown, hD, hp]
    rw [div_div, mul_comm r]
  have hn : ‖viewVec r W.radius z‖ = r⁻¹ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.2 hr.le), norm_viewVec_sq, hside, hdown]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [viewFactor, hn, hside, hdown]
    field_simp
    ring
  · have hle : 1 + W.width ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by linarith [W.width_pos']) hr, ← one_div,
        le_div_iff₀ (by linarith [W.width_pos'])]
      nlinarith [W.width_lt', W.width_pos']
    rw [viewTime, hn, pushProfile_of_le W.width_pos' hle, mul_inv_cancel₀ hr.ne',
      div_self (sub_pos.2 h.radius_lt).ne']

theorem viewTime_mem (z : R3 × ℝ) : W.viewTime z ∈ Icc (0 : ℝ) 1 := by
  have hr := h.radius_pos
  have h1 := one_le_pushProfile W.width_pos' ‖viewVec r W.radius z‖
  have h2 : r * pushProfile W.width ‖viewVec r W.radius z‖ ≤ 1 := by
    rw [← le_div_iff₀' hr, one_div]
    exact (pushProfile_le W.width_pos' _).trans
      (max_le (one_le_inv_iff₀.2 ⟨hr, h.radius_lt.le⟩) (W.norm_viewVec_le z))
  exact ⟨div_nonneg (by nlinarith) (sub_pos.2 h.radius_lt).le,
    (div_le_one (sub_pos.2 h.radius_lt)).2 (by linarith)⟩

/-- The shell spot of a time of the view is the pushed radius. -/
theorem weight_viewTime (z : R3 × ℝ) :
    (1 - W.viewTime z) * r + W.viewTime z = r * pushProfile W.width ‖viewVec r W.radius z‖ := by
  have := (sub_pos.2 h.radius_lt).ne'
  rw [viewTime]
  field_simp
  ring

/-- Near the place the view is linear and its time is `0`. -/
theorem view_of_near {z : R3 × ℝ} (ht : centreHeight < z.2)
    (hn : 4 * ‖z - ((0 : R3), centreHeight)‖ ≤ W.radius) :
    viewDown r W.radius z < 0 ∧
      viewFactor r W.radius z = (√(‖z.1‖ ^ 2 + (centreRate * (z.2 - centreHeight)) ^ 2) +
        centreRate * (z.2 - centreHeight))⁻¹ ∧ W.viewTime z = 0 := by
  have hr := h.radius_pos
  set δ := z.2 - centreHeight
  have hδ : 0 < centreRate * δ := mul_pos centreRate_pos (sub_pos.2 ht)
  have hw : viewWeight W.radius z = 0 := viewWeight_of_le W.radius_pos hn
  have hside : viewSide r W.radius z = 1 / (2 * r) := by simp [viewSide, hw]
  have hdown : viewDown r W.radius z = -(centreRate * δ / (2 * r)) := by
    simp [viewDown, hw, δ]
    ring
  have hnorm : ‖viewVec r W.radius z‖ = √(‖z.1‖ ^ 2 + (centreRate * δ) ^ 2) / (2 * r) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity)),
      norm_viewVec_sq, hside, hdown, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨by rw [hdown]; exact neg_neg_of_pos (div_pos hδ (by positivity)), ?_, ?_⟩
  · rw [viewFactor, hnorm, hside, hdown, sub_neg_eq_add, ← add_div,
      div_div_div_cancel_right₀ (by positivity : 2 * r ≠ 0), one_div]
  · rw [viewTime, pushProfile_of_le_one W.width_pos'
      (by linarith [W.norm_viewVec_lt (z := z) (by rw [hw]; norm_num)]), mul_one, sub_self,
      zero_div]

/-- **Near the place the combination of factors is the radial blend.** -/
theorem bendPlace_of_near {σ : ℝ} {z : R3 × ℝ} (ht : centreHeight < z.2)
    (hn : 4 * ‖z - ((0 : R3), centreHeight)‖ ≤ W.radius)
    (hs : 8 * (z.2 - centreHeight) ≤ -centreHeight) :
    W.bendPlace (σ, z) = (1 + √2)⁻¹ • ((1 + σ * ((1 + √2) /
      (1 + √(1 + ‖(centreRate * (z.2 - centreHeight))⁻¹ • z.1‖ ^ 2)) - 1)) •
        (centreRate * (z.2 - centreHeight))⁻¹ • z.1) := by
  have hc := neg_pos.2 centreHeight_neg
  set δ := z.2 - centreHeight
  set a := centreRate * δ
  have ha : 0 < a := mul_pos centreRate_pos (sub_pos.2 ht)
  have hsc : shellScale (z.2 / -centreHeight) = δ / -centreHeight := by
    rw [shellScale_of_le (by rw [div_le_iff₀ hc]; linarith), div_add_one hc.ne', ← sub_eq_add_neg]
  have hsq : √(1 + ‖a⁻¹ • z.1‖ ^ 2) = √(‖z.1‖ ^ 2 + a ^ 2) / a := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos ha,
      show 1 + a⁻¹ ^ 2 * ‖z.1‖ ^ 2 = (‖z.1‖ ^ 2 + a ^ 2) / a ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have hK : bendStretch / (δ / -centreHeight) = ((1 + √2) * a)⁻¹ := by
    have := centreHeight_neg.ne
    have := centreRate_pos.ne'
    have hδ : δ ≠ 0 := (sub_pos.2 ht).ne'
    have : (0 : ℝ) < 1 + √2 := by positivity
    rw [bendStretch]
    simp only [a]
    field_simp
  rw [bendPlace, bendFactor, hsc, (W.view_of_near ht hn).2.1, hsq, smul_smul, smul_smul]
  congr 1
  rw [hK]
  show (1 - σ) * ((1 + √2) * a)⁻¹ + σ * (√(‖z.1‖ ^ 2 + a ^ 2) + a)⁻¹ = _
  have h2 : 0 < 1 + √2 := by positivity
  have h3 : 0 < √(‖z.1‖ ^ 2 + a ^ 2) + a := by positivity
  generalize √(‖z.1‖ ^ 2 + a ^ 2) = Q at h3 ⊢
  generalize 1 + √2 = P at h2 ⊢
  rw [show 1 + Q / a = (Q + a) / a by field_simp; ring]
  field_simp
  ring

theorem contDiffAt_viewNorm {z : R3 × ℝ} (ht : centreHeight < z.2)
    (hd : viewDown r W.radius z < 0) :
    ContDiffAt ℝ ∞ (fun z => ‖viewVec r W.radius z‖) z :=
  (contDiffAt_viewVec h.radius_pos W.radius_pos (ne_place_of_lt ht)).norm ℝ (viewVec_ne_zero hd)

/-- The region over the place where the view goes down. -/
def bendDom : Set (ℝ × (R3 × ℝ)) :=
  {q | centreHeight < q.2.2 ∧ viewDown r W.radius q.2 < 0}

theorem isOpen_bendDom : IsOpen W.bendDom := by
  have h1 : IsOpen {z : R3 × ℝ | centreHeight < z.2} := isOpen_lt continuous_const continuous_snd
  have h2 : ContinuousOn (viewDown r W.radius) {z : R3 × ℝ | centreHeight < z.2} := fun z hz =>
    (contDiffAt_viewDown W.radius_pos (ne_place_of_lt hz)).continuousAt.continuousWithinAt
  exact (h2.isOpen_inter_preimage h1 isOpen_Iio).preimage continuous_snd

theorem contDiffOn_bendFactor : ContDiffOn ℝ ∞ W.bendFactor W.bendDom := fun q hq => by
  have hc := neg_pos.2 centreHeight_neg
  have hp : 0 < shellScale (q.2.2 / -centreHeight) :=
    shellScale_pos (by rw [lt_div_iff₀ hc]; linarith [hq.1])
  have h1 : ContDiffAt ℝ ∞ (fun z : R3 × ℝ => viewFactor r W.radius z) q.2 :=
    (contDiffAt_viewSide h.radius_pos W.radius_pos (ne_place_of_lt hq.1)).div
      ((W.contDiffAt_viewNorm hq.1 hq.2).sub
        (contDiffAt_viewDown W.radius_pos (ne_place_of_lt hq.1)))
      (by linarith [norm_nonneg (viewVec r W.radius q.2), hq.2])
  have h2 : ContDiffAt ℝ ∞
      (fun q : ℝ × (R3 × ℝ) => bendStretch / shellScale (q.2.2 / -centreHeight)) q :=
    contDiffAt_const.div (contDiff_shellScale.contDiffAt.comp q
      ((contDiffAt_snd.comp q contDiffAt_snd).div_const _)) hp.ne'
  exact (((contDiffAt_const.sub contDiffAt_fst).mul h2).add
    (contDiffAt_fst.mul (h1.comp q contDiffAt_snd))).contDiffWithinAt

theorem contDiffOn_bendPlace : ContDiffOn ℝ ∞ W.bendPlace W.bendDom :=
  W.contDiffOn_bendFactor.smul (contDiff_fst.comp contDiff_snd).contDiffOn

theorem contDiffOn_bendTime (η : ℝ) : ContDiffOn ℝ ∞ (W.bendTime η) W.bendDom := fun q hq => by
  have h1 : ContDiffAt ℝ ∞ W.viewTime q.2 :=
    ((contDiffAt_const.mul ((contDiff_pushProfile W.width).contDiffAt.comp q.2
      (W.contDiffAt_viewNorm hq.1 hq.2))).sub contDiffAt_const).div_const _
  exact (((contDiffAt_const.sub contDiffAt_fst).mul (contDiff_shellTime.contDiffAt.comp q
    ((contDiffAt_snd.comp q contDiffAt_snd).div_const η))).add
    (contDiffAt_fst.mul (h1.comp q contDiffAt_snd))).contDiffWithinAt

theorem bendTime_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (η : ℝ) (z : R3 × ℝ) :
    W.bendTime η (σ, z) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := shellTime_mem_Icc (z.2 / η)
  obtain ⟨b0, b1⟩ := W.viewTime_mem z
  obtain ⟨s0, s1⟩ := hσ
  constructor <;> simp only [bendTime] <;>
    nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 s1), mul_le_mul_of_nonneg_left b1 s0,
      mul_nonneg (sub_nonneg.2 s1) a0, mul_nonneg s0 b0]

/-- On the axis the view goes down above the place. -/
theorem viewDown_axis {t : ℝ} (ht : centreHeight < t) :
    viewDown r W.radius ((0 : R3), t) < 0 := by
  obtain ⟨e, a, C, he, -, -, h1, -⟩ :=
    exists_axialBounds h.radius_pos W.radius_pos W.radius_le_one'
  refine (h1 ((0 : R3), t) ht ?_).1
  rw [norm_zero]
  exact mul_pos he (lt_min (sub_pos.2 ht) one_pos)

/-- **On the axis the time of the view rises just where it is not `0`.** -/
theorem exists_deriv_viewTime {t : ℝ} (ht : centreHeight < t) (ht0 : t < 0) :
    ∃ b : ℝ, HasDerivAt (fun s => W.viewTime ((0 : R3), s)) b t ∧ 0 ≤ b ∧
      (0 < W.viewTime ((0 : R3), t) → 0 < b) := by
  have hr := h.radius_pos
  have hd := W.viewDown_axis ht
  set n : ℝ → ℝ := fun s => ‖viewVec r W.radius ((0 : R3), s)‖
  have hn : DifferentiableAt ℝ n t :=
    ((W.contDiffAt_viewNorm ht hd).differentiableAt (by simp)).comp t
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hT : (fun s => W.viewTime ((0 : R3), s)) =
      fun s => (r * pushProfile W.width (n s) - r) / (1 - r) := rfl
  rcases le_or_gt (n t) 1 with hle | hgt
  · have h0 : W.viewTime ((0 : R3), t) = 0 := by
      show (r * pushProfile W.width (n t) - r) / (1 - r) = 0
      rw [pushProfile_of_le_one W.width_pos' hle, mul_one, sub_self, zero_div]
    refine ⟨0, ?_, le_rfl, fun hp => absurd hp (by rw [h0]; exact lt_irrefl _)⟩
    have hmin : IsLocalMin (fun s => W.viewTime ((0 : R3), s)) t :=
      Eventually.of_forall fun s => h0.le.trans (W.viewTime_mem _).1
    have hD : DifferentiableAt ℝ (fun s => W.viewTime ((0 : R3), s)) t := by
      rw [hT]
      exact ((((contDiff_pushProfile W.width).differentiable (by simp) _).comp t hn).const_mul
        r).sub_const r |>.div_const _
    exact hmin.deriv_eq_zero ▸ hD.hasDerivAt
  · obtain ⟨c, hc, hp⟩ := exists_hasDerivAt_pressTime ht0
    have hev : n =ᶠ[𝓝 t] fun s => (1 + pressTime s) / (1 - pressTime s) / r := by
      filter_upwards [hn.continuousAt.eventually_const_lt hgt,
        Ioi_mem_nhds ht] with s hs hs'
      have hw : viewWeight W.radius ((0 : R3), s) = 1 := by
        by_contra hw
        linarith [W.norm_viewVec_lt hw, show 1 < ‖viewVec r W.radius ((0 : R3), s)‖ from hs]
      have hds := W.viewDown_axis hs'
      have hsq := norm_viewVec_sq (r := r) (ρ := W.radius) ((0 : R3), s)
      have hne : 0 < 1 - pressTime s := by linarith [pressTime_nonpos s]
      rw [norm_zero, mul_zero, zero_pow two_ne_zero, zero_add] at hsq
      rw [show n s = -viewDown r W.radius ((0 : R3), s) from
        (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 (hsq.trans (neg_sq _).symm), viewDown, hw]
      have hm : modelDown ((0 : R3), s) = -((1 + pressTime s) / (1 - pressTime s)) := by
        rw [modelDown, modelDenom]
        simp only [norm_zero, zero_pow two_ne_zero, zero_add]
        rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (by linarith)) hne.ne']
        ring
      rw [hm]
      ring
    have hτ : 0 < 1 - pressTime t := by linarith [pressTime_nonpos t]
    have hnd : HasDerivAt n (2 * c / (1 - pressTime t) ^ 2 / r) t :=
      ((((hp.const_add 1).div (hp.const_sub 1) hτ.ne').div_const r).congr_deriv
        (by ring)).congr_of_eventuallyEq hev
    have hπ : HasDerivAt (pushProfile W.width) (deriv (pushProfile W.width) (n t)) (n t) :=
      ((contDiff_pushProfile W.width).differentiable (by simp) _).hasDerivAt
    have hb : 0 < r * (deriv (pushProfile W.width) (n t) * (2 * c / (1 - pressTime t) ^ 2 / r)) /
        (1 - r) :=
      div_pos (mul_pos hr (mul_pos (deriv_pushProfile_pos W.width_pos' hgt)
        (div_pos (div_pos (by linarith) (pow_pos hτ 2)) hr))) (sub_pos.2 h.radius_lt)
    exact ⟨_, hT ▸ (((hπ.comp t hnd).const_mul r).sub_const r).div_const (1 - r), hb.le,
      fun _ => hb⟩

omit W in
/-- The horizontal part of a derivative is that of the slice. -/
theorem injective_slice {f : ℝ × (R3 × ℝ) → R3} {g : R3 → R3} {σ t : ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f (σ, (x, t))) (hg : ∀ᶠ y in 𝓝 x, f (σ, (y, t)) = g y)
    (hi : Injective (fderiv ℝ g x)) :
    Injective fun a : R3 => fderiv ℝ f (σ, (x, t)) (0, (a, 0)) := by
  have h2 : HasFDerivAt g _ x := (hf.hasFDerivAt.comp x ((hasFDerivAt_const σ x).prodMk
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))).congr_of_eventuallyEq
      (hg.mono fun y hy => hy.symm)
  rw [h2.fderiv] at hi
  exact hi

omit W in
theorem injective_fderiv_smul {a : ℝ} (ha : a ≠ 0) (x : R3) :
    Injective (fderiv ℝ (fun y : R3 => a • y) x) := by
  rw [show fderiv ℝ (fun y : R3 => a • y) x = a • ContinuousLinearMap.id ℝ R3 from
    ((hasFDerivAt_id x).const_smul a).fderiv]
  exact fun u v e => smul_right_injective R3 ha e

/-- On the axis the combinations are regular. -/
theorem injective_axis {η : ℝ} (hη : 0 < η)
    (hpos : ∀ t ∈ Icc (-η) 0, 0 < W.viewTime ((0 : R3), t)) {σ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (ht : centreHeight < t) (ht0 : t ≤ 0) :
    (W.bendTime η (σ, ((0 : R3), t)) ∈ productTimes S ∧
      Injective fun a : R3 => fderiv ℝ W.bendPlace (σ, ((0 : R3), t)) (0, (a, 0))) ∨
    Injective fun v : R3 × ℝ => fderiv ℝ (fun q => (W.bendPlace q, W.bendTime η q))
      (σ, ((0 : R3), t)) (0, v) := by
  obtain ⟨s0, s1⟩ := hσ
  set q : ℝ × (R3 × ℝ) := (σ, ((0 : R3), t))
  have hq : q ∈ W.bendDom := ⟨ht, W.viewDown_axis ht⟩
  have hA : 0 < W.bendFactor q := by
    have h1 : 0 < bendStretch / shellScale (t / -centreHeight) :=
      div_pos bendStretch_pos (shellScale_pos (by
        rw [lt_div_iff₀ (neg_pos.2 centreHeight_neg)]; linarith))
    have h2 := viewFactor_pos (ρ := W.radius) h.radius_pos hq.2
    rcases s1.eq_or_lt with e | hlt
    · simp [bendFactor, q, e, h2]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) h1) (mul_nonneg s0 h2.le)
  have hfA : HasFDerivAt W.bendFactor (fderiv ℝ W.bendFactor q) q :=
    ((W.contDiffOn_bendFactor.contDiffAt (W.isOpen_bendDom.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  have hY : HasFDerivAt W.bendPlace _ q :=
    hfA.smul ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
  have hYv : ∀ v : R3 × ℝ, fderiv ℝ W.bendPlace q (0, v) = W.bendFactor q • v.1 := fun v => by
    rw [hY.fderiv]
    simp [q]
  have hi : Injective fun a : R3 => fderiv ℝ W.bendPlace q (0, (a, 0)) := fun u v e =>
    smul_right_injective R3 hA.ne' ((hYv (u, 0)).symm.trans (e.trans (hYv (v, 0))))
  rcases ht0.eq_or_lt with e | ht0
  · refine Or.inl ⟨?_, hi⟩
    have e2 : W.bendTime η q = 1 := by
      show (1 - σ) * shellTime (t / η) + σ * W.viewTime ((0 : R3), t) = 1
      rw [(W.view_of_nonneg (z := ((0 : R3), t)) e.ge).2,
        shellTime_of_ge (by simp [e]; norm_num)]
      ring
    rw [e2]
    exact one_mem_productTimes S
  obtain ⟨b, hb, hb0, hbp⟩ := W.exists_deriv_viewTime ht ht0
  set a := deriv shellTime (t / η) / η
  have ha : 0 ≤ a := div_nonneg (deriv_shellTime_nonneg _) hη.le
  by_cases hp : 0 < (1 - σ) * a + σ * b
  · refine Or.inr fun u v e => ?_
    have hT : HasFDerivAt (W.bendTime η) (fderiv ℝ (W.bendTime η) q) q :=
      (((W.contDiffOn_bendTime η).contDiffAt (W.isOpen_bendDom.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => W.bendTime η (σ, ((0 : R3), s)))
        ((1 - σ) * a + σ * b) t :=
      (((((contDiff_shellTime.differentiable (by simp) (t / η)).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const η)).const_mul (1 - σ))).add (hb.const_mul σ)).congr_deriv
          (by simp [a]; exact Or.inl (div_eq_mul_inv _ _).symm)
    have hTt : fderiv ℝ (W.bendTime η) q (0, ((0 : R3), 1)) = (1 - σ) * a + σ * b := by
      have h' : HasDerivAt (fun s : ℝ => W.bendTime η (σ, ((0 : R3), s)))
          (fderiv ℝ (W.bendTime η) q (0, ((0 : R3), 1))) t :=
        hT.comp_hasDerivAt t (f := fun s : ℝ => ((σ, ((0 : R3), s)) : ℝ × (R3 × ℝ)))
          ((hasDerivAt_const t σ).prodMk ((hasDerivAt_const t (0 : R3)).prodMk (hasDerivAt_id t)))
      exact h'.unique hline
    simp only [(hY.differentiableAt.hasFDerivAt.prodMk hT).fderiv,
      ContinuousLinearMap.prod_apply, Prod.mk.injEq, hYv] at e
    have e1 : u.1 = v.1 := smul_right_injective R3 hA.ne' e.1
    have e2 : (u.2 - v.2) * ((1 - σ) * a + σ * b) = 0 := by
      have hd : ((0 : ℝ), u) - ((0 : ℝ), v) = (u.2 - v.2) • ((0 : ℝ), ((0 : R3), (1 : ℝ))) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [e1]
      have := congrArg (fderiv ℝ (W.bendTime η) q) hd
      rw [map_sub, map_smul, hTt, e.2, sub_self] at this
      exact this.symm
    exact Prod.ext e1 (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right hp.ne'))
  refine Or.inl ⟨?_, hi⟩
  show (1 - σ) * shellTime (t / η) + σ * W.viewTime ((0 : R3), t) ∈ productTimes S
  have h1 : (1 - σ) * a = 0 ∧ σ * b = 0 := by
    have := mul_nonneg (sub_nonneg.2 s1) ha
    have := mul_nonneg s0 hb0
    constructor <;> linarith [not_lt.1 hp]
  rcases s1.eq_or_lt with e | hlt
  · have hb' : b = 0 := by simpa [e] using h1.2
    rw [e, sub_self, zero_mul, zero_add, one_mul,
      le_antisymm (not_lt.1 fun hh => (hbp hh).ne' hb') (W.viewTime_mem _).1]
    exact zero_mem_productTimes S
  have hrest : t / η ≤ -21 / 32 ∨ -3 / 32 ≤ t / η := by
    refine (deriv_shellTime_ne_or _).resolve_left (not_not.2 ?_)
    have := (mul_eq_zero.1 h1.1).resolve_left (sub_pos.2 hlt).ne'
    simpa [a, hη.ne'] using this
  rcases s0.eq_or_lt with e | h0
  · rw [← e, sub_zero, zero_mul, add_zero, one_mul]
    rcases hrest with hh | hh
    · rw [shellTime_of_le hh]; exact zero_mem_productTimes S
    · rw [shellTime_of_ge hh]; exact one_mem_productTimes S
  have hb' : b = 0 := (mul_eq_zero.1 h1.2).resolve_left h0.ne'
  have hv : W.viewTime ((0 : R3), t) = 0 :=
    le_antisymm (not_lt.1 fun hh => (hbp hh).ne' hb') (W.viewTime_mem _).1
  rcases hrest with hh | hh
  · rw [shellTime_of_le hh, hv, mul_zero, mul_zero, add_zero]
    exact zero_mem_productTimes S
  · refine absurd hv (hpos t ⟨?_, ht0.le⟩).ne'
    rw [le_div_iff₀ hη] at hh
    linarith

/-- **In a narrow cone over the place the combinations are regular.** -/
theorem exists_bend_regular {η δ₀ : ℝ} (hη : 0 < η)
    (hpos : ∀ t ∈ Icc (-η) 0, 0 < W.viewTime ((0 : R3), t)) (hδ₀ : 0 < δ₀)
    (hδc : 8 * δ₀ ≤ -centreHeight) (hδρ : 4 * δ₀ ≤ W.radius)
    (hδk : 4 * (centreRate * δ₀) ≤ W.radius) (hδη : 32 * (centreHeight + δ₀) ≤ -21 * η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, ∀ z : R3 × ℝ, centreHeight < z.2 →
      ‖z.1‖ < ε * min (z.2 - centreHeight) 1 →
      (W.bendTime η (Real.smoothTransition u, z) ∈ productTimes S ∧
        Injective fun a : R3 =>
          fderiv ℝ W.bendPlace (Real.smoothTransition u, z) (0, (a, 0))) ∨
      Injective fun v : R3 × ℝ => fderiv ℝ (fun q => (W.bendPlace q, W.bendTime η q))
        (Real.smoothTransition u, z) (0, v) := by
  obtain ⟨e, a₀, C, he, -, -, hcone, -⟩ :=
    exists_axialBounds h.radius_pos W.radius_pos W.radius_le_one'
  obtain ⟨Φ, φ, -, -, -, hφ, -, -, -, hφi, hφe, -⟩ := exists_radialBlend
  set G : ℝ × (R3 × ℝ) → R3 × ℝ := fun q => (W.bendPlace q, W.bendTime η q)
  have hG : ContDiffOn ℝ ∞ G W.bendDom := W.contDiffOn_bendPlace.prodMk (W.contDiffOn_bendTime η)
  set ι : R3 × ℝ →L[ℝ] ℝ × (R3 × ℝ) := ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ)
  set O := (W.bendDom ∩ W.bendTime η ⁻¹' productTimes S) ∩
      (fun q => (fderiv ℝ W.bendPlace q).comp (ι.comp (ContinuousLinearMap.inl ℝ R3 ℝ))) ⁻¹'
        {f | Injective f} ∪
    W.bendDom ∩ (fun q => (fderiv ℝ G q).comp ι) ⁻¹' {f | Injective f}
  have hO : IsOpen O := by
    refine IsOpen.union ?_ ?_
    · refine ContinuousOn.isOpen_inter_preimage ?_
        ((W.contDiffOn_bendTime η).continuousOn.isOpen_inter_preimage W.isOpen_bendDom
          (isOpen_productTimes S)) ContinuousLinearMap.isOpen_injective
      exact ((W.contDiffOn_bendPlace.continuousOn_fderiv_of_isOpen W.isOpen_bendDom
        (by simp)).mono inter_subset_left).clm_comp continuousOn_const
    · exact ((hG.continuousOn_fderiv_of_isOpen W.isOpen_bendDom (by simp)).clm_comp
        continuousOn_const).isOpen_inter_preimage W.isOpen_bendDom
          ContinuousLinearMap.isOpen_injective
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({(0 : R3)} ×ˢ Icc (centreHeight + δ₀) 0)) :=
    isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)
  obtain ⟨ν, hν, hνO⟩ := hK.exists_thickening_subset_open hO fun q hq => by
    obtain ⟨σ, x, t⟩ := q
    obtain ⟨hσ, hx, ht⟩ := hq
    obtain rfl : x = 0 := hx
    have ht' : centreHeight < t := by
      linarith [show centreHeight + δ₀ ≤ t from ht.1]
    have hm : ((σ, ((0 : R3), t)) : ℝ × (R3 × ℝ)) ∈ W.bendDom := ⟨ht', W.viewDown_axis ht'⟩
    rcases W.injective_axis hη hpos hσ ht' ht.2 with ⟨h1, h2⟩ | h2
    · exact Or.inl ⟨⟨hm, h1⟩, h2⟩
    · exact Or.inr ⟨hm, h2⟩
  refine ⟨min (min e ν) centreRate, lt_min (lt_min he hν) centreRate_pos, fun u z ht hx => ?_⟩
  set σ := Real.smoothTransition u
  have hσ : σ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set m := min (z.2 - centreHeight) 1
  have hm : 0 < m := lt_min (sub_pos.2 ht) one_pos
  have hxe : ‖z.1‖ < e * m := hx.trans_le (by
    gcongr; exact (min_le_left _ _).trans (min_le_left _ _))
  have hxν : ‖z.1‖ < ν * m := hx.trans_le (by
    gcongr; exact (min_le_left _ _).trans (min_le_right _ _))
  have hxk : ‖z.1‖ < centreRate * m := hx.trans_le (by gcongr; exact min_le_right _ _)
  have hmem : (σ, z) ∈ W.bendDom := ⟨ht, (hcone z ht hxe).1⟩
  have hdiff : DifferentiableAt ℝ W.bendPlace (σ, z) :=
    (W.contDiffOn_bendPlace.contDiffAt (W.isOpen_bendDom.mem_nhds hmem)).differentiableAt (by simp)
  obtain ⟨x, t⟩ := z
  change centreHeight < t at ht
  rcases le_or_gt (t - centreHeight) δ₀ with hnear | hfar
  · -- near the place
    set δ := t - centreHeight
    have hd : 0 < δ := sub_pos.2 ht
    have ha : 0 < centreRate * δ := mul_pos centreRate_pos hd
    have hxk' : ‖x‖ < centreRate * δ :=
      hxk.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) centreRate_pos.le)
    have hnb : ∀ y : R3, ‖y‖ < centreRate * δ →
        4 * ‖((y, t) : R3 × ℝ) - ((0 : R3), centreHeight)‖ ≤ W.radius := fun y hy => by
      rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, Real.norm_of_nonneg hd.le]
      rcases max_choice ‖y‖ δ with e | e <;> rw [e]
      · nlinarith [mul_le_mul_of_nonneg_left hnear centreRate_pos.le]
      · linarith
    refine Or.inl ⟨?_, injective_slice hdiff
      (g := fun y => (1 + √2)⁻¹ • φ u ((centreRate * δ)⁻¹ • y)) ?_ ?_⟩
    · have hs : shellTime (t / η) = 0 :=
        shellTime_of_le (by rw [div_le_iff₀ hη]; linarith)
      show (1 - σ) * shellTime (t / η) + σ * W.viewTime (x, t) ∈ productTimes S
      rw [hs, (W.view_of_near ht (hnb x hxk')).2.2, mul_zero, mul_zero, add_zero]
      exact zero_mem_productTimes S
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxk'] with y hy
      rw [hφe u _ (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha, mul_one]
        exact le_of_lt hy)]
      exact W.bendPlace_of_near ht (hnb y hy) (by show 8 * δ ≤ _; linarith)
    · have hd' : DifferentiableAt ℝ (φ u) ((centreRate * δ)⁻¹ • x) :=
        ((hφ.differentiable (by simp)) _).comp _
          ((differentiableAt_const u).prodMk differentiableAt_id)
      have hh : HasFDerivAt (fun y => (1 + √2)⁻¹ • φ u ((centreRate * δ)⁻¹ • y)) _ x :=
        (hd'.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (centreRate * δ)⁻¹)).const_smul
          (1 + √2)⁻¹
      rw [hh.fderiv]
      intro a b hab
      exact smul_right_injective R3 (inv_ne_zero ha.ne')
        (hφi u _ (smul_right_injective R3 (inv_ne_zero (by positivity : (1 + √2) ≠ 0)) hab))
  rcases le_or_gt 0 t with hpos' | hneg
  · -- at nonnegative heights
    have hs : shellScale (t / -centreHeight) = 1 :=
      shellScale_of_ge (le_trans (by norm_num) (div_nonneg hpos' (neg_pos.2 centreHeight_neg).le))
    refine Or.inl ⟨?_, injective_slice hdiff
      (g := fun y => ((1 - σ) * bendStretch + σ) • y) ?_ ?_⟩
    · show (1 - σ) * shellTime (t / η) + σ * W.viewTime (x, t) ∈ productTimes S
      rw [shellTime_of_ge (le_trans (by norm_num) (div_nonneg hpos' hη.le)),
        (W.view_of_nonneg (z := (x, t)) hpos').2]
      convert one_mem_productTimes S using 1
      ring
    · refine Eventually.of_forall fun y => ?_
      show W.bendFactor (σ, (y, t)) • y = _
      rw [bendFactor, hs, (W.view_of_nonneg (z := (y, t)) hpos').1]
      simp
    · refine injective_fderiv_smul (ne_of_gt ?_) x
      rcases hσ.2.eq_or_lt with e | hlt
      · simp [e]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) bendStretch_pos) hσ.1
  -- in between
  have hin : ((σ, (x, t)) : ℝ × (R3 × ℝ)) ∈ O := hνO (mem_thickening_iff.2
    ⟨(σ, ((0 : R3), t)), ⟨hσ, rfl, by linarith, hneg.le⟩, by
      simp only [Prod.dist_eq, dist_self, dist_zero_right]
      simpa [hν] using hxν.trans_le (mul_le_of_le_one_right hν.le (min_le_right _ _))⟩)
  rcases hin with ⟨⟨-, h1⟩, h2⟩ | ⟨-, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr h2

end ShellWidths

end Lasagna.GlTwo

end
