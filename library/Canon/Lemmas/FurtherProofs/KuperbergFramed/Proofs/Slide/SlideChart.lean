/-
A chart of the plane in which one circle is slid over another one.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FurtherNotions.KirbyFullness.SupportedBalls

/-!
# The chart of a handleslide in the plane

A pair of pants in normal form lies inside its outer circle and outside the old circle, which is
slid, and the kept circle. In the exponential chart of a thin ring around the old circle this circle
is the line `re v = 2`, and the unit disc lies close by, outside the circle. An isotopy of the plane
which fixes the points inside the old circle and those outside the outer one brings this disc to the
disc of the kept circle. The chart followed by the isotopy is the chart of the slide.

## Main definitions

* `oldChart`: the exponential chart of the ring.
* `IsSlideIsotopy`: the isotopy.

## Main results

* `exists_isSlideIsotopy`: the isotopy exists.
* `IsSlideIsotopy.isDisc`, `IsSlideIsotopy.mem_enlarge`, `IsSlideIsotopy.image_sphere`,
  `IsSlideIsotopy.mem_old_iff`: the chart of the slide, its place, and the two circles in it.
-/

open Set Metric Function
open FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The exponential chart of the ring around the circle with the centre `c` and the radius `R`: the
line `re v = 2` runs around the circle. -/
def ringChart (c R ε : ℝ) (v : ℂ) : ℂ := c + R * Complex.exp (ε * (2 - v))

variable {c R ε : ℝ}

/-- The distance of a point of the chart from the centre. -/
theorem norm_ringChart_sub (hR : 0 < R) (v : ℂ) :
    ‖ringChart c R ε v - c‖ = R * Real.exp (ε * (2 - v.re)) := by
  rw [ringChart, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
    Complex.norm_exp]
  simp

/-- The chart is injective on strips of less than one turn. -/
theorem eq_of_ringChart_eq (hR : 0 < R) (hε : 0 < ε) {v w : ℂ}
    (h : ringChart c R ε v = ringChart c R ε w) (him : |ε * (v.im - w.im)| < 2 * π) : v = w := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hR' (add_left_cancel h))
  have hi := congrArg Complex.im hn
  simp at hi
  have hn0 : n = 0 := by
    have h1 : |(n : ℝ) * (2 * π)| < 2 * π := by
      have : (n : ℝ) * (2 * π) = -(ε * (v.im - w.im)) := by linarith
      rwa [this, abs_neg]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
    have h2 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa using h1) Real.two_pi_pos.le
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  exact sub_right_injective (mul_left_cancel₀ hε' hn)

theorem contDiff_ringChart : ContDiff ℝ ∞ (ringChart c R ε) := by
  unfold ringChart
  exact contDiff_const.add (contDiff_const.mul
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).cexp))

theorem isDisc_ringChart (hR : 0 < R) (hε : 0 < ε) (hε' : 12 * ε < π) :
    BP.IsDisc (ringChart c R ε) (ball 0 12) := by
  refine ⟨isOpen_ball, contDiff_ringChart.contMDiff.contMDiffOn, fun v hv w hw h =>
    eq_of_ringChart_eq hR hε h ?_, fun v _ => ?_⟩
  · rw [mem_ball_zero_iff] at hv hw
    have h1 := (Complex.abs_im_le_norm v).trans_lt hv
    have h2 := (Complex.abs_im_le_norm w).trans_lt hw
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_sub v.im w.im]
  · have hd : HasDerivAt (ringChart c R ε)
        (R * (Complex.exp (ε * (2 - v)) * (ε * -1))) v :=
      ((((hasDerivAt_id v).const_sub 2).const_mul (ε : ℂ)).cexp.const_mul (R : ℂ)).const_add (c : ℂ)
    have h0 : (R * (Complex.exp (ε * (2 - v)) * (ε * -1)) : ℂ) ≠ 0 := by simp [hR.ne', hε.ne']
    refine BP.det_mfderiv_pos_of_complex hd.differentiableAt.mdifferentiableAt ?_
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact mul_left_injective₀ h0

/-- The similarity with the centre `k` and the ratio `r` embeds the unit disc. -/
theorem isBallFamily_similarity {V : Set ℂ} {k : ℂ} {r : ℝ} (hr : 0 < r)
    (hk : closedBall k r ⊆ V) :
    FurtherNotions.IsBallFamily 1 V (fun (_ : Unit) (v : ℂ) => k + r • v) ∧
      0 < (fderiv ℝ (fun v : ℂ => k + r • v) 0).det := by
  have hd : ∀ x : ℂ, fderiv ℝ (fun v : ℂ => k + r • v) x = r • ContinuousLinearMap.id ℝ ℂ :=
    fun x => (((hasFDerivAt_id x).const_smul r).const_add k).fderiv
  have hdet : ∀ x : ℂ, 0 < (fderiv ℝ (fun v : ℂ => k + r • v) x).det := fun x => by
    rw [hd]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, hr]
  refine ⟨⟨fun _ => contDiff_const.add (contDiff_id.const_smul r),
    fun _ x _ => BP.bijective_of_det_ne_zero (hdet x).ne',
    fun x _ y _ h => ⟨rfl, smul_right_injective _ hr.ne' (add_left_cancel h)⟩,
    fun _ x hx => hk ?_⟩, hdet 0⟩
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hx

/-- A point of a closed disc is the image of one of the unit disc. -/
theorem exists_eq_similarity {k z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ closedBall k r) :
    ∃ v ∈ closedBall (0 : ℂ) 1, k + r • v = z := by
  rw [mem_closedBall_iff_norm] at hz
  refine ⟨r⁻¹ • (z - k), ?_, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  exact (inv_mul_le_one₀ hr).2 hz

/-- An isotopy with compact support in a connected open set `V` of the plane carries a smooth disc
in it to a round disc in it. The points that it brings to a smaller round disc come from a
prescribed smaller disc. -/
theorem exists_isotopy_discs {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) {G : ℂ → ℂ}
    (hG : ContDiff ℝ ∞ G) {O : Set ℂ} (hGO : BP.IsDisc G O) (hO : closedBall 0 1 ⊆ O)
    (hGV : MapsTo G (closedBall 0 1) V) {k : ℂ} {r ρ s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hρ : 0 < ρ) (hρr : ρ < r) (hk : closedBall k r ⊆ V) :
    ∃ Θ, Manifold.IsSupportedFamily V Θ ∧ (∀ v ∈ sphere (0 : ℂ) 1, Θ 1 (G v) = k + r • v) ∧
      (∀ z, Θ 1 z ∈ closedBall k r → z ∈ G '' closedBall 0 1) ∧
      ∀ z, Θ 1 z ∈ closedBall k ρ → z ∈ G '' closedBall 0 s := by
  have hr : 0 < r := hρ.trans hρr
  have hrs : r * s < r := mul_lt_of_lt_one_right hr hs1
  have hdet : ∀ v ∈ closedBall (0 : ℂ) 1, 0 < (fderiv ℝ G v).det := fun v hv => by
    rw [← mfderiv_eq_fderiv]
    exact hGO.det_pos v (hO hv)
  have h2 : 1 < Module.finrank ℝ ℂ := by simp
  have hsim := isBallFamily_similarity hr hk
  have hsim₁ := isBallFamily_similarity (mul_pos hr hs) (closedBall_subset_ball (x := k) hrs)
  have hsim₂ := isBallFamily_similarity hρ (closedBall_subset_ball (x := k) hρr)
  obtain ⟨A, hA, hAe⟩ := FurtherNotions.IsBallFamily.exists_isSupportedFamily (f := fun _ : Unit => G)
    one_pos h2 hV hVc
    ⟨fun _ => hG, fun _ x hx => BP.bijective_of_det_ne_zero (hdet x hx).ne',
      fun x hx y hy h => ⟨rfl, hGO.injOn (hO hx) (hO hy) h⟩, fun _ x hx => hGV hx⟩ hsim.1
    fun _ => mul_pos (hdet 0 (mem_closedBall_self zero_le_one)) hsim.2
  obtain ⟨B, hB, hBe⟩ := FurtherNotions.IsBallFamily.exists_isSupportedFamily one_pos h2 isOpen_ball
    (convex_ball k r).isPreconnected hsim₁.1 hsim₂.1 fun _ => mul_pos hsim₁.2 hsim₂.2
  refine ⟨fun t x => B t (A t x), (hB.mono (ball_subset_closedBall.trans hk)).comp hA,
    fun v hv => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have he : A 1 (G v) = k + r • v := hAe () v (sphere_subset_closedBall hv)
    simp only [he]
    refine hB.eq_of_notMem 1 ?_
    rw [mem_sphere_zero_iff_norm] at hv
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
    exact lt_irrefl r
  · obtain ⟨v, hv, e⟩ := exists_eq_similarity hr
      (((hB.mono ball_subset_closedBall).mem_iff 1 _).1 hz)
    exact ⟨v, hv, (hA.bijective 1).1 ((hAe () v hv).trans e)⟩
  · obtain ⟨v, hv, e⟩ := exists_eq_similarity hρ hz
    have hsv : s • v ∈ closedBall (0 : ℂ) s := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le hv
    have hsv' := closedBall_subset_closedBall hs1.le hsv
    refine ⟨s • v, hsv, (hA.bijective 1).1 ((hAe () _ hsv').trans
      ((hB.bijective 1).1 (Eq.trans ?_ e)))⟩
    rw [smul_smul]
    exact hBe () v hv

/-- The pants by the distances from the three centres. -/
theorem mem_pants_iff (p : PantsShape) {z : ℂ} : z ∈ p.pants ↔
    ‖z - ((p.outLeft + p.outRight) / 2 : ℝ)‖ ≤ (p.outRight - p.outLeft) / 2 ∧
    (p.oldRight - p.oldLeft) / 2 ≤ ‖z - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ ∧
    (p.keptRight - p.keptLeft) / 2 ≤ ‖z - ((p.keptLeft + p.keptRight) / 2 : ℝ)‖ := by
  have h1 := p.outLeft_lt
  have h2 := p.old_lt
  have h3 := p.oldRight_lt
  have h4 := p.kept_lt
  have h5 := p.keptRight_lt
  simp only [PantsShape.pants, roundPants, mem_ofPred_eq, roundForm_eq_norm, sub_nonpos, sub_nonneg]
  rw [sq_le_sq₀ (norm_nonneg _) (by linarith), sq_le_sq₀ (by linarith) (norm_nonneg _),
    sq_le_sq₀ (by linarith) (norm_nonneg _)]

/-- At a small rate the chart runs near the circle. -/
theorem exists_rate (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 100 * ε < 1 ∧ ∀ x ∈ Icc (-14 : ℝ) 14, |R * Real.exp (ε * x) - R| < δ := by
  have hc : Continuous fun q : ℝ × ℝ => |R * Real.exp (q.1 * q.2) - R| := by fun_prop
  have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := Icc (-14 : ℝ) 14) (P := fun ε x => |R * Real.exp (ε * x) - R| < δ) fun x _ =>
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  have h' : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨ε, h1, h2, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds h).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h')).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  exact ⟨ε, h3, by linarith, h1⟩

/-- The part of the disc of the pants to the right of the old circle. -/
def farSide (p : PantsShape) : Set ℂ :=
  {z | p.oldRight < z.re} ∩
    ball ((p.outLeft + p.outRight) / 2 : ℝ) ((p.outRight - p.outLeft) / 2)

/-- The round discs with real centres in the disc of the pants. -/
theorem mem_outer_ball (p : PantsShape) {c R : ℝ} (h1 : p.outLeft < c - R) (h2 : c + R < p.outRight)
    {z : ℂ} (hz : ‖z - c‖ ≤ R) :
    z ∈ ball (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ) ((p.outRight - p.outLeft) / 2) := by
  rw [mem_ball_iff_norm]
  have h3 : ‖((c - (p.outLeft + p.outRight) / 2 : ℝ) : ℂ)‖ < (p.outRight - p.outLeft) / 2 - R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h4 : z - ((p.outLeft + p.outRight) / 2 : ℝ) =
      (z - c) + ((c - (p.outLeft + p.outRight) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h4]
  linarith [norm_add_le (z - c) ((c - (p.outLeft + p.outRight) / 2 : ℝ) : ℂ)]

/-- The chart of the ring around the old circle. -/
def oldChart (p : PantsShape) (ε : ℝ) : ℂ → ℂ :=
  ringChart ((p.oldLeft + p.oldRight) / 2) ((p.oldRight - p.oldLeft) / 2) ε

/-- The isotopy `Θ` with support on the far side of the old circle brings the unit disc of the chart
of the ring to the disc of the kept circle; in the chart, the ring has the width `δ`. -/
structure IsSlideIsotopy (p : PantsShape) (δ ε : ℝ) (Θ : ℝ → ℂ → ℂ) : Prop where
  small : p.IsSmall δ
  rate_pos : 0 < ε
  rate_lt : 100 * ε < 1
  near : ∀ x ∈ Icc (-14 : ℝ) 14,
    |(p.oldRight - p.oldLeft) / 2 * Real.exp (ε * x) - (p.oldRight - p.oldLeft) / 2| < δ
  isSupportedFamily : Manifold.IsSupportedFamily (farSide p) Θ
  circle : ∀ v ∈ sphere (0 : ℂ) 1, Θ 1 (oldChart p ε v) =
    ((p.keptLeft + p.keptRight) / 2 : ℝ) + ((p.keptRight - p.keptLeft) / 2) • v
  disc : ∀ z, ‖Θ 1 z - ((p.keptLeft + p.keptRight) / 2 : ℝ)‖ ≤ (p.keptRight - p.keptLeft) / 2 →
    z ∈ oldChart p ε '' closedBall 0 1
  inner : ∀ z, ‖Θ 1 z - ((p.keptLeft + p.keptRight) / 2 : ℝ)‖ ≤
    (p.keptRight - p.keptLeft) / 2 - δ → z ∈ oldChart p ε '' closedBall 0 (2 / 5)

/-- The isotopy exists. -/
theorem exists_isSlideIsotopy (p : PantsShape) {δ : ℝ} (hδ : p.IsSmall δ) :
    ∃ ε Θ, IsSlideIsotopy p δ ε Θ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := id hδ
  have hR : 0 < (p.oldRight - p.oldLeft) / 2 := by linarith
  obtain ⟨ε, hε, hε1, hεδ⟩ := exists_rate ((p.oldRight - p.oldLeft) / 2) h0
  have hD : BP.IsDisc (oldChart p ε) (ball 0 12) :=
    isDisc_ringChart hR hε (by linarith [Real.pi_gt_three])
  have hGV : MapsTo (oldChart p ε) (closedBall 0 1) (farSide p) := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv
    have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
    have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
    constructor
    · have e : (oldChart p ε v).re = (p.oldLeft + p.oldRight) / 2 + (p.oldRight - p.oldLeft) / 2 *
          (Real.exp (ε * (2 - v.re)) * Real.cos (ε * v.im)) := by
        simp [oldChart, ringChart, Complex.exp_re]
      have hexp : 1 + ε ≤ Real.exp (ε * (2 - v.re)) := by
        nlinarith [Real.add_one_le_exp (ε * (2 - v.re))]
      have hcos : 1 - ε ^ 2 / 2 ≤ Real.cos (ε * v.im) := by
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := ε * v.im), sq_nonneg ε,
          mul_nonneg (sub_nonneg.2 him.2) (neg_le_iff_add_nonneg.1 him.1)]
      have h : 1 < Real.exp (ε * (2 - v.re)) * Real.cos (ε * v.im) := by
        have := mul_le_mul hexp hcos (by nlinarith) (Real.exp_pos _).le
        nlinarith
      show p.oldRight < (oldChart p ε v).re
      rw [e]
      nlinarith
    · refine mem_outer_ball p (c := (p.oldLeft + p.oldRight) / 2)
        (R := (p.oldRight - p.oldLeft) / 2 + δ) (by linarith) (by linarith [p.keptRight_lt]) ?_
      rw [oldChart, norm_ringChart_sub hR]
      linarith [(abs_lt.1 (hεδ (2 - v.re) ⟨by linarith, by linarith⟩)).2]
  have hkV : closedBall (((p.keptLeft + p.keptRight) / 2 : ℝ) : ℂ)
      ((p.keptRight - p.keptLeft) / 2) ⊆ farSide p := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    refine ⟨?_, mem_outer_ball p (by linarith [p.outLeft_lt]) (by linarith) hz⟩
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hz)).1
    rw [Complex.sub_re, Complex.ofReal_re] at this
    show p.oldRight < z.re
    linarith
  obtain ⟨Θ, hΘ, hc, hd, hi⟩ := exists_isotopy_discs
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball)
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected contDiff_ringChart hD
    (closedBall_subset_ball (by norm_num)) hGV (s := 2 / 5) (by norm_num) (by norm_num)
    (sub_pos.2 (by linarith : δ < (p.keptRight - p.keptLeft) / 2)) (sub_lt_self _ h0) hkV
  simp only [mem_closedBall_iff_norm] at hd hi
  exact ⟨ε, Θ, hδ, hε, hε1, hεδ, hΘ, hc, hd, hi⟩

/-- The far side is inside the outer circle and outside the old one. -/
theorem norm_of_mem_farSide {p : PantsShape} {z : ℂ} (hz : z ∈ farSide p) :
    ‖z - ((p.outLeft + p.outRight) / 2 : ℝ)‖ < (p.outRight - p.outLeft) / 2 ∧
      (p.oldRight - p.oldLeft) / 2 < ‖z - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ := by
  refine ⟨mem_ball_iff_norm.1 hz.2, lt_of_lt_of_le ?_ ((le_abs_self _).trans
    (Complex.abs_re_le_norm _))⟩
  have h : p.oldRight < z.re := hz.1
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith

namespace IsSlideIsotopy

variable {p : PantsShape} {δ : ℝ} {Θ : ℝ → ℂ → ℂ} (h : IsSlideIsotopy p δ ε Θ)
include h

/-- A point is fixed or stays on the far side. -/
theorem eq_or_mem (z : ℂ) : Θ 1 z = z ∨ Θ 1 z ∈ farSide p := by
  by_cases hz : z ∈ farSide p
  · exact Or.inr (h.isSupportedFamily.mapsTo 1 hz)
  · exact Or.inl (h.isSupportedFamily.eq_of_notMem 1 hz)

theorem isDisc_oldChart : BP.IsDisc (oldChart p ε) (ball 0 12) :=
  isDisc_ringChart (by linarith [p.old_lt]) h.rate_pos
    (by linarith [Real.pi_gt_three, h.rate_lt])

/-- The points of the chart are near the old circle. -/
theorem abs_norm_sub_lt {v : ℂ} (hv : v ∈ ball (0 : ℂ) 12) :
    |‖oldChart p ε v - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ - (p.oldRight - p.oldLeft) / 2| < δ := by
  rw [mem_ball_zero_iff] at hv
  have hre := abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt hv)
  rw [oldChart, norm_ringChart_sub (by linarith [p.old_lt])]
  exact h.near _ ⟨by linarith, by linarith⟩

/-- **The chart of the slide.** -/
theorem isDisc : BP.IsDisc (Θ 1 ∘ oldChart p ε) (ball 0 12) := by
  have hD := h.isDisc_oldChart
  have hΘ := h.isSupportedFamily
  refine ⟨isOpen_ball, (hΘ.contDiff 1).contMDiff.comp_contMDiffOn hD.contMDiffOn,
    fun v hv w hw e => hD.injOn hv hw ((hΘ.bijective 1).1 e), fun v hv =>
      BP.det_mfderiv_comp_pos (hD.mdifferentiableAt hv)
        ((hΘ.contDiff 1).differentiable (by simp) _).mdifferentiableAt (hD.det_pos v hv) ?_⟩
  rw [mfderiv_eq_fderiv]
  exact hΘ.det_fderiv_pos 1 _

/-- Off a small disc the chart runs in the enlarged pants and does not reach the outer circle. -/
theorem mem_enlarge {v : ℂ} (hv : 2 / 5 < ‖v‖) (hv' : ‖v‖ < 12) : Θ 1 (oldChart p ε v) ∈
    (p.enlarge h.small).pants \ roundCircle p.outLeft p.outRight := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := id h.small
  have hvb : v ∈ ball (0 : ℂ) 12 := mem_ball_zero_iff.2 hv'
  have hnear := abs_lt.1 (h.abs_norm_sub_lt hvb)
  have key : ‖Θ 1 (oldChart p ε v) - ((p.outLeft + p.outRight) / 2 : ℝ)‖ <
      (p.outRight - p.outLeft) / 2 ∧ (p.oldRight - p.oldLeft) / 2 - δ ≤
        ‖Θ 1 (oldChart p ε v) - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ := by
    rcases h.eq_or_mem (oldChart p ε v) with e | e
    · rw [e]
      refine ⟨mem_ball_iff_norm.1 (mem_outer_ball p (c := (p.oldLeft + p.oldRight) / 2)
        (R := (p.oldRight - p.oldLeft) / 2 + δ) (by linarith) (by linarith [p.keptRight_lt])
          (by linarith)), by linarith⟩
    · exact ⟨(norm_of_mem_farSide e).1, by linarith [(norm_of_mem_farSide e).2]⟩
  constructor
  · have e1 : (p.outLeft - δ + (p.outRight + δ)) / 2 = (p.outLeft + p.outRight) / 2 := by ring
    have e2 : (p.oldLeft + δ + (p.oldRight - δ)) / 2 = (p.oldLeft + p.oldRight) / 2 := by ring
    have e3 : (p.keptLeft + δ + (p.keptRight - δ)) / 2 = (p.keptLeft + p.keptRight) / 2 := by ring
    rw [mem_pants_iff]
    simp only [PantsShape.enlarge, e1, e2, e3]
    refine ⟨by linarith, by linarith, not_lt.1 fun hlt => ?_⟩
    obtain ⟨w, hw, e⟩ := h.inner (oldChart p ε v) (by linarith)
    have hw' := mem_closedBall_zero_iff.1 hw
    rw [h.isDisc_oldChart.injOn (mem_ball_zero_iff.2 (by linarith)) hvb e] at hw'
    linarith
  · intro hS
    rw [roundCircle, mem_ofPred_eq, roundForm_eq_zero_iff (by linarith [p.keptRight_lt]),
      mem_sphere_iff_norm] at hS
    exact key.1.ne hS

/-- In the chart the kept circle is the unit circle. -/
theorem image_sphere :
    (Θ 1 ∘ oldChart p ε) '' sphere 0 1 = roundCircle p.keptLeft p.keptRight := by
  rw [← range_roundCurve p.kept_lt]
  refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨u, u.2, h.circle u u.2⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, (h.circle v hv).symm⟩

/-- The isotopy fixes the points of the disc of the old circle and brings no others there. -/
theorem apply_eq {z : ℂ}
    (hz : ‖z - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ ≤ (p.oldRight - p.oldLeft) / 2 ∨
      ‖Θ 1 z - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ ≤ (p.oldRight - p.oldLeft) / 2) : Θ 1 z = z :=
  h.isSupportedFamily.eq_of_notMem 1 fun hV => hz.elim (not_le.2 (norm_of_mem_farSide hV).2)
    (not_le.2 (norm_of_mem_farSide (h.isSupportedFamily.mapsTo 1 hV)).2)

/-- In the chart the old circle is a line. -/
theorem mem_old_iff (v : ℂ) :
    Θ 1 (oldChart p ε v) ∈ roundCircle p.oldLeft p.oldRight ↔ v.re = 2 := by
  have hR : 0 < (p.oldRight - p.oldLeft) / 2 := by linarith [p.old_lt]
  have hv : oldChart p ε v ∈ roundCircle p.oldLeft p.oldRight ↔ v.re = 2 := by
    rw [roundCircle, mem_ofPred_eq, roundForm_eq_zero_iff p.old_lt.le, mem_sphere_iff_norm,
      oldChart, norm_ringChart_sub hR, mul_eq_left₀ hR.ne', Real.exp_eq_one_iff,
      mul_eq_zero, or_iff_right h.rate_pos.ne', sub_eq_zero, eq_comm]
  have hle : ∀ {z : ℂ}, z ∈ roundCircle p.oldLeft p.oldRight →
      ‖z - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ ≤ (p.oldRight - p.oldLeft) / 2 := fun {z} hz =>
    (mem_sphere_iff_norm.1 ((roundForm_eq_zero_iff p.old_lt.le z).1 hz)).le
  rw [← hv]
  exact ⟨fun hz => h.apply_eq (Or.inr (hle hz)) ▸ hz,
    fun hz => (h.apply_eq (Or.inl (hle hz))).symm ▸ hz⟩

end IsSlideIsotopy

end FurtherProofs.KuperbergFramed
