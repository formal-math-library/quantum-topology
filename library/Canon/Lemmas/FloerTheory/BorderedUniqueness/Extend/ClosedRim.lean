/-
Charts at the crossings of the rays with the circle of radius one half.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RectangleRegion
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedDomain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Carried
import Canon.Lemmas.Knot.ChartNormalChange

/-!
# The crossings on the rim

The ray of each end crosses the circle of radius `1/2` once.  Near that point an exponential
coordinate has the ray and the circle as axes: its first end runs towards the puncture, the second
clockwise along the circle and the third away from the puncture.  In the capped surface the
glued arcs follow the rays also a little inside the circle.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_rimChart`: the chart.
* `FloerTheory.BorderedUniqueness.Extend.right_mem_lower_iff_of_third`: the lower circles outside
  the radius `1/3`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

/-- The exponential coordinate about the point of argument `θ` on the circle of radius `1/2`. -/
def rimCoordinate (θ δ : ℝ) (z : ℂ) : ℂ :=
  1 / 2 * Complex.exp ((θ : ℂ) * Complex.I - (δ : ℂ) * z)

/-- Its radius and direction. -/
theorem rimCoordinate_eq (θ δ : ℝ) (z : ℂ) :
    rimCoordinate θ δ z = ((1 / 2 * Real.exp (-(δ * z.re)) : ℝ) : ℂ) *
      Complex.exp (((θ - δ * z.im : ℝ) : ℂ) * Complex.I) := by
  rw [rimCoordinate, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  · norm_num
  congr 1
  apply Complex.ext <;> simp

theorem norm_rimCoordinate (θ δ : ℝ) (z : ℂ) :
    ‖rimCoordinate θ δ z‖ = 1 / 2 * Real.exp (-(δ * z.re)) := by
  rw [rimCoordinate_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The radius is between `5/12` and `7/12`, and only the middle line has radius `1/2`. -/
theorem norm_rimCoordinate_mem {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 16)) (θ : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖rimCoordinate θ δ z‖ ∈ Ioo (5 / 12 : ℝ) (7 / 12) ∧
      (‖rimCoordinate θ δ z‖ = 1 / 2 ↔ z.re = 0) := by
  have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  rw [abs_lt] at hre
  have hlo : -(1 / 16 : ℝ) ≤ -(δ * z.re) := by nlinarith [hδ.1, hδ.2]
  have hhi : -(δ * z.re) ≤ 1 / 16 := by nlinarith [hδ.1, hδ.2]
  rw [norm_rimCoordinate]
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => by simp [h]⟩
  · nlinarith [Real.add_one_le_exp (-(δ * z.re))]
  · have h1 : Real.exp (-(δ * z.re)) * (1 - 1 / 16) ≤ 1 := by
      have h2 := Real.add_one_le_exp (δ * z.re)
      have h3 : Real.exp (-(δ * z.re)) * Real.exp (δ * z.re) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(δ * z.re))]
    nlinarith
  · have h1 : Real.exp (-(δ * z.re)) = 1 := by linarith
    rw [Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left hδ.1.ne'

variable (H : AnalyticBorderedDiagram torusCircle)

/-- Directions close to that of an end are no directions of ends, except its own. -/
theorem exists_direction_gap (q : Fin (4 * 1)) : ∃ δ ∈ Ioc (0 : ℝ) (1 / 16), ∀ t ∈ Ioo (-δ) δ,
    ∀ q', Complex.exp (((H.angle q + t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle q' : ℂ) * Complex.I) → q' = q ∧ t = 0 := by
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q', q' ≠ q →
      Complex.exp (((H.angle q + t : ℝ) : ℂ) * Complex.I) ≠
        Complex.exp ((H.angle q' : ℂ) * Complex.I) := by
    refine eventually_all.2 fun q' => ?_
    by_cases hq : q' = q
    · exact Eventually.of_forall fun _ h => absurd hq h
    have hc : Continuous fun t : ℝ => Complex.exp (((H.angle q + t : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds
      (show Complex.exp (((H.angle q + 0 : ℝ) : ℂ) * Complex.I) ≠ _ from fun he => hq
        (H.angle_spec.1.injective (EastInfinity.eq_angle_of_exp_eq
          ⟨(H.angle_spec.2 q).1, (H.angle_spec.2 q).2.le⟩ (by simpa using he))).symm)]
      with t ht _ using ht
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hne
  refine ⟨min η (1 / 16), ⟨lt_min hη (by norm_num), min_le_right _ _⟩, fun t ht q' he => ?_⟩
  have habs : |t| < η := (abs_lt.2 ht).trans_le (min_le_left _ _)
  have hsmall : |t| < 1 / 16 := (abs_lt.2 ht).trans_le (min_le_right _ _)
  obtain rfl : q' = q := by
    by_contra h
    exact hη' (by simpa [Real.dist_eq] using habs) q' h he
  refine ⟨rfl, ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 := congrArg Complex.im hn
  simp at h1
  rw [abs_lt] at hsmall
  have h2 : (n : ℝ) < 1 := by nlinarith [Real.two_le_pi]
  have h3 : (-1 : ℝ) < n := by nlinarith [Real.two_le_pi]
  obtain rfl : n = 0 := by
    have h2' : n < 1 := by exact_mod_cast h2
    have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
    omega
  simpa using h1

/-- **The chart at the crossing of a ray with the circle of radius `1/2`.** -/
theorem exists_rimChart (q : Fin (4 * 1)) :
    ∃ (δ : ℝ) (c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ), δ ∈ Ioc (0 : ℝ) (1 / 16) ∧
      (∀ t ∈ Ioo (-δ) δ, ∀ q', Complex.exp (((H.angle q + t : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((H.angle q' : ℂ) * Complex.I) → q' = q ∧ t = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (c.symm z : H.Surface) = H.endChart.symm (rimCoordinate (H.angle q) δ z)) ∧
      IsCrossingChart univ H.alphaSet (range (halfCircle H)) (rayPoint H q (1 / 2)) c ∧
      Complex.localSign
        (fun z => chartAt ℂ (rayPoint H q (1 / 2)) (c.symm z : H.Surface)) 0 = 1 := by
  obtain ⟨δ, hδ, hgap⟩ := exists_direction_gap H q
  have hδ0 : -(δ : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hδ.1.ne')
  have ha : (1 / 2 : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  set g : OpenPartialHomeomorph ℂ ℂ :=
    (((Homeomorph.mulLeft₀ (-(δ : ℂ)) hδ0).toOpenPartialHomeomorph.trans
      Complex.expOpenPartialHomeomorph).trans
      (Homeomorph.mulLeft₀ _ ha).toOpenPartialHomeomorph).restrOpen (ball 0 1) isOpen_ball
  have hg : ∀ z, g z = rimCoordinate (H.angle q) δ z := fun z => by
    show 1 / 2 * _ * Complex.exp (-(δ : ℂ) * z) = _
    rw [rimCoordinate, mul_assoc, ← Complex.exp_add, neg_mul, ← sub_eq_add_neg]
  have hn : ∀ z ∈ ball (0 : ℂ) 1, rimCoordinate (H.angle q) δ z ∈ H.endChart.target :=
    fun z hz => mem_endChart_target H ((norm_rimCoordinate_mem hδ _ hz).1.2.trans (by norm_num))
  set χ : OpenPartialHomeomorph ℂ H.Surface := g.trans H.endChart.symm
  have hχs : χ.source = ball 0 1 := by
    ext z
    refine ⟨fun h => h.1.2, fun h => ⟨⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, h⟩, ?_⟩⟩
    · show (-(δ : ℂ) * z).im ∈ Ioo (-π) π
      have h1 := mem_ball_zero_iff.1 h
      have h2 : |(-(δ : ℂ) * z).im| < π := by
        refine ((Complex.abs_im_le_norm _).trans_lt ?_)
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
        nlinarith [Real.pi_gt_three, norm_nonneg z, hδ.2]
      exact abs_lt.1 h2
    · show g z ∈ H.endChart.target
      exact (hg z).symm ▸ hn z h
  refine ⟨δ, CornerChart.onUniv χ.symm, hδ, hgap, fun z _ => ?_, ?_, ?_⟩
  · exact congrArg H.endChart.symm (hg z)
  · refine ⟨by simp [CornerChart.onUniv, hχs], ?_, fun z hz => ?_⟩
    · show H.endChart.symm (g 0) = _
      simp [hg, rimCoordinate, rayPoint]
    · show (H.endChart.symm (g z) ∈ _ ↔ _) ∧ (H.endChart.symm (g z) ∈ _ ↔ _)
      rw [hg]
      set w := rimCoordinate (H.angle q) δ z with hw
      obtain ⟨hnw, hhalf⟩ := norm_rimCoordinate_mem hδ (H.angle q) hz
      rw [← hw] at hnw hhalf
      have hwb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hnw.2.trans (by norm_num))
      have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hnw; linarith [hnw.1]
      constructor
      · rw [(or_iff_left fun h => ?_).symm.trans (DomainFiniteness.symm_mem_curves_iff H hwb hw0)]
        swap
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (H.circle_spec.1 j).2 hj
            (H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 hwb)))
        have hpol := rimCoordinate_eq (H.angle q) δ z
        rw [← hw, ← norm_rimCoordinate, ← hw] at hpol
        constructor
        · rintro ⟨q', hq'⟩
          have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
            (hpol.symm.trans hq')
          rw [sub_eq_add_neg] at he
          have him : |z.im| < 1 :=
            (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
          rw [abs_lt] at him
          have h0 := (hgap _ ⟨by nlinarith [hδ.1], by nlinarith [hδ.1]⟩ q' he).2
          simpa [hδ.1.ne'] using h0
        · intro h
          refine ⟨q, ?_⟩
          rwa [h, mul_zero, sub_zero] at hpol
      · rw [← hhalf]
        constructor
        · rintro ⟨u, hu⟩
          rw [H.endChart.symm.injOn (mem_endChart_target H (mem_ball_zero_iff.1 hwb))
            (mem_endChart_target H (by rw [Nice.norm_half]; norm_num)) hu.symm]
          exact Nice.norm_half u
        · intro h
          refine ⟨⟨2 * w, mem_sphere_zero_iff_norm.2 ?_⟩, by simp [halfCircle]⟩
          rw [norm_mul, Complex.norm_ofNat, h]
          norm_num
  · set h' : ℂ → H.Surface := fun z => H.endChart.symm (g z)
    have hsrc : ball (0 : ℂ) 1 ⊆ χ.source := hχs.ge
    have hh0 : h' 0 = rayPoint H q (1 / 2) := by simp [h', hg, rimCoordinate, rayPoint]
    have hmem : h' 0 ∈ H.endChart.source :=
      hh0 ▸ (rayPoint_spec H q ⟨by norm_num, by norm_num⟩).1
    have hd : HasDerivAt (rimCoordinate (H.angle q) δ)
        (1 / 2 * (Complex.exp ((H.angle q : ℂ) * Complex.I - (δ : ℂ) * 0) * -(δ : ℂ))) 0 := by
      refine (((hasDerivAt_const (0 : ℂ) _).sub ((hasDerivAt_id' (0 : ℂ)).const_mul (δ : ℂ))
        ).cexp.const_mul (1 / 2)).congr_deriv ?_
      simp
    refine (CodeOrientation.localSign_chart_eq (h := h') one_pos (χ.continuousOn.mono hsrc)
      (χ.injOn.mono hsrc) (CodeDomain.isPositive_of_mem_maximalAtlas
        (endChart_mem_maximalAtlas H))
      (CodeOrientation.isPositive_chartAt _) hmem (hh0 ▸ mem_chart_source ℂ _)).trans ?_
    refine Eq.trans (Complex.localSign_congr ?_)
      (Complex.localSign_eq_one_of_hasFDerivAt (hd.hasFDerivAt.restrictScalars ℝ)
        (Eventually.of_forall fun y => by unfold rimCoordinate; fun_prop)
        (CodeOrientation.area_eq_det _ ▸ Cells.area_mul_pos (mul_ne_zero (by norm_num)
          (mul_ne_zero (Complex.exp_ne_zero _) hδ0))))
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    show H.endChart (H.endChart.symm (g z)) = _
    rw [hg, H.endChart.right_inv (hn z hz)]

/-- **Outside the radius `1/3`** a point of the diagram is on the lower circles exactly when it
is on the α-curves. -/
theorem right_mem_lower_iff_of_third {y : H.Surface}
    (hy : y ∉ H.endChart.symm '' closedBall 0 (1 / 3)) :
    right cap H y ∈ circleSet (lowerCircle cap H) ↔ y ∈ H.alphaSet := by
  by_cases hb : y ∈ H.endChart.symm '' ball 0 (1 / 2)
  swap
  · exact right_mem_lower_iff cap H hb
  obtain ⟨w, hw, rfl⟩ := hb
  rw [mem_ball_zero_iff] at hw
  have hlo : 1 / 3 < ‖w‖ := not_le.1 fun h => hy ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
  set r : ℝ := 1 / (16 * ‖w‖) with hr
  have hr1 : r ∈ Ioo (1 / 8 : ℝ) (3 / 16) := by
    constructor
    · rw [hr, lt_div_iff₀ (by linarith)]; linarith
    · rw [hr, div_lt_iff₀ (by linarith)]; linarith
  have hinv : 1 / (16 * r) = ‖w‖ := by rw [hr]; field_simp
  set φ := toIocMod Real.two_pi_pos (-(2 * π)) (-w.arg)
  have hφ : φ ∈ Ioc (-(2 * π)) 0 := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) (-w.arg)
    rwa [neg_add_cancel] at this
  have hexp : Complex.exp (((-φ - 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((w.arg : ℂ) * Complex.I) := by
    refine Complex.exp_eq_exp_iff_exists_int.2
      ⟨toIocDiv Real.two_pi_pos (-(2 * π)) (-w.arg) - 1, ?_⟩
    rw [show φ = -w.arg - toIocDiv Real.two_pi_pos (-(2 * π)) (-w.arg) • (2 * π) from
      (self_sub_toIocDiv_zsmul Real.two_pi_pos _ _).symm, zsmul_eq_mul]
    push_cast
    ring
  have hneck : neckAt cap H r φ = right cap H (H.endChart.symm w) := by
    rw [FloerTheory.BorderedPairing.neckAt_eq_right_polar cap H
      ⟨by linarith [hr1.1], by linarith [hr1.2]⟩, hinv, chartPolar, hexp,
      Complex.norm_mul_exp_arg_mul_I]
  constructor
  · intro h
    by_contra hna
    rw [← hneck] at h
    refine neckAt_notMem_lower cap H ⟨hr1.1, by linarith [hr1.2]⟩ hφ (fun q hq => hna ?_) h
    have hqr : ((-φ - 2 * π : ℝ)) = H.angle q.rev := by
      rw [hq, neckAngle, bend_of_le hr1.2.le]
      ring
    rw [hqr] at hexp
    refine .inr (mem_iUnion.2 ⟨torusCircle.matching q.rev, ?_⟩)
    have hm := (rayPoint_spec H q.rev (r := ‖w‖) ⟨by linarith, by linarith⟩).2.2.2
    rwa [rayPoint, hexp, Complex.norm_mul_exp_arg_mul_I] at hm
  · intro ha
    have hws : H.endChart.symm w ∈ H.endChart.source :=
      H.endChart.map_target (mem_endChart_target H (by linarith))
    obtain ⟨q, -, hq⟩ : ∃ q, q = q ∧ H.endChart.symm w = rayPoint H q ‖w‖ := by
      rcases ha with (ha | ha) | ha
      · rw [mem_singleton_iff, ← H.endChart.left_inv H.endChart_spec.1, H.endChart_spec.2.1] at ha
        rw [H.endChart.symm.injOn (mem_endChart_target H (by linarith))
          (mem_endChart_target H (by norm_num)) ha, norm_zero] at hlo
        norm_num at hlo
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 ha
        exact absurd (hs ▸ hws) (alpha_notMem H i s)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        obtain h0 | ⟨q, -, hq⟩ := (H.arc_rays i w (mem_ball_zero_iff.2 (by linarith))).1 hi
        · rw [h0, norm_zero] at hlo
          norm_num at hlo
        · exact ⟨q, rfl, by rw [rayPoint, ← hq]⟩
    have hp := neckPoint_eq_right cap H q.rev (r := r) ⟨by linarith [hr1.1], hr1.2.le⟩
    rw [Fin.rev_rev, hinv, ← hq] at hp
    exact hp ▸
      neckPoint_mem_lower (H₁ := cap) (H₂ := H) q.rev ⟨hr1.1.le, by linarith [hr1.2]⟩

/-- A point of the second piece is on the collar exactly when it is on the circle. -/
theorem right_mem_collar_iff {y : H.Surface} (hy : y ∈ (right cap H).source) :
    right cap H y ∈ range (collar H) ↔ y ∈ range (halfCircle H) :=
  ⟨fun ⟨u, hu⟩ => ⟨u, (right cap H).injOn (mem_piece' cap H (Nice.halfCircle_spec H u).2.2) hy hu⟩,
    fun ⟨u, hu⟩ => ⟨u, congrArg (right cap H) hu⟩⟩

end FloerTheory.BorderedUniqueness.Extend

end
