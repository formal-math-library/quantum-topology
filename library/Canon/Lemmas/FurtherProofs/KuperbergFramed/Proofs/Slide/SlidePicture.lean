/-
The picture of a handleslide in the plane.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlideChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace

/-!
# The picture of a handleslide in the plane

In the chart of a slide the old circle is a line, which is pushed over the unit disc. Seen from the
centre of the old circle, the circle with the pushed line, before the isotopy of the chart, and the
outer circle are both graphs of a radius over the directions. The radii in between give a path of
embedded circles in the pants off the kept circle, which joins the slid circle to the outer one.

## Main results

* `exists_slidePicture`: the chart and the path of circles.
-/

open Set Metric Function
open FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A smooth map of the circle to the plane from which the point of the circle is read off smoothly
is an embedding. -/
theorem isSmoothEmbedding_of_comp_eq_coe {f : Circle → ℂ} {L : ℂ → ℂ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ f) (hL : ∀ u, DifferentiableAt ℝ L (f u))
    (h : ∀ u : Circle, L (f u) = u) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f := by
  have hLf : L ∘ f = fun z : Circle => (z : ℂ) := funext h
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hf
    (Injective.of_comp (f := L) (hLf ▸ fun _ _ h => Circle.ext h)) fun u => ?_
  have hc := mfderiv_comp u (hL u).mdifferentiableAt (hf.mdifferentiableAt (by simp))
  have := finrank_real_complex_fact'
  have hinj : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) u) := by
    convert! injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) u
  rw [← hLf, hc] at hinj
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L (f u)) hinj

/-- The radius of the slid circle in the direction `z`. -/
def slideRadius (R ε : ℝ) (z : ℂ) : ℝ := R * Real.exp (ε * (2 - slideProfile (z.arg / ε)))

theorem contDiffAt_slideRadius {R ε : ℝ} (hε : 0 < ε) (hε1 : 100 * ε < 1) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (slideRadius R ε) z := by
  have key : ContDiffAt ℝ ∞ (fun w : ℂ => slideProfile (w.arg / ε)) z := by
    by_cases h : z ∈ Complex.slitPlane
    · exact contDiff_slideProfile.contDiffAt.comp z ((Manifold.contDiffAt_arg h).div_const ε)
    · have hre : z.re < 0 := by
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
        exact lt_of_le_of_ne h.1 fun h0 => hz (Complex.ext h0 h.2)
      refine (contDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre] with w hw
      have h1 : π / 2 < |w.arg| := by
        by_contra hle
        exact absurd (Complex.abs_arg_le_pi_div_two_iff.1 (not_lt.1 hle)) (not_le.2 hw)
      refine slideProfile_of_ge ?_
      rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
      linarith [Real.pi_gt_three]
  exact contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.sub key)).exp)

/-- The points of a ray from the centre of the ring in its chart. -/
theorem ringChart_arg {c R ε : ℝ} (hε : ε ≠ 0) (x : ℝ) (u : Circle) :
    ringChart c R ε ⟨x, -((u : ℂ).arg / ε)⟩ = c + (R * Real.exp (ε * (2 - x)) : ℝ) * (u : ℂ) := by
  have h : (ε * (2 - ⟨x, -((u : ℂ).arg / ε)⟩) : ℂ) =
      (ε * (2 - x) : ℝ) + (u : ℂ).arg * Complex.I := by
    apply Complex.ext <;> simp
    field_simp
  have hu := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hu
  rw [ringChart, h, Complex.exp_add, hu]
  push_cast
  ring

/-- The distance from the origin, in the direction `z`, of the circle with the centre `e` and the
radius `S`. -/
def outerRadius (e S : ℝ) (z : ℂ) : ℝ := e * z.re + √(S ^ 2 - e ^ 2 * z.im ^ 2)

/-- The square of the distance of a point of a ray from a point of the axis. -/
theorem sq_norm_mul_sub (e ρ : ℝ) (u : Circle) :
    ‖(ρ : ℂ) * u - e‖ ^ 2 = ρ * (ρ - 2 * (e * (u : ℂ).re)) + e ^ 2 := by
  have h1 := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination ρ ^ 2 * h1

section Outer

variable {e S : ℝ} (he : |e| < S) (u : Circle)
include he

theorem sq_lt_radicand : (e * (u : ℂ).re) ^ 2 < S ^ 2 - e ^ 2 * (u : ℂ).im ^ 2 := by
  have h1 := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h1
  have h2 : e ^ 2 < S ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 he).1]) (abs_lt.1 he).2
  linear_combination h2 + e ^ 2 * h1

theorem outerRadius_spec : 0 < outerRadius e S u ∧ 0 < outerRadius e S u - 2 * (e * (u : ℂ).re) ∧
    outerRadius e S u * (outerRadius e S u - 2 * (e * (u : ℂ).re)) + e ^ 2 = S ^ 2 := by
  have h := sq_lt_radicand he u
  have h1 := Real.sq_sqrt ((sq_nonneg _).trans h.le)
  have h2 := abs_lt.1 (Real.lt_sqrt_of_sq_lt (by rwa [sq_abs]) : |e * (u : ℂ).re| < _)
  have h3 := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [outerRadius]; linarith [h2.1]
  · rw [outerRadius]; linarith [h2.2]
  · rw [outerRadius]; linear_combination h1 - e ^ 2 * h3

/-- The points of a ray up to the circle lie in its disc. -/
theorem norm_mul_sub_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ outerRadius e S u) :
    ‖(ρ : ℂ) * u - e‖ ≤ S := by
  obtain ⟨-, h2, h3⟩ := outerRadius_spec he u
  refine le_of_sq_le_sq ?_ ((abs_nonneg e).trans he.le)
  rw [sq_norm_mul_sub]
  nlinarith

/-- The circle in polar coordinates. -/
theorem norm_mul_sub_eq_iff {ρ : ℝ} (h0 : 0 < ρ) :
    ‖(ρ : ℂ) * u - e‖ = S ↔ ρ = outerRadius e S u := by
  obtain ⟨h1, h2, h3⟩ := outerRadius_spec he u
  rw [← sq_eq_sq₀ (norm_nonneg _) ((abs_nonneg e).trans he.le), sq_norm_mul_sub, ← h3]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h4 : (ρ - outerRadius e S u) * (ρ + (outerRadius e S u - 2 * (e * (u : ℂ).re))) = 0 := by
    linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (by positivity))

theorem sub_abs_le_outerRadius : S - |e| ≤ outerRadius e S u := by
  have h0 := (outerRadius_spec he u).1
  have h1 := (norm_mul_sub_eq_iff he u h0).2 rfl
  have h2 := norm_sub_le ((outerRadius e S u : ℂ) * u) e
  rw [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h0.le, Real.norm_eq_abs] at h2
  linarith

end Outer

theorem contDiffAt_outerRadius {e S : ℝ} (he : |e| < S) (u : Circle) :
    ContDiffAt ℝ ∞ (outerRadius e S) u := by
  have h := ((sq_nonneg _).trans_lt (sq_lt_radicand he u)).ne'
  have hre : ContDiffAt ℝ ∞ Complex.re (u : ℂ) := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im (u : ℂ) := Complex.imCLM.contDiff.contDiffAt
  exact (contDiffAt_const.mul hre).add
    ((contDiffAt_const.sub (contDiffAt_const.mul (him.pow 2))).sqrt h)

/-- A point other than the centre lies on a ray. -/
theorem exists_eq_ray {c w : ℂ} (hw : w ≠ c) : ∃ u : Circle, w = c + (‖w - c‖ : ℂ) * u := by
  have hn := norm_pos_iff.2 (sub_ne_zero.2 hw)
  refine ⟨⟨(w - c) / ‖w - c‖, ?_⟩, ?_⟩
  · show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  · show w = c + (‖w - c‖ : ℂ) * ((w - c) / ‖w - c‖)
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne'), add_sub_cancel]

/-- The radius at the time `t` of the circle that moves from the slid one to the outer one. -/
def pictureRadius (p : PantsShape) (ε t : ℝ) (z : ℂ) : ℝ :=
  (1 - t) * slideRadius ((p.oldRight - p.oldLeft) / 2) ε z +
    t * outerRadius ((p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2)
      ((p.outRight - p.outLeft) / 2) z

/-- The moving circle. -/
def pictureCircle (p : PantsShape) (ε : ℝ) (q : ℝ × Circle) : ℂ :=
  ((p.oldLeft + p.oldRight) / 2 : ℝ) + (pictureRadius p ε q.1 q.2 : ℂ) * (q.2 : ℂ)

namespace IsSlideIsotopy

variable {p : PantsShape} {δ ε : ℝ} {Θ : ℝ → ℂ → ℂ} (h : IsSlideIsotopy p δ ε Θ)
include h

theorem abs_sub_centre_lt :
    |(p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2| <
      (p.outRight - p.outLeft) / 2 - (p.oldRight - p.oldLeft) / 2 - δ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := id h.small
  rw [abs_lt]
  constructor <;> linarith

theorem abs_sub_centre_lt' :
    |(p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2| <
      (p.outRight - p.outLeft) / 2 := by
  linarith [h.abs_sub_centre_lt, p.old_lt, h.small.1]

/-- The radii of the two ends. -/
theorem radius_bounds (u : Circle) :
    (p.oldRight - p.oldLeft) / 2 ≤ slideRadius ((p.oldRight - p.oldLeft) / 2) ε u ∧
      slideRadius ((p.oldRight - p.oldLeft) / 2) ε u <
        outerRadius ((p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2)
          ((p.outRight - p.outLeft) / 2) u := by
  have hR : 0 < (p.oldRight - p.oldLeft) / 2 := by linarith [p.old_lt]
  have hs := slideProfile_mem ((u : ℂ).arg / ε)
  have h1 := abs_lt.1 (h.near (2 - slideProfile ((u : ℂ).arg / ε))
    ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  constructor
  · exact le_mul_of_one_le_right hR.le
      (Real.one_le_exp (mul_nonneg h.rate_pos.le (sub_nonneg.2 hs.2)))
  · have h2 := sub_abs_le_outerRadius h.abs_sub_centre_lt' u
    rw [slideRadius]
    linarith [h.abs_sub_centre_lt]

theorem pictureRadius_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    slideRadius ((p.oldRight - p.oldLeft) / 2) ε u ≤ pictureRadius p ε t u ∧ pictureRadius p ε t u ≤
      outerRadius ((p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2)
        ((p.outRight - p.outLeft) / 2) u := by
  have h1 := (h.radius_bounds u).2
  rw [pictureRadius]
  constructor <;> nlinarith [ht.1, ht.2]

theorem pictureRadius_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    0 < pictureRadius p ε t u := by
  linarith [(h.radius_bounds u).1, (h.pictureRadius_bounds ht u).1, p.old_lt]

theorem norm_pictureCircle_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    ‖pictureCircle p ε (t, u) - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ = pictureRadius p ε t u := by
  rw [pictureCircle, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (h.pictureRadius_pos ht u).le]

/-- The moving circle does not meet the unit disc of the chart. -/
theorem pictureCircle_notMem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    pictureCircle p ε (t, u) ∉ oldChart p ε '' closedBall 0 1 := by
  rintro ⟨v, hv, e⟩
  rw [mem_closedBall_zero_iff] at hv
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
  have him := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
  have hR : 0 < (p.oldRight - p.oldLeft) / 2 := by linarith [p.old_lt]
  have hε := h.rate_pos
  have hρ := h.pictureRadius_pos ht u
  -- the point of the circle in the chart
  set x : ℝ := 2 - Real.log (pictureRadius p ε t u / ((p.oldRight - p.oldLeft) / 2)) / ε with hx
  have hx' : (p.oldRight - p.oldLeft) / 2 * Real.exp (ε * (2 - x)) = pictureRadius p ε t u := by
    rw [hx, sub_sub_cancel, mul_div_cancel₀ _ hε.ne', Real.exp_log (div_pos hρ hR),
      mul_div_cancel₀ _ hR.ne']
  have e2 : oldChart p ε ⟨x, -((u : ℂ).arg / ε)⟩ = pictureCircle p ε (t, u) := by
    rw [oldChart, ringChart_arg hε.ne', hx', pictureCircle]
  have harg := Complex.abs_arg_le_pi (u : ℂ)
  have hv2 : v = ⟨x, -((u : ℂ).arg / ε)⟩ := by
    refine eq_of_ringChart_eq hR hε (e.trans e2.symm) ?_
    have : ε * (v.im - -((u : ℂ).arg / ε)) = ε * v.im + (u : ℂ).arg := by field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_le.2 him, Real.pi_gt_three, h.rate_lt]
  have hprof : slideProfile ((u : ℂ).arg / ε) = -2 := by
    refine slideProfile_of_le ?_
    have : v.im = -((u : ℂ).arg / ε) := congrArg Complex.im hv2
    rw [← abs_neg, ← this]
    linarith [abs_le.2 him]
  have h1 := (h.pictureRadius_bounds ht u).1
  rw [← hx', slideRadius, hprof, mul_le_mul_iff_right₀ hR, Real.exp_le_exp,
    mul_le_mul_iff_right₀ hε] at h1
  have : v.re = x := congrArg Complex.re hv2
  linarith

theorem norm_pictureCircle_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    ‖pictureCircle p ε (t, u) - ((p.outLeft + p.outRight) / 2 : ℝ)‖ ≤
      (p.outRight - p.outLeft) / 2 := by
  have h1 := norm_mul_sub_le h.abs_sub_centre_lt' u (h.pictureRadius_pos ht u).le
    (h.pictureRadius_bounds ht u).2
  convert h1 using 2
  rw [pictureCircle]
  push_cast
  ring

/-- The moved circle runs in the pants, off the kept circle. -/
theorem apply_pictureCircle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Circle) :
    Θ 1 (pictureCircle p ε (t, u)) ∈ p.pants \ roundCircle p.keptLeft p.keptRight := by
  have h1 : (p.keptRight - p.keptLeft) / 2 <
      ‖Θ 1 (pictureCircle p ε (t, u)) - ((p.keptLeft + p.keptRight) / 2 : ℝ)‖ :=
    not_le.1 fun hle => h.pictureCircle_notMem ht u (h.disc _ hle)
  refine ⟨(mem_pants_iff p).2 ?_, fun hk => ?_⟩
  · rcases h.eq_or_mem (pictureCircle p ε (t, u)) with e | e
    · rw [e] at h1 ⊢
      refine ⟨h.norm_pictureCircle_sub_le ht u, ?_, h1.le⟩
      rw [h.norm_pictureCircle_sub ht]
      exact (h.radius_bounds u).1.trans (h.pictureRadius_bounds ht u).1
    · exact ⟨(norm_of_mem_farSide e).1.le, (norm_of_mem_farSide e).2.le, h1.le⟩
  · rw [roundCircle, mem_ofPred_eq, roundForm_eq_zero_iff p.kept_lt.le, mem_sphere_iff_norm] at hk
    exact h1.ne' hk

theorem contMDiff_pictureCircle :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (pictureCircle p ε) := fun q => by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => ((p.oldLeft + p.oldRight) / 2 : ℝ) +
      (pictureRadius p ε w.1 w.2 : ℂ) * w.2) (q.1, (q.2 : ℂ)) := by
    have ha := (contDiffAt_slideRadius (R := (p.oldRight - p.oldLeft) / 2) h.rate_pos h.rate_lt
      (Circle.coe_ne_zero q.2)).comp (q.1, (q.2 : ℂ)) contDiffAt_snd
    have hb := (contDiffAt_outerRadius h.abs_sub_centre_lt' q.2).comp (q.1, (q.2 : ℂ))
      contDiffAt_snd
    have hc : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => pictureRadius p ε w.1 w.2) (q.1, (q.2 : ℂ)) :=
      ((contDiffAt_const.sub contDiffAt_fst).mul ha).add (contDiffAt_fst.mul hb)
    exact contDiffAt_const.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hc).mul contDiffAt_snd)
  have h2 := Manifold.contMDiff_circle_coe.contMDiffAt.comp q
    (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (M := ℝ) (n := ∞))
  exact h1.contMDiffAt.comp (f := fun q : ℝ × Circle => (q.1, (q.2 : ℂ))) q
    (contMDiffAt_fst.prodMk_space h2)

/-- The moved circle is embedded. -/
theorem isSmoothEmbedding_picture {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => Θ 1 (pictureCircle p ε (t, u)) := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.isSupportedFamily.exists_inverse
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => Θ 1 (pictureCircle p ε (t, u)) :=
    (h.isSupportedFamily.contDiff 1).contMDiff.comp
      (h.contMDiff_pictureCircle.comp (contMDiff_const.prodMk contMDiff_id))
  refine isSmoothEmbedding_of_comp_eq_coe (L := fun w =>
    ‖Θ' 1 w - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖⁻¹ •
      (Θ' 1 w - ((p.oldLeft + p.oldRight) / 2 : ℝ))) hs (fun u => ?_) fun u => ?_
  · have hd : DifferentiableAt ℝ (fun w => Θ' 1 w - ((p.oldLeft + p.oldRight) / 2 : ℝ))
        (Θ 1 (pictureCircle p ε (t, u))) :=
      ((hΘ'.contDiff 1).differentiable (by simp) _).sub_const _
    have hn : ‖Θ' 1 (Θ 1 (pictureCircle p ε (t, u))) - ((p.oldLeft + p.oldRight) / 2 : ℝ)‖ ≠ 0 := by
      rw [(hinv 1 _).1, h.norm_pictureCircle_sub ht]
      exact (h.pictureRadius_pos ht u).ne'
    exact ((hd.norm ℝ (norm_ne_zero_iff.1 hn)).inv hn).smul hd
  · simp only [(hinv 1 _).1, h.norm_pictureCircle_sub ht]
    rw [pictureCircle, add_sub_cancel_left, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (h.pictureRadius_pos ht u).ne', Complex.ofReal_one, one_mul]

/-- At the end the moved circle is the outer one. -/
theorem range_picture_one :
    (range fun u => Θ 1 (pictureCircle p ε (1, u))) = roundCircle p.outLeft p.outRight := by
  have he := h.abs_sub_centre_lt'
  have hc : ∀ w : ℂ, w - ((p.outLeft + p.outRight) / 2 : ℝ) =
      (w - ((p.oldLeft + p.oldRight) / 2 : ℝ)) -
        (((p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2 : ℝ) : ℂ) := fun w => by
    push_cast
    ring
  have hrad : ∀ u : Circle, pictureRadius p ε 1 u =
      outerRadius ((p.outLeft + p.outRight) / 2 - (p.oldLeft + p.oldRight) / 2)
        ((p.outRight - p.outLeft) / 2) u := fun u => by simp [pictureRadius]
  have hfix : ∀ u, ‖pictureCircle p ε (1, u) - ((p.outLeft + p.outRight) / 2 : ℝ)‖ =
      (p.outRight - p.outLeft) / 2 := fun u => by
    rw [hc, pictureCircle, add_sub_cancel_left, hrad]
    exact (norm_mul_sub_eq_iff he u (outerRadius_spec he u).1).2 rfl
  have hΘ : ∀ {z : ℂ}, ‖z - ((p.outLeft + p.outRight) / 2 : ℝ)‖ = (p.outRight - p.outLeft) / 2 →
      Θ 1 z = z := fun {z} hz =>
    h.isSupportedFamily.eq_of_notMem 1 fun hV => (norm_of_mem_farSide hV).1.ne hz
  ext w
  rw [roundCircle, mem_ofPred_eq, roundForm_eq_zero_iff
    (by linarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt]),
    mem_sphere_iff_norm]
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨u, rfl⟩
    simp only [hΘ (hfix u), hfix]
  · have hwc : w ≠ ((p.oldLeft + p.oldRight) / 2 : ℝ) := by
      rintro rfl
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hw
      exact he.ne hw
    obtain ⟨u, hu⟩ := exists_eq_ray hwc
    have hwu : w = pictureCircle p ε (1, u) := by
      have hpos := norm_pos_iff.2 (sub_ne_zero.2 hwc)
      rw [pictureCircle, hrad, ← (norm_mul_sub_eq_iff he u hpos).1 ?_]
      · exact hu
      · rw [← hw, hc]
        nth_rw 2 [hu]
        rw [add_sub_cancel_left]
    exact ⟨u, by simp only [← hwu, hΘ hw]⟩

/-- At the beginning the moved circle is the slid one. -/
theorem range_picture_zero : (range fun u => Θ 1 (pictureCircle p ε (0, u))) =
    (roundCircle p.oldLeft p.oldRight \ (Θ 1 ∘ oldChart p ε) '' {v ∈ slideRing | v.re = 2}) ∪
      (Θ 1 ∘ oldChart p ε) '' {v ∈ slideRing | v.re = slideProfile v.im} := by
  have hε := h.rate_pos
  have hR : 0 < (p.oldRight - p.oldLeft) / 2 := by linarith [p.old_lt]
  have hpt : ∀ u : Circle, pictureCircle p ε (0, u) =
      oldChart p ε ⟨slideProfile (-((u : ℂ).arg / ε)), -((u : ℂ).arg / ε)⟩ := fun u => by
    rw [oldChart, ringChart_arg hε.ne', slideProfile_neg]
    simp [pictureCircle, pictureRadius, slideRadius]
  -- outside the ring the line and the slid line agree
  have hfar : ∀ {x y : ℝ}, |x| ≤ 2 → 2 ≤ ‖(⟨x, y⟩ : ℂ)‖ → (⟨x, y⟩ : ℂ) ∉ slideRing →
      slideProfile y = 2 := fun {x y} hx h2 hv => by
    have h10 : 10 ≤ ‖(⟨x, y⟩ : ℂ)‖ := not_lt.1 fun h => hv ⟨by linarith, h⟩
    exact slideProfile_of_ge (by linarith [Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩])
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨u, rfl⟩
    simp only [hpt]
    set y : ℝ := -((u : ℂ).arg / ε) with hy
    by_cases hv : (⟨slideProfile y, y⟩ : ℂ) ∈ slideRing
    · exact Or.inr ⟨_, ⟨hv, rfl⟩, rfl⟩
    · have h2 := hfar (abs_le.2 (slideProfile_mem y)) (two_le_norm_slideProfile y) hv
      refine Or.inl ⟨(h.mem_old_iff _).2 h2, ?_⟩
      rintro ⟨w, ⟨hw, -⟩, e⟩
      refine hv (eq_of_ringChart_eq hR hε ((h.isSupportedFamily.bijective 1).1 e) ?_ ▸ hw)
      have h3 : ε * (w.im - y) = ε * w.im + (u : ℂ).arg := by rw [hy]; field_simp; ring
      show |ε * (w.im - y)| < 2 * π
      rw [h3]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_of_pos hε]
      nlinarith [(Complex.abs_im_le_norm w).trans_lt hw.2, Real.pi_gt_three, h.rate_lt,
        Complex.abs_arg_le_pi (u : ℂ)]
  · rintro z ⟨hz, hzn⟩
    have hzc := mem_sphere_iff_norm.1 ((roundForm_eq_zero_iff p.old_lt.le z).1 hz)
    obtain ⟨u, hu⟩ := exists_eq_ray (w := z) (c := ((p.oldLeft + p.oldRight) / 2 : ℝ)) fun e => by
      rw [e, sub_self, norm_zero] at hzc
      exact hR.ne hzc
    have hw : oldChart p ε ⟨2, -((u : ℂ).arg / ε)⟩ = z := by
      rw [oldChart, ringChart_arg hε.ne', hu, hzc]
      simp
    have hz1 : Θ 1 z = z := h.apply_eq (Or.inl hzc.le)
    have h2 : slideProfile (-((u : ℂ).arg / ε)) = 2 :=
      hfar (x := 2) (by norm_num) ((le_abs_self _).trans (Complex.abs_re_le_norm ⟨2, _⟩)) fun hr =>
        hzn ⟨_, ⟨hr, rfl⟩, by rw [comp_apply, hw, hz1]⟩
    exact ⟨u, by simp only [hpt, h2, hw, hz1]⟩
  · rintro _ ⟨v, ⟨hv, hv2⟩, rfl⟩
    have h1 := abs_lt.1 ((Complex.abs_im_le_norm v).trans_lt hv.2)
    have harg : ((Circle.exp (-(ε * v.im)) : Circle) : ℂ).arg = -(ε * v.im) :=
      Circle.arg_exp (by nlinarith [Real.pi_gt_three, h.rate_lt])
        (by nlinarith [Real.pi_gt_three, h.rate_lt])
    refine ⟨Circle.exp (-(ε * v.im)), ?_⟩
    simp only [hpt, harg, neg_div, neg_neg, mul_div_cancel_left₀ _ hε.ne', ← hv2, comp_apply,
      Complex.eta]

end IsSlideIsotopy

/-- **The picture of a handleslide.** In a chart `g` of the pants the kept circle is the unit
circle and the old circle is a line. The circle that comes from pushing the line over the disc
moves through embedded circles of the pants, off the kept circle, to the outer circle. -/
theorem exists_slidePicture (p : PantsShape) {δ : ℝ} (hδ : p.IsSmall δ) :
    ∃ (g : ℂ → ℂ) (f : ℝ × Circle → ℂ), BP.IsDisc g (ball 0 12) ∧
      (∀ v, 2 / 5 < ‖v‖ → ‖v‖ < 12 →
        g v ∈ (p.enlarge hδ).pants \ roundCircle p.outLeft p.outRight) ∧
      g '' sphere 0 1 = roundCircle p.keptLeft p.keptRight ∧
      (∀ v ∈ ball (0 : ℂ) 12, (g v ∈ roundCircle p.oldLeft p.oldRight ↔ v.re = 2)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => f (t, u)) ∧
        (range fun u => f (t, u)) ⊆ p.pants \ roundCircle p.keptLeft p.keptRight) ∧
      (range fun u => f (0, u)) =
        (roundCircle p.oldLeft p.oldRight \ g '' {v ∈ slideRing | v.re = 2}) ∪
          g '' {v ∈ slideRing | v.re = slideProfile v.im} ∧
      (range fun u => f (1, u)) = roundCircle p.outLeft p.outRight := by
  obtain ⟨ε, Θ, h⟩ := exists_isSlideIsotopy p hδ
  exact ⟨Θ 1 ∘ oldChart p ε, fun q => Θ 1 (pictureCircle p ε q), h.isDisc,
    fun v hv hv' => h.mem_enlarge hv hv', h.image_sphere, fun v _ => h.mem_old_iff v,
    (h.isSupportedFamily.contDiff 1).contMDiff.comp h.contMDiff_pictureCircle,
    fun t ht => ⟨h.isSmoothEmbedding_picture ht,
      range_subset_iff.2 fun u => h.apply_pictureCircle_mem ht u⟩,
    h.range_picture_zero, h.range_picture_one⟩

end FurtherProofs.KuperbergFramed
