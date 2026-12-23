/-
The coordinates on the symplectisation that a family of lines gives.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinates from a family of lines

A point of the symplectisation near a chord is given by its line `ζ` and by the complex number
`log t + i z`, for its position `z` on the line and the length `t` of its covector.  An almost
complex structure for which `ζ` is holomorphic is the standard one in these coordinates, up to a
term in the last one.

## Main definitions

* `KnotContact.LineFamily.chart`: the point with given coordinates.

## Main results

* `KnotContact.LineFamily.IsContact.apply_fderiv_chart`: the structure in the coordinates.
* `KnotContact.LineFamily.IsContact.add_apply_eq_zero_iff`: the equation of holomorphic curves.
* `KnotContact.LineFamily.IsContact.exists_coordinates`: the coordinates are smooth.
-/

open Set Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.LineFamily

variable (F : LineFamily)

/-- The point on the line `ζ` with the position `z` and a covector of length `t`, for
`G = log t + i z`. -/
def chart (p : (ℂ × ℂ) × ℂ) : Phase :=
  F.point p.1 p.2.im (Real.exp p.2.re)

variable {F} {J : Phase → Phase →L[ℝ] Phase} {r b : ℝ}

namespace IsContact

variable (hF : F.IsContact r b)

include hF

theorem contDiffOn_chart : ContDiffOn ℝ ∞ F.chart (ball 0 r ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : (ℂ × ℂ) × ℂ => (F.base p.1, F.direction p.1))
      (ball 0 r ×ˢ univ) := hF.contDiffOn.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have h2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  exact (h1.fst.add (h2.contDiffOn.smul h1.snd)).prodMk (h3.exp.contDiffOn.smul h1.snd)

theorem hasFDerivAt {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) :
    HasFDerivAt F.base (fderiv ℝ F.base ζ) ζ ∧
      HasFDerivAt F.direction (fderiv ℝ F.direction ζ) ζ := by
  have h := (hF.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by simp)
  exact ⟨h.fst.hasFDerivAt, h.snd.hasFDerivAt⟩

/-- The derivative of the coordinates. -/
theorem fderiv_chart {p : (ℂ × ℂ) × ℂ} (hp : p.1 ∈ ball 0 r) (v : (ℂ × ℂ) × ℂ) :
    fderiv ℝ F.chart p v = F.lift p.1 p.2.im (Real.exp p.2.re) v.1 +
      ((v.2.im - F.slope p.1 v.1) • F.direction p.1,
        (Real.exp p.2.re * v.2.re) • F.direction p.1) := by
  obtain ⟨h1, h2⟩ := hF.hasFDerivAt hp
  have h3 := h1.comp p hasFDerivAt_fst
  have h4 := h2.comp p hasFDerivAt_fst
  have h5 : HasFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.2.im) _ p :=
    Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have h6 : HasFDerivAt (fun p : (ℂ × ℂ) × ℂ => p.2.re) _ p :=
    Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have h7 : HasFDerivAt F.chart _ p := (h3.add (h5.smul h4)).prodMk (h6.exp.smul h4)
  rw [h7.fderiv]
  refine Prod.ext ?_ ?_
  · simp [lift, sub_smul]
    abel
  · simp [lift]

/-- The covectors of a family of lines do not grow along it. -/
theorem inner_direction {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) (v : ℂ × ℂ) :
    ⟪F.direction ζ, fderiv ℝ F.direction ζ v⟫ = 0 := by
  have h1 := (hF.hasFDerivAt hζ).2
  have h2 := (h1.inner ℝ h1).unique ((hasFDerivAt_const (1 : ℝ) ζ).congr_of_eventuallyEq ?_)
  · have := congrArg (fun L => L v) h2
    simp [real_inner_comm (F.direction ζ)] at this
    linarith
  · filter_upwards [isOpen_ball.mem_nhds hζ] with ξ hξ
    rw [real_inner_self_eq_norm_sq, hF.norm_direction ξ hξ, one_pow]

/-- A direction along which the lines do not turn and do not move is zero. -/
theorem eq_zero_of_fderiv {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) {v : ℂ × ℂ}
    (h1 : fderiv ℝ F.direction ζ v = 0) {c : ℝ}
    (h2 : fderiv ℝ F.base ζ v = c • F.direction ζ) : v = 0 := by
  have hn := isOpen_ball.mem_nhds hζ
  have hb : ContDiffAt ℝ 2 F.base ζ :=
    (hF.contDiffOn.contDiffAt hn).fst.of_le (WithTop.coe_le_coe.2 le_top)
  have hB : HasFDerivAt (fderiv ℝ F.base) (fderiv ℝ (fderiv ℝ F.base) ζ) ζ :=
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hx : ζ.1.re ∈ Ioo (-r) r := abs_lt.1 <| ((Complex.abs_re_le_norm _).trans
    (norm_fst_le ζ)).trans_lt (mem_ball_zero_iff.1 hζ)
  have hR := ((hF.contDiffOn_density.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt
    (by simp)).hasDerivAt
  have key (v w : ℂ × ℂ) : ⟪F.direction ζ, fderiv ℝ (fderiv ℝ F.base) ζ w v⟫ +
      ⟪fderiv ℝ F.direction ζ w, fderiv ℝ F.base ζ v⟫ =
      -((deriv F.density ζ.1.re * w.1.re * ζ.1.im + F.density ζ.1.re * w.1.im) * v.1.re +
        w.2.im * v.2.re) := by
    have h3 : HasFDerivAt (fun ξ : ℂ × ℂ => ξ.1.re) _ ζ :=
      Complex.reCLM.hasFDerivAt.comp ζ hasFDerivAt_fst
    have h4 : HasFDerivAt (fun ξ : ℂ × ℂ => ξ.1.im) _ ζ :=
      Complex.imCLM.hasFDerivAt.comp ζ hasFDerivAt_fst
    have h5 : HasFDerivAt (fun ξ : ℂ × ℂ => ξ.2.im) _ ζ :=
      Complex.imCLM.hasFDerivAt.comp ζ hasFDerivAt_snd
    have h6 := ((((hR.comp_hasFDerivAt ζ h3).mul h4).mul_const v.1.re).add
      (h5.mul_const v.2.re)).neg
    have h7 := ((hF.hasFDerivAt hζ).2.inner ℝ (hB.clm_apply (hasFDerivAt_const v ζ))).unique
      (h6.congr_of_eventuallyEq ?_)
    · have h8 := congrArg (fun L => L w) h7
      simp at h8
      rw [h8]
      ring
    · filter_upwards [hn] with ξ hξ
      rw [hF.inner_fderiv ξ hξ v]
      rfl
  have h3 (w : ℂ × ℂ) : F.density ζ.1.re * (w.1.im * v.1.re - v.1.im * w.1.re) +
      (w.2.im * v.2.re - v.2.im * w.2.re) = 0 := by
    have h4 := key v w
    have h5 := key w v
    rw [h1, inner_zero_left, (hb.isSymmSndFDerivAt (by simp)).eq] at h5
    rw [h2, real_inner_smul_right, real_inner_comm (F.direction ζ) (fderiv ℝ F.direction ζ w),
      hF.inner_direction hζ] at h4
    linarith
  have hpos := hF.density_pos _ hx
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simpa [hpos.ne'] using h3 (Complex.I, 0)
  · simpa [hpos.ne'] using h3 (1, 0)
  · simpa using h3 (0, Complex.I)
  · simpa using h3 (0, 1)

theorem direction_ne_zero {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r) : F.direction ζ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hF.norm_direction ζ hζ]; exact one_ne_zero)

theorem eq_zero_of_fderiv_chart {p : (ℂ × ℂ) × ℂ} (hp : p.1 ∈ ball 0 r) {v : (ℂ × ℂ) × ℂ}
    (hv : fderiv ℝ F.chart p v = 0) : v = 0 := by
  rw [hF.fderiv_chart hp] at hv
  have h0 := hF.direction_ne_zero hp
  have h1 : Real.exp p.2.re • fderiv ℝ F.direction p.1 v.1 +
      (Real.exp p.2.re * v.2.re) • F.direction p.1 = 0 := congrArg Prod.snd hv
  have h2 : fderiv ℝ F.base p.1 v.1 + p.2.im • fderiv ℝ F.direction p.1 v.1 +
      F.slope p.1 v.1 • F.direction p.1 + (v.2.im - F.slope p.1 v.1) • F.direction p.1 = 0 :=
    congrArg Prod.fst hv
  have h3 : v.2.re = 0 := by
    have h4 := congrArg (inner ℝ (F.direction p.1)) h1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hF.inner_direction hp,
      real_inner_self_eq_norm_sq, hF.norm_direction _ hp] at h4
    simpa using h4
  have h4 : fderiv ℝ F.direction p.1 v.1 = 0 := by simpa [h3] using h1
  have h5 : fderiv ℝ F.base p.1 v.1 = -v.2.im • F.direction p.1 := by
    rw [h4, smul_zero, add_zero, add_assoc, ← add_smul, add_sub_cancel] at h2
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h2
  have h6 := hF.eq_zero_of_fderiv hp h4 h5
  rw [h6, map_zero, eq_comm, smul_eq_zero_iff_left h0, neg_eq_zero] at h5
  exact Prod.ext h6 (Complex.ext h3 h5)

theorem injOn_chart : InjOn F.chart (ball 0 r ×ˢ (Complex.im ⁻¹' Ioo (-r) (b + r))) := by
  rintro p hp q hq h
  have h1 : Real.exp p.2.re • F.direction p.1 = Real.exp q.2.re • F.direction q.1 :=
    congrArg Prod.snd h
  have h2 : Real.exp p.2.re = Real.exp q.2.re := by
    simpa [norm_smul, hF.norm_direction _ hp.1, hF.norm_direction _ hq.1] using congrArg norm h1
  have h3 : F.direction p.1 = F.direction q.1 :=
    smul_right_injective _ (Real.exp_pos q.2.re).ne' (by simpa only [h2] using h1)
  have h4 := hF.injOn (x₁ := (p.1, p.2.im)) (x₂ := (q.1, q.2.im)) ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩
    (Prod.ext (congrArg Prod.fst h :) (congrArg (fun x => (1 : ℝ) • x) h3))
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
  exact Prod.ext h5 (Complex.ext (Real.exp_injective h2) h6)

/-- **The almost complex structure in the coordinates.** -/
theorem apply_fderiv_chart (hJ : IsCylindrical J) (hs : F.IsSplit J r b) {p : (ℂ × ℂ) × ℂ}
    (hp : p.1 ∈ ball 0 r) (hp' : p.2.im ∈ Ioo (-r) (b + r)) (v : (ℂ × ℂ) × ℂ) :
    J (F.chart p) (fderiv ℝ F.chart p v) = fderiv ℝ F.chart p (Complex.I • v.1,
      Complex.I * (v.2 + F.slope p.1 (Complex.I • v.1)) + F.slope p.1 v.1) := by
  have ht := Real.exp_pos p.2.re
  set t := Real.exp p.2.re with ht'
  have h2 : (F.chart p).2 = t • F.direction p.1 := rfl
  have hn : ‖(F.chart p).2‖ = t := by
    rw [h2, norm_smul, hF.norm_direction _ hp, mul_one, Real.norm_of_nonneg ht.le]
  have key (a b : ℝ) : J (F.chart p) (a • F.direction p.1, (t * b) • F.direction p.1) =
      (b • F.direction p.1, (t * -a) • F.direction p.1) := by
    have h3 := hJ.apply_reebPlane (x := F.chart p) (norm_pos_iff.1 (by rwa [hn])) (t⁻¹ * a) b
    rw [hn, h2] at h3
    simp only [smul_smul] at h3
    rw [mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul, mul_comm b t, mul_assoc b,
      inv_mul_cancel₀ ht.ne', mul_one, mul_comm _ t] at h3
    exact h3
  rw [hF.fderiv_chart hp, hF.fderiv_chart hp, map_add, key]
  refine congrArg₂ (· + ·) (hs _ hp _ hp' t ht v.1) ?_
  congr 2 <;> simp [t, neg_add_eq_sub]

/-- **The equation of holomorphic curves in the coordinates**, for their derivatives `v` and `w`
along the real and the imaginary axis. -/
theorem add_apply_eq_zero_iff (hJ : IsCylindrical J) (hs : F.IsSplit J r b) {p : (ℂ × ℂ) × ℂ}
    (hp : p.1 ∈ ball 0 r) (hp' : p.2.im ∈ Ioo (-r) (b + r)) (v w : (ℂ × ℂ) × ℂ) :
    fderiv ℝ F.chart p v + J (F.chart p) (fderiv ℝ F.chart p w) = 0 ↔
      v.1 + Complex.I • w.1 = 0 ∧ v.2 + Complex.I * w.2 =
        Complex.I * (F.slope p.1 v.1 + Complex.I * F.slope p.1 w.1) := by
  rw [hF.apply_fderiv_chart hJ hs hp hp', ← map_add]
  have h1 (u : (ℂ × ℂ) × ℂ) : fderiv ℝ F.chart p u = 0 ↔ u = 0 :=
    ⟨hF.eq_zero_of_fderiv_chart hp, fun h => by rw [h, map_zero]⟩
  rw [h1, Prod.ext_iff]
  refine and_congr_right fun h2 => ?_
  have h3 : F.slope p.1 (Complex.I • w.1) = -F.slope p.1 v.1 := by
    have h4 : Complex.I • w.1 = -v.1 := (neg_eq_of_add_eq_zero_right h2).symm
    rw [h4]
    simp [slope]
    ring
  simp only [Prod.snd_add, Prod.snd_zero, h3]
  push_cast
  constructor <;> intro h
  · linear_combination h - F.slope p.1 w.1 * Complex.I_sq
  · linear_combination h + F.slope p.1 w.1 * Complex.I_sq

/-- **The coordinates are smooth.** -/
theorem exists_coordinates : ∃ c : Phase → (ℂ × ℂ) × ℂ, IsOpen (F.region r b) ∧
    ContDiffOn ℝ ∞ c (F.region r b) ∧ ∀ y ∈ F.region r b, (c y).1 ∈ ball 0 r ∧
      (c y).2.im ∈ Ioo (-r) (b + r) ∧ F.chart (c y) = y := by
  set e : Phase ≃L[ℝ] (ℂ × ℂ) × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set S : Set ((ℂ × ℂ) × ℂ) := ball 0 r ×ˢ (Complex.im ⁻¹' Ioo (-r) (b + r)) with hS
  have hSo : IsOpen S := isOpen_ball.prod (isOpen_Ioo.preimage Complex.continuous_im)
  have hch : ContDiffOn ℝ ∞ F.chart S := hF.contDiffOn_chart.mono fun p hp => ⟨hp.1, mem_univ _⟩
  have hbij : ∀ p ∈ S, Function.Bijective (fderiv ℝ (e ∘ F.chart) p) := fun p hp => by
    have h : Function.Injective (fderiv ℝ (e ∘ F.chart) p : (ℂ × ℂ) × ℂ →ₗ[ℝ] (ℂ × ℂ) × ℂ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => hF.eq_zero_of_fderiv_chart hp.1 ?_
      rw [ContinuousLinearMap.coe_coe, e.comp_fderiv] at hv
      exact e.map_eq_zero_iff.1 hv
    exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  obtain ⟨h1, h2⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hSo
    (e.contDiff.comp_contDiffOn hch) (e.injective.comp_injOn hF.injOn_chart) hbij
  have h3 : F.region r b = F.chart '' S := by
    ext y
    constructor
    · rintro ⟨ζ, hζ, z, hz, t, ht, rfl⟩
      exact ⟨(ζ, ⟨Real.log t, z⟩), ⟨hζ, hz⟩, by simp [chart, Real.exp_log ht]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, p.2.im, hp.2, _, Real.exp_pos _, rfl⟩
  rw [image_comp, ← h3] at h1 h2
  refine ⟨fun y => Function.invFunOn (e ∘ F.chart) S (e y), ?_,
    h2.comp e.contDiff.contDiffOn (mapsTo_image _ _), fun y hy => ?_⟩
  · rw [← e.injective.preimage_image (F.region r b)]
    exact h1.preimage e.continuous
  · have h5 : e y ∈ e ∘ F.chart '' S := by
      rw [image_comp, ← h3]
      exact mem_image_of_mem _ hy
    have h6 := Function.invFunOn_mem h5
    exact ⟨h6.1, h6.2, e.injective (Function.invFunOn_eq h5)⟩

end IsContact

end KnotContact.LineFamily

end
