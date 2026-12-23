/-
The squares of the coupons in the pictures of framed links over 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.PictureMap

/-!
# The coupons of a picture

The coupon of a foot fills a disc inside a sphere round this foot.  Its bases are arcs of the
sphere, and the ribbons that cross the sphere radially are attached to them.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_couponSquare_eq`: the points of the bases.
* `FurtherNotions.RelativeHandlebody.isLegAt_couponSquare`: radial ribbons are attached to the coupon.
-/

open Set Function Metric Topology RibbonGraphB
open Real (sin cos)
open scoped ContDiff Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The reflection of a foot -/

/-- The map `mirror e` is its own inverse. -/
theorem mirror_mirror (e : Bool) (v : Space) : mirror e (mirror e v) = v := by
  ext i
  cases e <;> fin_cases i <;> simp [mirror]

/-- The map `mirror e` commutes with multiples. -/
theorem mirror_smul (e : Bool) (a : ℝ) (v : Space) : mirror e (a • v) = a • mirror e v := by
  ext i
  cases e <;> fin_cases i <;> simp [mirror]

/-- The map `mirror e` commutes with differences. -/
theorem mirror_sub (e : Bool) (v w : Space) : mirror e (v - w) = mirror e v - mirror e w := by
  ext i
  cases e <;> fin_cases i <;> simp [mirror]
  ring

/-- The map `mirror e` preserves lengths. -/
theorem norm_mirror (e : Bool) (v : Space) : ‖mirror e v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  cases e <;> simp [mirror]

/-- The map `mirror e` is smooth. -/
theorem contDiff_mirror (e : Bool) : ContDiff ℝ ∞ (mirror e) := by
  rw [contDiff_euclidean]
  intro i
  cases e <;> fin_cases i <;> simp [mirror] <;> fun_prop

/-- The derivative of the coordinates of the cube at the point `p` in the direction `u`. -/
theorem fderiv_toCube (h : ℝ) (p u : Space) : fderiv ℝ (toCube h) p u =
    (-(1 / (1 + p 1 ^ 2) / π * u 1), 1 / (1 + p 0 ^ 2) / π * u 0, u 2 / (h + 2)) := by
  have hp : ∀ i, HasFDerivAt (fun p : Space => p i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasDerivAt_toUnitInterval (-p 1)).comp_hasFDerivAt p (hp 1).neg
  have h2 := (hasDerivAt_toUnitInterval (p 0)).comp_hasFDerivAt p (hp 0)
  have h3 := ((hp 2).add_const 1).mul_const (h + 2)⁻¹
  have h4 : HasFDerivAt (toCube h) _ p := h1.prodMk (h2.prodMk h3)
  rw [h4.fderiv]
  simp
  ring

/-! ### The squares -/

/-- The square of the coupon of the foot `e` is the square for the first foot, moved by `mirror e`.
-/
theorem couponSquare_eq (r : ℝ) (e : Bool) (q : ℝ × ℝ) :
    couponSquare r e q = mirror e (couponSquare r false q) := by
  ext i
  cases e <;> fin_cases i <;> simp [couponSquare, mirror]

/-- The square of a coupon is a smooth map. -/
theorem contDiff_couponSquare (r : ℝ) (e : Bool) : ContDiff ℝ ∞ (couponSquare r e) := by
  refine (contDiff_mirror e).comp (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The angle under which the points of a coupon are seen. -/
theorem cos_angle_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < cos ((2 * x - 1) * (π / 4)) := by
  have := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- The points of the coupon on the sphere are those of its bases. -/
theorem norm_couponSquare_eq_iff {r : ℝ} (hr : 0 < r) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ‖couponSquare r e q‖ = r ↔ ∃ top, q.2 = level top := by
  have h1 := cos_angle_pos hq.1
  have h2 := Real.sin_sq_add_cos_sq ((2 * q.1 - 1) * (π / 4))
  have h3 : ‖couponSquare r e q‖ ^ 2 = r ^ 2 + ((2 * q.2 - 1) ^ 2 - 1) *
      (r ^ 2 * cos ((2 * q.1 - 1) * (π / 4)) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    cases e <;> simp only [couponSquare, mirror] <;> simp <;> linear_combination r ^ 2 * h2
  rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, h3, add_eq_left, mul_eq_zero, or_iff_left (by positivity)]
  constructor
  · intro h
    have h4 : q.2 * (q.2 - 1) = 0 := by linear_combination h / 4
    rcases mul_eq_zero.1 h4 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, sub_eq_zero.1 h⟩
  · rintro ⟨top, h⟩
    rw [h]
    cases top <;> norm_num [level]

/-- The coupon is embedded. -/
theorem injOn_couponSquare {r : ℝ} (hr : 0 < r) (e : Bool) :
    InjOn (couponSquare r e) unitSquare := by
  have hπ := Real.pi_pos
  intro q hq q' hq' h
  rw [couponSquare_eq, couponSquare_eq r e q'] at h
  have h := (mirror_mirror e _).symm.trans ((congrArg (mirror e) h).trans (mirror_mirror e _))
  have h0 := congrArg (fun v : Space => v 0) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp only [couponSquare, mirror] at h0 h2
  simp at h0 h2
  have h3 : (2 * q.1 - 1) * (π / 4) = (2 * q'.1 - 1) * (π / 4) := by
    refine Real.injOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ (h0.resolve_right hr.ne')
    all_goals nlinarith [hq.1.1, hq.1.2, hq'.1.1, hq'.1.2]
  have h4 : q.1 = q'.1 := by
    have := mul_right_cancel₀ (by positivity) h3
    linarith
  have h5 := cos_angle_pos hq.1
  rw [← h3] at h2
  have h6 := mul_right_cancel₀ (mul_pos hr h5).ne' h2
  exact Prod.ext h4 (by linarith)

/-- The points of a quarter of a circle in polar coordinates. -/
theorem exists_angle {r a l : ℝ} (hr : 0 < r) (hal : |a| < l) (h : a ^ 2 + l ^ 2 = r ^ 2) :
    ∃ x ∈ Ioo (0 : ℝ) 1, r * sin ((2 * x - 1) * (π / 4)) = a ∧
      r * cos ((2 * x - 1) * (π / 4)) = l := by
  have hπ := Real.pi_pos
  have hl : 0 < l := (abs_nonneg _).trans_lt hal
  have hs : √(1 + (a / l) ^ 2) = r / l := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linarith
  obtain ⟨h3, h4⟩ := abs_lt.1 hal
  have h5 : Real.arctan (a / l) < π / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono ((div_lt_one hl).2 h4)
  have h6 : -(π / 4) < Real.arctan (a / l) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    refine Real.arctan_strictMono ?_
    rw [lt_div_iff₀ hl]
    linarith
  have h7 : (2 * (1 / 2 + 2 / π * Real.arctan (a / l)) - 1) * (π / 4) = Real.arctan (a / l) := by
    field_simp
    ring
  have h8 : 2 / π * Real.arctan (a / l) < 1 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hπ]
    linarith
  have h9 : -(1 / 2) < 2 / π * Real.arctan (a / l) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hπ]
    linarith
  refine ⟨1 / 2 + 2 / π * Real.arctan (a / l), ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [h7, Real.sin_arctan, hs]
    field_simp
  · rw [h7, Real.cos_arctan, hs]
    field_simp

/-- **The points of the bases.**  A point of the sphere in the plane of the picture, closer to the
vertical axis than to the horizontal one, lies on a base of the coupon. -/
theorem exists_couponSquare_eq {r : ℝ} (hr : 0 < r) (e : Bool) {v : Space} (hv : ‖v‖ = r)
    (h1 : v 1 = 0) (h02 : |v 0| < |v 2|) {top : Bool} (htop : 0 < outward top * v 2) :
    ∃ x ∈ Ioo (0 : ℝ) 1, couponSquare r e (x, level top) = v := by
  have h2 : |v 2| = outward top * v 2 := by
    rw [← abs_of_pos htop, abs_mul]
    cases top <;> simp [outward]
  have h3 : (mirror e v 0) ^ 2 + (outward top * v 2) ^ 2 = r ^ 2 := by
    rw [← hv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h1, ← h2, sq_abs]
    cases e <;> simp [mirror]
  obtain ⟨x, hx, h4, h5⟩ := exists_angle hr (by rw [← h2]; cases e <;> simpa [mirror] using h02) h3
  refine ⟨x, hx, ?_⟩
  rw [couponSquare, ← mirror_mirror e v]
  simp only [h4, h5]
  congr 1
  ext i
  fin_cases i
  · rfl
  · exact h1.symm
  · cases top <;> simp [level, outward, mirror]
    norm_num

/-! ### The squares in the cube -/

/-- A foot that is not rotated and has the radius `r₀`. -/
def IsUprightFoot (φ : AttachingMap) (e : Bool) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∀ v ∈ closedBall (0 : Space) 2, φ e v = φ e 0 + r₀ • mirror e v

variable {φ : AttachingMap} {e : Bool} {r₀ r h : ℝ}

/-- The differential of the square of a coupon in the cube. -/
theorem fderiv_toCube_couponSquare (hφ : IsUprightFoot φ e r₀) (h : ℝ) (hr0 : 0 ≤ r) (hr2 : r < 2)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (a b : ℝ) :
    fderiv ℝ (fun q => toCube h (φ e (couponSquare r e q))) q (a, b) =
      (0, 1 / (1 + φ e (couponSquare r e q) 0 ^ 2) / π *
        (r₀ * (r * cos ((2 * q.1 - 1) * (π / 4)) * (π / 2) * a)),
        r₀ * (2 * b * (r * cos ((2 * q.1 - 1) * (π / 4))) -
          (2 * q.2 - 1) * (r * sin ((2 * q.1 - 1) * (π / 4)) * (π / 2) * a)) / (h + 2)) := by
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (toUnitInterval (-φ e 0 1), toUnitInterval (φ e 0 0 +
    r₀ * (r * sin ((2 * q.1 - 1) * (π / 4)))), (φ e 0 2 +
    r₀ * ((2 * q.2 - 1) * (r * cos ((2 * q.1 - 1) * (π / 4)))) + 1) * (h + 2)⁻¹) with hF
  have h1 : (fun q => toCube h (φ e (couponSquare r e q))) =ᶠ[𝓝 q] F := by
    have h2 : ∀ᶠ q' in 𝓝 q, ‖couponSquare r e q'‖ < 2 :=
      (contDiff_couponSquare r e).continuous.norm.continuousAt.eventually
        (gt_mem_nhds ((norm_couponSquare_le hr0 e hq).trans_lt hr2))
    filter_upwards [h2] with q' hq'
    rw [hφ.2 _ (mem_closedBall_zero_iff.2 hq'.le), couponSquare_eq, mirror_mirror]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [toCube, couponSquare, mirror, hF, div_eq_mul_inv]
  have h3 : φ e (couponSquare r e q) 0 =
      φ e 0 0 + r₀ * (r * sin ((2 * q.1 - 1) * (π / 4))) := by
    rw [hφ.2 _ (mem_closedBall_zero_iff.2 ((norm_couponSquare_le hr0 e hq).trans hr2.le)),
      couponSquare_eq, mirror_mirror]
    simp [couponSquare, mirror]
  have hq1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hq2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hθ := ((hq1.const_mul 2).sub_const 1).mul_const (π / 4)
  have h4 := (hasDerivAt_toUnitInterval _).comp_hasFDerivAt q
    (((hθ.sin.const_mul r).const_mul r₀).const_add (φ e 0 0))
  have h5 := ((((((hq2.const_mul 2).sub_const 1).mul (hθ.cos.const_mul r)).const_mul r₀).const_add
    (φ e 0 2)).add_const 1).mul_const (h + 2)⁻¹
  have h6 : HasFDerivAt F _ q :=
    (hasFDerivAt_const (toUnitInterval (-φ e 0 1)) q).prodMk (h4.prodMk h5)
  rw [h1.fderiv_eq, h6.fderiv, h3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show _ * (r₀ * (r * (cos _ * (π / 4 * (2 * a))))) = _ * _
    ring
  · simp
    ring

/-- The square of a coupon is immersed in the cube. -/
theorem injective_fderiv_toCube_couponSquare (hφ : IsUprightFoot φ e r₀) (hh : 0 < h) (hr0 : 0 < r)
    (hr2 : r < 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Injective (fderiv ℝ (fun q => toCube h (φ e (couponSquare r e q))) q) := by
  have h1 := cos_angle_pos hq.1
  have h2 := hφ.1
  have h3 := Real.pi_pos
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← Prod.mk.eta (p := v), fderiv_toCube_couponSquare hφ h hr0.le hr2 hq] at hv
  have hv1 : 1 / (1 + φ e (couponSquare r e q) 0 ^ 2) / π *
    (r₀ * (r * cos ((2 * q.1 - 1) * (π / 4)) * (π / 2) * v.1)) = 0 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hv
  have h4 : v.1 = 0 := by
    have h5 : 1 / (1 + φ e (couponSquare r e q) 0 ^ 2) / π *
      (r₀ * (r * cos ((2 * q.1 - 1) * (π / 4)) * (π / 2))) ≠ 0 := by positivity
    refine (mul_eq_zero.1 ?_).resolve_left h5
    rw [← hv1]
    ring
  have hv2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hv
  simp only [h4, mul_zero, sub_zero, Prod.snd_zero] at hv2
  have h6 : v.2 = 0 := by
    have h5 : r₀ * (2 * (r * cos ((2 * q.1 - 1) * (π / 4)))) / (h + 2) ≠ 0 := by positivity
    refine (mul_eq_zero.1 ?_).resolve_left h5
    rw [← hv2]
    ring
  exact Prod.ext h4 h6

/-- The square of a coupon is upright. -/
theorem fderiv_toCube_couponSquare_pos (hφ : IsUprightFoot φ e r₀) (hh : 0 < h) (hr0 : 0 < r)
    (hr2 : r < 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => toCube h (φ e (couponSquare r e q))) q (0, 1)).2.2 := by
  have h1 := cos_angle_pos hq.1
  have h2 := hφ.1
  rw [fderiv_toCube_couponSquare hφ h hr0.le hr2 hq]
  simp only [mul_one, mul_zero, sub_zero]
  positivity

/-- **Radial ribbons are attached to the coupon.** -/
theorem isLegAt_couponSquare (hφ : IsUprightFoot φ e r₀) (hh : 0 < h) (hr0 : 0 < r) (hr2 : r < 2)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {top e' : Bool} {γ ν : ℝ → ℝ × ℝ × ℝ} {p : Space}
    (hp : p = φ e (couponSquare r e (x, level top))) (h1 : γ (level e') = toCube h p)
    (h2 : ∃ a > (0 : ℝ), -outward e' • deriv γ (level e') =
      a • fderiv ℝ (toCube h) p (couponSquare r false (x, level top)))
    (h3 : 0 < (ν (level e')).1) :
    IsLegAt γ ν (fun q => toCube h (φ e (couponSquare r e q))) e' top x := by
  have hq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  have h4 : 0 < cos ((2 * x - 1) * (π / 4)) := cos_angle_pos hq.1
  have h5 := hφ.1
  have h6 := Real.pi_pos
  have h7 := Real.sin_sq_add_cos_sq ((2 * x - 1) * (π / 4))
  have ho' : 2 * level top - 1 = outward top := by cases top <;> norm_num [level, outward]
  obtain ⟨a, ha, h2⟩ := h2
  subst hp
  refine ⟨h1, ⟨a * (sin ((2 * x - 1) * (π / 4)) / cos ((2 * x - 1) * (π / 4)) * (2 / (π * r₀))),
    a / (2 * r₀ * cos ((2 * x - 1) * (π / 4)) ^ 2), by positivity, ?_⟩, ?_⟩
  · rw [h2, fderiv_toCube, fderiv_toCube_couponSquare hφ h hr0.le hr2 hq,
      fderiv_toCube_couponSquare hφ h hr0.le hr2 hq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [couponSquare, mirror]
    · simp [couponSquare, mirror]
      generalize (2 * x - 1) * (π / 4) = θ at h4 ⊢
      field_simp
    · simp [couponSquare, mirror, ho']
      generalize (2 * x - 1) * (π / 4) = θ at h4 h7 ⊢
      field_simp
      linear_combination outward top * h7
  · rw [fderiv_toCube_couponSquare hφ h hr0.le hr2 hq,
      fderiv_toCube_couponSquare hφ h hr0.le hr2 hq]
    have h8 : 0 < 1 / (1 + φ e (couponSquare r e (x, level top)) 0 ^ 2) / π *
        (r₀ * (r * cos ((2 * x - 1) * (π / 4)) * (π / 2))) *
          (r₀ * (2 * (r * cos ((2 * x - 1) * (π / 4)))) / (h + 2)) * (ν (level e')).1 := by
      positivity
    refine h8.trans_eq ?_
    simp only [det3]
    ring

end FurtherNotions.RelativeHandlebody

end
