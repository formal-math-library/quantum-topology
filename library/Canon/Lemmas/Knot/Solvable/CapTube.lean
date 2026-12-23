/-
Tubes that are standard on a cap and lie on one side of a great sphere elsewhere.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeTopology

/-!
# Capped tubes

The 3-sphere is the unit sphere of `ℂ²` and the great sphere is `Re z = 0`.  A tube of a knot is
*capped* on the side `σ = ±1` if it is a standard tube of the great circle on an arc slightly
longer than the half circle on that side and lies strictly on the other side elsewhere.  On the
side `σ` its exterior is then the solid torus `|z| ≤ R |w|`, with the coordinates `ζ = z / |w|`
and `φ = w / |w|`.

## Main results

* `Knot.CappedTube.cayley`, `Knot.CappedTube.mirror`, `Knot.CappedTube.linkPoint`: the
  coordinates.
* `Knot.CappedTube.IsCapped.mem_exterior_iff_of_gap`: the exterior near the side of the cap.
* `Knot.CappedTube.IsCapped.exists_gap`: there is a gap.
-/

open Set Metric Real
open scoped Manifold ComplexConjugate

noncomputable section

namespace Knot.CappedTube

open SphereTube

/-- The 3-sphere in `ℝ⁴`. -/
abbrev Sphere₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### Coordinates -/

/-- The Cayley map, which takes the unit disc onto the right half plane and back. -/
def cayley (u : ℂ) : ℂ := (1 - u) / (1 + u)

/-- The reflection that makes the side `σ` the right side. -/
def mirror (σ : ℝ) (ζ : ℂ) : ℂ := ⟨σ * ζ.re, ζ.im⟩

theorem mirror_mirror {σ : ℝ} (hσ : σ * σ = 1) (ζ : ℂ) : mirror σ (mirror σ ζ) = ζ :=
  Complex.ext (by simp [mirror, ← mul_assoc, hσ]) rfl

theorem norm_mirror {σ : ℝ} (hσ : σ * σ = 1) (ζ : ℂ) : ‖mirror σ ζ‖ = ‖ζ‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, mirror]
  linear_combination ζ.re * ζ.re * hσ

theorem mirror_of_re_eq_zero (σ : ℝ) {ζ : ℂ} (h : ζ.re = 0) : mirror σ ζ = ζ :=
  Complex.ext (by simp [mirror, h]) rfl

theorem mirror_real_smul (σ a : ℝ) (ζ : ℂ) : mirror σ (a • ζ) = a • mirror σ ζ :=
  Complex.ext (by simp [mirror, mul_left_comm]) (by simp [mirror])

theorem continuous_mirror (σ : ℝ) : Continuous (mirror σ) := by
  have : mirror σ = fun ζ : ℂ => ((σ * ζ.re : ℝ) : ℂ) + (ζ.im : ℂ) * Complex.I := by
    funext ζ
    apply Complex.ext <;> simp [mirror]
  rw [this]
  fun_prop

theorem one_add_ne_zero_of_re_nonneg {u : ℂ} (h : 0 ≤ u.re) : 1 + u ≠ 0 := fun e => by
  have := congrArg Complex.re e
  simp at this
  linarith

theorem cayley_cayley {u : ℂ} (h : 1 + u ≠ 0) : cayley (cayley u) = u := by
  have e1 : 1 - cayley u = 2 * u / (1 + u) := by rw [cayley]; field_simp; ring
  have e2 : 1 + cayley u = 2 / (1 + u) := by rw [cayley]; field_simp; ring
  rw [cayley, e1, e2]
  field_simp

theorem one_add_cayley_ne_zero {u : ℂ} (h : 1 + u ≠ 0) : 1 + cayley u ≠ 0 := by
  rw [cayley, one_add_div h]
  exact div_ne_zero (by ring_nf; norm_num) h

theorem re_cayley (u : ℂ) : (cayley u).re = (1 - ‖u‖ ^ 2) / ‖1 + u‖ ^ 2 := by
  simp only [cayley, Complex.div_re, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

theorem norm_cayley_le_one {u : ℂ} (h : 0 ≤ u.re) : ‖cayley u‖ ≤ 1 := by
  rw [cayley, norm_div]
  refine (div_le_one (norm_pos_iff.2 (one_add_ne_zero_of_re_nonneg h))).2 ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  nlinarith

theorem norm_cayley_lt_one {u : ℂ} (h : 0 < u.re) : ‖cayley u‖ < 1 := by
  rw [cayley, norm_div]
  refine (div_lt_one (norm_pos_iff.2 (one_add_ne_zero_of_re_nonneg h.le))).2 ?_
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  nlinarith

theorem norm_cayley_of_re_eq_zero {u : ℂ} (h : u.re = 0) : ‖cayley u‖ = 1 := by
  have h0 := one_add_ne_zero_of_re_nonneg h.ge
  rw [cayley, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, h]

theorem re_cayley_nonneg_of_norm_le {v : ℂ} (h : ‖v‖ ≤ 1) : 0 ≤ (cayley v).re := by
  rw [re_cayley]
  exact div_nonneg (by nlinarith [norm_nonneg v]) (sq_nonneg _)

theorem cayley_neg {u : ℂ} (h : u.re = 0) : conj (cayley (-u)) = cayley u := by
  have hc : conj u = -u := Complex.ext (by simp [h]) (by simp)
  rw [cayley, cayley, map_div₀, map_sub, map_add, map_one, map_neg, hc, neg_neg]

theorem continuousOn_cayley : ContinuousOn cayley {u : ℂ | 1 + u ≠ 0} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => h

/-- The cap of radius `r ≥ 1` reaches little across the imaginary axis. -/
theorem neg_lt_re_of_norm_lt {r : ℝ} (hr : 1 ≤ r) {v : ℂ} (hv : ‖v‖ ≤ 1)
    (h : ‖1 - v‖ < r * ‖1 + v‖) : -(r ^ 2 - 1) < v.re := by
  have h2 : ‖1 - v‖ ^ 2 < r ^ 2 * ‖1 + v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  rw [Complex.sq_norm, Complex.normSq_apply] at hv2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im] at h2
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ r ^ 2 - 1 by nlinarith)
      (show 0 ≤ 1 - (v.re * v.re + v.im * v.im) by linarith),
    mul_nonneg (show (0 : ℝ) ≤ -v.re by nlinarith) (sq_nonneg r)]

/-- The point of the sphere with coordinates `ζ = z / |w|` and `φ = w / |w|`. -/
def linkPoint (φ : Circle) (ζ : ℂ) : Sphere₃ :=
  ⟨(√(1 + ‖ζ‖ ^ 2))⁻¹ • !₂[ζ.re, ζ.im, (φ : ℂ).re, (φ : ℂ).im], by
    rw [mem_sphere_zero_iff_norm, norm_smul, EuclideanSpace.norm_eq, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h := Circle.norm_coe φ
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h
    have hs : ∑ i, ‖(!₂[ζ.re, ζ.im, (φ : ℂ).re, (φ : ℂ).im] : EuclideanSpace ℝ (Fin 4)) i‖ ^ 2 =
        1 + ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm ζ, Complex.normSq_apply ζ]
      simp [Fin.sum_univ_four]
      linarith
    rw [hs, inv_mul_cancel₀ (by positivity)]⟩

theorem zCoord_linkPoint (φ : Circle) (ζ : ℂ) :
    zCoord (linkPoint φ ζ).1 = (√(1 + ‖ζ‖ ^ 2))⁻¹ • ζ := by
  apply Complex.ext <;> simp [zCoord, linkPoint]

theorem wCoord_linkPoint (φ : Circle) (ζ : ℂ) :
    wCoord (linkPoint φ ζ).1 = (√(1 + ‖ζ‖ ^ 2))⁻¹ • (φ : ℂ) := by
  apply Complex.ext <;> simp [wCoord, linkPoint]

theorem linkPoint_apply_zero (φ : Circle) (ζ : ℂ) :
    (linkPoint φ ζ).1 0 = (√(1 + ‖ζ‖ ^ 2))⁻¹ * ζ.re := by
  simp [linkPoint]

theorem continuous_linkPoint : Continuous fun p : Circle × ℂ => linkPoint p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hs : Continuous fun p : Circle × ℂ => √(1 + ‖p.2‖ ^ 2) := by fun_prop
  refine (hs.inv₀ fun p => by positivity).smul ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The point of continuously varying coordinates varies continuously. -/
theorem continuous_linkPoint' {X : Type*} [TopologicalSpace X] {f : X → Circle} {g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => linkPoint (f x) (g x) :=
  continuous_linkPoint.comp (hf.prodMk hg)

theorem norm_sq_zCoord_add (x : Sphere₃) : ‖zCoord x.1‖ ^ 2 + ‖wCoord x.1‖ ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, zCoord, wCoord]
  linarith

theorem coord_ext {x y : Sphere₃} (hz : zCoord x.1 = zCoord y.1) (hw : wCoord x.1 = wCoord y.1) :
    x = y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact congrArg Complex.re hw
  · exact congrArg Complex.im hw

/-- A point off the great circle is the point of its coordinates. -/
theorem exists_eq_linkPoint {x : Sphere₃} (h : wCoord x.1 ≠ 0) :
    ∃ φ : Circle, x = linkPoint φ (‖wCoord x.1‖⁻¹ • zCoord x.1) := by
  have hw : 0 < ‖wCoord x.1‖ := norm_pos_iff.2 h
  refine ⟨⟨‖wCoord x.1‖⁻¹ • wCoord x.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), inv_mul_cancel₀ hw.ne'])⟩, ?_⟩
  have hs : √(1 + ‖‖wCoord x.1‖⁻¹ • zCoord x.1‖ ^ 2) = ‖wCoord x.1‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), Real.sqrt_eq_iff_mul_self_eq
      (by positivity) (by positivity)]
    field_simp
    linarith [norm_sq_zCoord_add x]
  refine coord_ext (Eq.trans ?_ (zCoord_linkPoint _ _).symm)
    (Eq.trans ?_ (wCoord_linkPoint _ _).symm)
  · rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  · rw [hs, inv_inv]
    show wCoord x.1 = ‖wCoord x.1‖ • ((‖wCoord x.1‖⁻¹ • wCoord x.1 : ℂ))
    rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

theorem linkPoint_injective {φ φ' : Circle} {ζ ζ' : ℂ} (h : linkPoint φ ζ = linkPoint φ' ζ') :
    φ = φ' ∧ ζ = ζ' := by
  have hw := congrArg (fun x : Sphere₃ => wCoord x.1) h
  simp only [wCoord_linkPoint] at hw
  have hn := congrArg (‖·‖) hw
  simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs] at hn
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at hn
  have hz := congrArg (fun x : Sphere₃ => zCoord x.1) h
  simp only [zCoord_linkPoint] at hz
  rw [hn] at hw hz
  have hne : (√(1 + ‖ζ'‖ ^ 2))⁻¹ ≠ 0 := by positivity
  exact ⟨Circle.ext ((smul_right_injective ℂ hne) hw), (smul_right_injective ℂ hne) hz⟩

/-- On the boundary of the standard tube the coordinates are `ζ = R e^{it}` and `φ`. -/
theorem linkPoint_eq_tubeMap {R : ℝ} (hR : 0 < R) (φ : Circle) (t : ℝ) :
    linkPoint φ (R • Complex.exp (t * Complex.I)) = tubeMap 0 (t, R⁻¹ • (φ : ℂ)) := by
  have h1 : ‖R • Complex.exp (t * Complex.I)‖ = R := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have h2 : ‖R⁻¹ • (φ : ℂ)‖ = R⁻¹ := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  have hs : (√(1 + R⁻¹ ^ 2))⁻¹ = (√(1 + R ^ 2))⁻¹ * R := by
    have : √(1 + R⁻¹ ^ 2) = √(1 + R ^ 2) / R := by
      rw [show 1 + R⁻¹ ^ 2 = (1 + R ^ 2) / R ^ 2 by field_simp; ring,
        Real.sqrt_div' _ (sq_nonneg R),
        Real.sqrt_sq hR.le]
    rw [this, inv_div, div_eq_inv_mul]
  refine coord_ext ?_ ?_
  · rw [zCoord_linkPoint, coe_tubeMap, zCoord_tubeFun]
    simp only [rho]
    rw [h1, h2, hs, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  · rw [wCoord_linkPoint, coe_tubeMap, wCoord_tubeFun]
    simp only [rho, twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [h1, h2, hs, Complex.real_smul, Complex.real_smul]
    push_cast
    have : (R : ℂ) * (R : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne')
    linear_combination (-(((√(1 + R ^ 2) : ℝ) : ℂ))⁻¹ * (φ : ℂ)) * this

/-! ### Capped tubes -/

variable {L : Link (𝓡 3) Sphere₃ 1}

/-- A tube standard beyond the half circle on the side `σ` and strictly on the other side
elsewhere. -/
structure IsCapped (σ ε c : ℝ) (T : Tube L) : Prop where
  /-- The side is a sign. -/
  sigma : σ * σ = 1
  /-- The standard tube is thin. -/
  eps_pos : 0 < ε
  /-- The standard tube is thin. -/
  eps_lt_one : ε < 1
  /-- The cap reaches beyond the half circle. -/
  gap_pos : 0 < c
  /-- The tube is standard on the cap. -/
  standard : ∀ t (w : ℂ), -c < σ * cos t →
    T 0 (t, w) = tubeMap 0 (t, (ε / √(1 + ‖w‖ ^ 2)) • w)
  /-- Off the half circle the tube lies on the other side. -/
  far : ∀ t (w : ℂ), σ * cos t < 0 → σ * (T 0 (t, w)).1 0 < 0

/-- A gap that separates the cap from the rest of the closed tube. -/
structure IsGap (σ c δ : ℝ) (T : Tube L) : Prop where
  /-- The gap is positive. -/
  pos : 0 < δ
  /-- The gap is small against the cap. -/
  le : 2 * δ ≤ c
  /-- The rest of the closed tube stays beyond the gap. -/
  far_le : ∀ t (w : ℂ), σ * cos t ≤ -c → ‖w‖ ≤ 1 → σ * (T 0 (t, w)).1 0 ≤ -δ

variable {σ ε c δ : ℝ} {T : Tube L}

/-- The radius of the exterior in the coordinate `ζ`. -/
def radius (ε : ℝ) : ℝ := √2 / ε

theorem radius_pos (hε : 0 < ε) : 0 < radius ε := by
  rw [radius]
  positivity

theorem IsCapped.one_le_radius (hT : IsCapped σ ε c T) : 1 ≤ radius ε := by
  rw [radius, le_div_iff₀ hT.eps_pos]
  have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  linarith [hT.eps_lt_one]

/-- The height of a point of the standard tube. -/
theorem tubeMap_apply_zero (t : ℝ) (v : ℂ) :
    (tubeMap 0 (t, v)).1 0 = (√(1 + ‖v‖ ^ 2))⁻¹ * cos t := by
  rw [coe_tubeMap, tubeFun_apply_zero]
  rfl

/-- The side of a point of a capped tube is that of its parameter. -/
theorem IsCapped.nonneg_iff (hT : IsCapped σ ε c T) (t : ℝ) (w : ℂ) :
    0 ≤ σ * (T 0 (t, w)).1 0 ↔ 0 ≤ σ * cos t := by
  by_cases h : σ * cos t < 0
  · exact iff_of_false (hT.far t w h).not_ge h.not_ge
  · rw [not_lt] at h
    refine iff_of_true ?_ h
    rw [hT.standard t w (by linarith [hT.gap_pos]), tubeMap_apply_zero, mul_left_comm]
    positivity

/-- A point of a capped tube is on the great sphere exactly for a vanishing cosine. -/
theorem IsCapped.nonpos_iff (hT : IsCapped σ ε c T) (t : ℝ) (w : ℂ) :
    σ * (T 0 (t, w)).1 0 ≤ 0 ↔ σ * cos t ≤ 0 := by
  by_cases h : σ * cos t < 0
  · exact iff_of_true (hT.far t w h).le h.le
  · rw [not_lt] at h
    rw [hT.standard t w (by linarith [hT.gap_pos]), tubeMap_apply_zero, mul_left_comm]
    exact mul_nonpos_iff_pos_imp_nonpos.trans
      ⟨fun hh => hh.1 (by positivity), fun hh => ⟨fun _ => hh, fun _ => by positivity⟩⟩

/-- **There is a gap.** -/
theorem IsCapped.exists_gap (hT : IsCapped σ ε c T) : ∃ δ, IsGap σ c δ T := by
  set A : Set (ℝ × ℂ) := (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) 1) ∩ {p | σ * cos p.1 ≤ -c} with hA
  have hAc : IsCompact A :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have hF : Continuous fun p : ℝ × ℂ => -(σ * (T 0 p).1 0) := by
    have := T.continuous 0
    fun_prop
  have hmem : ∀ t (w : ℂ), σ * cos t ≤ -c → ‖w‖ ≤ 1 → ∃ p ∈ A, T 0 p = T 0 (t, w) := by
    intro t w ht hw
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t + k * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
      have h := Int.floor_le (-t / (2 * π))
      refine ⟨-⌊t / (2 * π)⌋, ?_, ?_⟩
      · have h1 := Int.floor_le (t / (2 * π))
        rw [le_div_iff₀ (by positivity)] at h1
        push_cast
        linarith
      · have h1 := Int.lt_floor_add_one (t / (2 * π))
        rw [div_lt_iff₀ (by positivity)] at h1
        push_cast
        linarith
    refine ⟨(t + k * (2 * π), w), ⟨⟨hk, mem_closedBall_zero_iff.2 hw⟩, ?_⟩,
      T.apply_add_int_mul 0 t k w⟩
    show σ * cos (t + k * (2 * π)) ≤ -c
    rwa [Real.cos_add_int_mul_two_pi]
  obtain hAe | hAn := A.eq_empty_or_nonempty
  · exact ⟨c / 2, by linarith [hT.gap_pos], by linarith, fun t w ht hw => by
      obtain ⟨p, hp, -⟩ := hmem t w ht hw
      simp [hAe] at hp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hAc.exists_isMinOn hAn hF.continuousOn
  have hpos : 0 < -(σ * (T 0 p₀).1 0) :=
    neg_pos.2 (hT.far p₀.1 p₀.2 (lt_of_le_of_lt hp₀.2 (neg_lt_zero.2 hT.gap_pos)))
  refine ⟨min (c / 2) (-(σ * (T 0 p₀).1 0)), lt_min (by linarith [hT.gap_pos]) hpos,
    by linarith [min_le_left (c / 2) (-(σ * (T 0 p₀).1 0))], fun t w ht hw => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hmem t w ht hw
  have := hmin hp
  simp only [mem_ofPred_eq, hpe] at this
  linarith [min_le_right (c / 2) (-(σ * (T 0 p₀).1 0))]

/-- **Near the side of the cap the open tube is the standard one.** -/
theorem IsCapped.mem_openTube_iff_of_gap (hT : IsCapped σ ε c T) (hδ : IsGap σ c δ T) {x : Sphere₃}
    (hx : -δ < σ * x.1 0) :
    x ∈ T.openTube ↔ radius ε * ‖wCoord x.1‖ < ‖zCoord x.1‖ := by
  have hε := hT.eps_pos
  constructor
  · intro hm
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [mem_ball_zero_iff] at hw
    have ht : -c < σ * cos t := by
      by_contra h
      linarith [hδ.far_le t w (not_lt.1 h) hw.le]
    rw [hT.standard t w ht, coe_tubeMap, norm_zCoord_tubeFun, wCoord_tubeFun]
    have hρ := inv_pos.2 (rho_pos (t, (ε / √(1 + ‖w‖ ^ 2)) • w))
    rw [norm_mul, Complex.norm_real, norm_twist, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hρ, abs_of_pos (by positivity), radius]
    have h2 : √2 * ‖w‖ < √(1 + ‖w‖ ^ 2) := by
      rw [Real.lt_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith [norm_nonneg w]
    have h3 : √2 / ε * (ε / √(1 + ‖w‖ ^ 2) * ‖w‖) < 1 := by
      rw [show √2 / ε * (ε / √(1 + ‖w‖ ^ 2) * ‖w‖) = √2 * ‖w‖ / √(1 + ‖w‖ ^ 2) by field_simp]
      exact (div_lt_one (by positivity)).2 h2
    calc _ = (rho (t, (ε / √(1 + ‖w‖ ^ 2)) • w))⁻¹ *
          (√2 / ε * (ε / √(1 + ‖w‖ ^ 2) * ‖w‖)) := by ring
      _ < _ := mul_lt_of_lt_one_right hρ h3
  · intro hlt
    have hR := hT.one_le_radius
    set a := ‖zCoord x.1‖ with ha
    have ha0 : 0 < a := lt_of_le_of_lt (by positivity) hlt
    set v : ℂ := a⁻¹ • wCoord x.1 with hv
    have hvn : ‖v‖ = ‖wCoord x.1‖ / a := by
      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha0), div_eq_inv_mul]
    have hvlt : radius ε * ‖v‖ < 1 := by
      rw [hvn, ← mul_div_assoc]
      exact (div_lt_one ha0).2 hlt
    have hv2 : 2 * ‖v‖ ^ 2 < ε ^ 2 := by
      have h := pow_lt_pow_left₀ hvlt (mul_nonneg (radius_pos hε).le (norm_nonneg v)) two_ne_zero
      rw [radius, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_pow,
        div_mul_eq_mul_div, div_lt_one (by positivity)] at h
      exact h
    have hpos : 0 < ε ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    set w : ℂ := (√(ε ^ 2 - ‖v‖ ^ 2))⁻¹ • v with hw
    have hwn : ‖w‖ ^ 2 = ‖v‖ ^ 2 / (ε ^ 2 - ‖v‖ ^ 2) := by
      rw [hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le,
        div_eq_inv_mul]
    have hw1 : ‖w‖ < 1 := by
      have : ‖w‖ ^ 2 < 1 := by rw [hwn, div_lt_one hpos]; linarith
      nlinarith [norm_nonneg w]
    have hs : √(1 + ‖w‖ ^ 2) = ε / √(ε ^ 2 - ‖v‖ ^ 2) := by
      rw [hwn, show 1 + ‖v‖ ^ 2 / (ε ^ 2 - ‖v‖ ^ 2) = ε ^ 2 / (ε ^ 2 - ‖v‖ ^ 2) by
        field_simp; ring, Real.sqrt_div' _ hpos.le, Real.sqrt_sq hε.le]
    have hev : (ε / √(1 + ‖w‖ ^ 2)) • w = v := by
      rw [hs, hw, smul_smul, div_div_eq_mul_div, mul_comm ε, mul_div_cancel_right₀ _ hε.ne',
        mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_smul]
    set t := Complex.arg (zCoord x.1) with ht
    have hx0 : x.1 0 = a * cos t := (Complex.norm_mul_cos_arg (zCoord x.1)).symm
    have hrho : √(1 + ‖v‖ ^ 2) = a⁻¹ := by
      rw [hvn, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      nlinarith [norm_sq_zCoord_add x]
    have hat : -c < σ * cos t := by
      have ha2 : 1 / 2 < a := by
        have h1 : √(1 + ‖v‖ ^ 2) < 2 := by
          rw [Real.sqrt_lt' two_pos]
          nlinarith [hT.eps_lt_one]
        rw [hrho] at h1
        have := (inv_lt_iff_one_lt_mul₀ ha0).1 h1
        linarith
      by_contra h
      rw [not_lt] at h
      have : σ * x.1 0 ≤ -δ := by
        rw [hx0, mul_left_comm]
        nlinarith [hδ.le, hδ.pos]
      linarith
    refine mem_iUnion.2 ⟨0, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw1⟩, ?_⟩
    rw [hT.standard t w hat, hev]
    refine coord_ext ?_ ?_
    · rw [coe_tubeMap, zCoord_tubeFun]
      show _ = zCoord x.1
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (zCoord x.1)]
      simp only [rho]
      rw [hrho, inv_inv]
    · rw [coe_tubeMap, wCoord_tubeFun]
      simp only [rho, twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [hrho, inv_inv, ← Complex.real_smul, hv, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]

/-- Near the side of the cap the exterior is `|z| ≤ R |w|`. -/
theorem IsCapped.mem_exterior_iff_of_gap (hT : IsCapped σ ε c T) (hδ : IsGap σ c δ T) {x : Sphere₃}
    (hx : -δ < σ * x.1 0) :
    x ∈ T.exterior ↔ ‖zCoord x.1‖ ≤ radius ε * ‖wCoord x.1‖ := by
  rw [Tube.exterior, mem_compl_iff, hT.mem_openTube_iff_of_gap hδ hx, not_lt]

/-- Near the side of the cap the exterior misses the great circle. -/
theorem IsCapped.wCoord_ne_zero (hT : IsCapped σ ε c T) (hδ : IsGap σ c δ T) {x : Sphere₃}
    (hx : -δ < σ * x.1 0) (hmem : x ∈ T.exterior) : wCoord x.1 ≠ 0 := fun h => by
  have h1 := (hT.mem_exterior_iff_of_gap hδ hx).1 hmem
  have h2 := norm_sq_zCoord_add x
  rw [h, norm_zero, mul_zero] at h1
  rw [h, norm_zero, le_antisymm h1 (norm_nonneg _)] at h2
  norm_num at h2

/-- The boundary torus on the cap. -/
theorem IsCapped.apply_circle (hT : IsCapped σ ε c T) {t : ℝ} (ht : -c < σ * cos t) (φ : Circle) :
    T 0 (t, (φ : ℂ)) = linkPoint φ (radius ε • Complex.exp (t * Complex.I)) := by
  rw [hT.standard t _ ht, linkPoint_eq_tubeMap (radius_pos hT.eps_pos), Circle.norm_coe]
  congr 3
  rw [radius, inv_div]
  norm_num

end Knot.CappedTube
