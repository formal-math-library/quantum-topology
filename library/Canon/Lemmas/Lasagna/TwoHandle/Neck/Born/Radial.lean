/-
The born sphere as a star-shaped hypersurface of bounded coordinates.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Profile
import Canon.Lemmas.Manifold.RadialFunction
import Canon.Lemmas.Manifold.RadialGraph

/-!
# The born sphere is star-shaped

In coordinates which squash all of `ℝ⁴` into a box around the middle of the born sphere, the born
level plus the square of the last coordinate increases along every ray.  So a round sphere is
carried radially onto its zero set, and the slice `x₃ = 0` of it onto the born sphere.

## Main definitions and results

* `Lasagna.BornSphere.boxMap`: the coordinates.
* `Lasagna.BornSphere.exists_roundMap`: **a round sphere carried onto the born sphere**.
-/

open scoped ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna.BornSphere

open OpenPartialHomeomorph (univUnitBall)

/-- The space of the ball. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The first two coordinates as a complex number. -/
def planePart : Space →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4)))

theorem planePart_re (y : Space) : (planePart y).re = y 0 := by simp [planePart]

theorem planePart_im (y : Space) : (planePart y).im = y 1 := by simp [planePart]

/-- The part of `ℝ⁴` in the slice: the first coordinate in the disc of radius `R`, the time in
the interval of half width `L` around `1 / 2`. -/
def boxSlice (R L : ℝ) (y : Space) : LevelSheet.Slice :=
  (R • univUnitBall (planePart y), 1 / 2 + L * univUnitBall (y 2))

/-- The coordinates: `boxSlice`, and the thickness `h` for the last coordinate. -/
def boxMap (R L h : ℝ) (y : Space) : ℂ × ℂ :=
  ((boxSlice R L y).1, ((boxSlice R L y).2 : ℂ) + ((h * univUnitBall (y 3) : ℝ) : ℂ) * Complex.I)

/-- The inverse coordinates. -/
def boxBack (R L h : ℝ) (q : ℂ × ℂ) : Space :=
  !₂[(univUnitBall.symm (R⁻¹ • q.1)).re, (univUnitBall.symm (R⁻¹ • q.1)).im,
    univUnitBall.symm ((q.2.re - 1 / 2) / L), univUnitBall.symm (q.2.im / h)]

theorem symm_univUnitBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    univUnitBall.symm (univUnitBall z) = z :=
  univUnitBall.left_inv (mem_univ z)

theorem boxBack_boxMap {R L h : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (y : Space) :
    boxBack R L h (boxMap R L h y) = y := by
  ext j
  fin_cases j <;>
    simp [boxBack, boxMap, boxSlice, hR, hL, hh, symm_univUnitBall, planePart_re, planePart_im]

theorem contDiff_boxSlice (R L : ℝ) : ContDiff ℝ ∞ (boxSlice R L) :=
  ((OpenPartialHomeomorph.contDiff_univUnitBall.comp planePart.contDiff).const_smul R).prodMk
    (contDiff_const.add (contDiff_const.mul (OpenPartialHomeomorph.contDiff_univUnitBall.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)))

theorem contDiff_boxMap (R L h : ℝ) : ContDiff ℝ ∞ (boxMap R L h) :=
  (contDiff_boxSlice R L).fst.prodMk ((Complex.ofRealCLM.contDiff.comp
    (contDiff_boxSlice R L).snd).add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (OpenPartialHomeomorph.contDiff_univUnitBall.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))).mul contDiff_const))

/-- The differential of the coordinates is injective. -/
theorem injective_fderiv_boxMap {R L h : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) (hh : h ≠ 0) (y : Space) :
    Function.Injective (fderiv ℝ (boxMap R L h) y) := by
  have hm := ((contDiff_boxMap R L h).differentiable (by simp) y).hasFDerivAt
  have hb : DifferentiableAt ℝ (boxBack R L h) (boxMap R L h y) := by
    have hsymm : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E), ‖z‖ < 1 →
        DifferentiableAt ℝ (univUnitBall.symm : E → E) z := fun z hz =>
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).differentiableAt (by simp)
    have hlt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E),
        ‖univUnitBall z‖ < 1 := fun z =>
      mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ z))
    have h1 : DifferentiableAt ℝ (fun q : ℂ × ℂ => univUnitBall.symm (R⁻¹ • q.1))
        (boxMap R L h y) :=
      (hsymm (R⁻¹ • (boxMap R L h y).1) (by
        simpa [boxMap, boxSlice, hR] using hlt (planePart y))).comp (boxMap R L h y)
        (differentiableAt_fst.const_smul R⁻¹)
    have h2 : DifferentiableAt ℝ (fun q : ℂ × ℂ => univUnitBall.symm ((q.2.re - 1 / 2) / L))
        (boxMap R L h y) :=
      (hsymm (((boxMap R L h y).2.re - 1 / 2) / L) (by
        simpa [boxMap, boxSlice, hL] using hlt (y 2))).comp (boxMap R L h y)
        (show DifferentiableAt ℝ (fun q : ℂ × ℂ => (Complex.reCLM q.2 - 1 / 2) / L)
          (boxMap R L h y) by fun_prop)
    have h3 : DifferentiableAt ℝ (fun q : ℂ × ℂ => univUnitBall.symm (q.2.im / h))
        (boxMap R L h y) :=
      (hsymm ((boxMap R L h y).2.im / h) (by
        simpa [boxMap, boxSlice, hh] using hlt (y 3))).comp (boxMap R L h y)
        (show DifferentiableAt ℝ (fun q : ℂ × ℂ => Complex.imCLM q.2 / h)
          (boxMap R L h y) by fun_prop)
    refine differentiableAt_euclidean.2 fun j => ?_
    fin_cases j
    · exact (Complex.reCLM.differentiableAt).comp (boxMap R L h y) h1
    · exact (Complex.imCLM.differentiableAt).comp (boxMap R L h y) h1
    · exact h2
    · exact h3
  have e := (hb.hasFDerivAt.comp y hm).unique
    ((hasFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall fun z =>
      boxBack_boxMap hR hL hh z))
  intro a b hab
  have ha := DFunLike.congr_fun e a
  have hb' := DFunLike.congr_fun e b
  exact ha.symm.trans ((congrArg (fderiv ℝ (boxBack R L h) (boxMap R L h y)) hab).trans hb')

/-- The norm of a squashed vector. -/
theorem norm_univUnitBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    ‖univUnitBall z‖ = ‖z‖ / √(1 + ‖z‖ ^ 2) := by
  rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- The equation. -/
def boxLevel (r R L : ℝ) (y : Space) : ℝ :=
  bornLevel r (boxSlice R L y) + y 3 ^ 2

variable {r R L : ℝ}

theorem contDiff_boxLevel (hr : r ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (boxLevel r R L) :=
  ((contDiff_bornLevel hr).comp (contDiff_boxSlice R L)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)

theorem boxLevel_zero (hr : r ∈ Ioo (0 : ℝ) 1) : boxLevel r R L 0 = -1 := by
  have h0 : bornBend (bornDepth r 0) = 0 :=
    bornBend_eq_zero (by linarith [bornDepth_neg hr (w := 0) (by simp)])
  simp [boxLevel, boxSlice, bornLevel, OpenPartialHomeomorph.univUnitBall_apply, h0,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, -one_div]

/-- The squashed time stays near the interval. -/
theorem boxSlice_time_mem (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (y : Space) :
    (boxSlice R L y).2 ∈ Ioo (1 / 2 - L) (1 / 2 + L) := by
  have h := abs_lt.1 (Real.norm_eq_abs _ ▸
    mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ (y 2))))
  have hL0 : 0 < L := by linarith [hL.1]
  refine ⟨?_, ?_⟩ <;> simp only [boxSlice] <;> nlinarith [h.1, h.2]

/-- The zeros lie over the born sphere's region. -/
theorem mem_of_boxLevel_eq_zero (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) {y : Space}
    (hy : boxLevel r R L y = 0) :
    (boxSlice R L y).2 ∈ Icc (0 : ℝ) 1 ∧ bornDepth r (boxSlice R L y).1 ≤ 1 ∧
      y 3 ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := boxSlice_time_mem (R := R) hL y
  simp only [boxLevel, bornLevel] at hy
  set s := (boxSlice R L y).2
  set D := bornDepth r (boxSlice R L y).1
  have hb := bornBend_nonneg D
  have hsq := sq_nonneg (y 3)
  refine ⟨⟨?_, ?_⟩, ?_, by linarith [Real.sin_le_one (Real.pi * s)]⟩
  · by_contra h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * s)
      (mul_neg_of_pos_of_neg Real.pi_pos (not_le.1 h)) (by nlinarith [Real.pi_pos, hL.2])
    linarith
  · by_contra h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * s - 2 * Real.pi)
      (by nlinarith [Real.pi_pos, hL.2]) (by nlinarith [Real.pi_pos, not_le.1 h])
    rw [Real.sin_sub_two_pi] at this
    linarith
  · by_contra h
    rw [bornBend_eq_self (by linarith [not_le.1 h])] at hy
    linarith [Real.sin_le_one (Real.pi * s), not_le.1 h]

/-- **The derivative along the ray**: not negative, and positive at the zeros. -/
theorem fderiv_boxLevel_self (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 0 < R)
    (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (y : Space) :
    0 ≤ fderiv ℝ (boxLevel r R L) y y ∧
      (y ≠ 0 → boxLevel r R L y = 0 → 0 < fderiv ℝ (boxLevel r R L) y y) := by
  set G : ℝ → ℝ := fun x => x / √(1 + x ^ 2) with hG
  have hGd : ∀ x, HasDerivAt G ((√(1 + x ^ 2))⁻¹ / (1 + x ^ 2)) x := fun x => by
    have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
      refine (((hasDerivAt_pow 2 x).const_add 1).sqrt h0.ne').congr_deriv ?_
      push_cast
      field_simp
    refine ((hasDerivAt_id x).div h1 (Real.sqrt_pos.2 h0).ne').congr_deriv ?_
    have hq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h0.le
    field_simp
    simp only [id_eq]
    linear_combination x ^ 2 * hq
  set a := ‖planePart y‖
  set b := y 2
  have hGc : ∀ (t : ℝ), ∀ x : ℝ, univUnitBall (t * x) = G (t * x) := fun t x => by
    rw [OpenPartialHomeomorph.univUnitBall_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      inv_mul_eq_div]
  set D := 4 * (1 - (2 - R * G a) / r)
  set θ := Real.pi * (L * G b) with hθ
  set p := deriv bornBend D * (4 * (R * ((√(1 + a ^ 2))⁻¹ / (1 + a ^ 2) * a) / r)) +
    Real.sin θ * (Real.pi * (L * ((√(1 + b ^ 2))⁻¹ / (1 + b ^ 2) * b))) + 2 * y 3 ^ 2 with hp
  have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hfd : HasDerivAt (fun t : ℝ => boxLevel r R L (t • y)) p 1 := by
    have hA : HasDerivAt (fun t : ℝ => 4 * (1 - (2 - R * G (t * a)) / r))
        (4 * (R * ((√(1 + a ^ 2))⁻¹ / (1 + a ^ 2) * a) / r)) 1 := by
      have := (((((hGd a).comp_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).mul_const a)
        (by simp)).const_mul R).const_sub 2).div_const r).const_sub 1 |>.const_mul (4 : ℝ)
      refine this.congr_deriv ?_
      ring
    have hB : HasDerivAt (fun t : ℝ => Real.pi * (L * G (t * b)))
        (Real.pi * (L * ((√(1 + b ^ 2))⁻¹ / (1 + b ^ 2) * b))) 1 := by
      refine ((((hGd b).comp_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).mul_const b)
        (by simp)).const_mul L).const_mul Real.pi).congr_deriv ?_
      ring
    have hC : HasDerivAt (fun t : ℝ => (t * y 3) ^ 2) (2 * y 3 ^ 2) 1 := by
      refine (((hasDerivAt_id (1 : ℝ)).mul_const (y 3)).pow 2).congr_deriv ?_
      simp only [id_eq]
      ring
    refine HasDerivAt.congr_of_eventuallyEq
      (f := fun t : ℝ => bornBend (4 * (1 - (2 - R * G (t * a)) / r)) -
        Real.cos (Real.pi * (L * G (t * b))) + (t * y 3) ^ 2) ?_ ?_
    · have h1 := ((contDiff_bornBend.differentiable (by simp) D).hasDerivAt.comp_of_eq (1 : ℝ) hA
        (by simp [D]))
      have h2 := (Real.hasDerivAt_cos θ).comp_of_eq (1 : ℝ) hB (by simp [θ])
      refine ((h1.sub h2).add hC).congr_deriv ?_
      simp only [hp]
      ring
    · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht
      have hn : ‖univUnitBall (planePart (t • y))‖ = G (t * a) := by
        rw [norm_univUnitBall, map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      simp only [boxLevel, bornLevel, boxSlice, bornDepth, norm_smul, hn,
        Real.norm_of_nonneg hR.le, PiLp.smul_apply, smul_eq_mul]
      rw [hGc t b, ← Real.cos_pi_div_two_sub,
        show Real.pi / 2 - Real.pi * (1 / 2 + L * G (t * b)) = -(Real.pi * (L * G (t * b))) by
          ring, Real.cos_neg]
  have e : fderiv ℝ (boxLevel r R L) y y = p :=
    (((contDiff_boxLevel hr).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
      hline (one_smul ℝ y).symm).unique hfd
  rw [e]
  have hGb : |G b| < 1 := by
    have := hGc 1 b
    rw [one_mul] at this
    rw [← this, ← Real.norm_eq_abs]
    exact mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ b))
  have hlt : |θ| < Real.pi := by
    rw [hθ, abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_of_pos (by linarith [hL.1])]
    exact mul_lt_of_lt_one_right Real.pi_pos (by nlinarith [hL.1, hL.2, abs_nonneg (G b)])
  have hLπ : 0 < Real.pi * L := mul_pos Real.pi_pos (by linarith [hL.1])
  have hsign : ∀ {x : ℝ}, (0 < x → 0 < G x) ∧ (x < 0 → G x < 0) := fun {x} =>
    ⟨fun h => div_pos h (by positivity), fun h => div_neg_of_neg_of_pos h (by positivity)⟩
  have hmid : b ≠ 0 → 0 < Real.sin θ * b := fun hb => by
    rcases lt_or_gt_of_ne hb with hb | hb
    · have hneg : θ < 0 := by
        rw [hθ, ← mul_assoc]
        exact mul_neg_of_pos_of_neg hLπ (hsign.2 hb)
      exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hneg (abs_lt.1 hlt).1) hb
    · have hpos : 0 < θ := by
        rw [hθ, ← mul_assoc]
        exact mul_pos hLπ (hsign.1 hb)
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.1 hlt).2) hb
  have t1 : 0 ≤ deriv bornBend D * (4 * (R * ((√(1 + a ^ 2))⁻¹ / (1 + a ^ 2) * a) / r)) :=
    mul_nonneg monotone_bornBend.deriv_nonneg (by have := hr.1; positivity)
  have hk : 0 < Real.pi * L * ((√(1 + b ^ 2))⁻¹ / (1 + b ^ 2)) := mul_pos hLπ (by positivity)
  have t2e : Real.sin θ * (Real.pi * (L * ((√(1 + b ^ 2))⁻¹ / (1 + b ^ 2) * b))) =
      Real.pi * L * ((√(1 + b ^ 2))⁻¹ / (1 + b ^ 2)) * (Real.sin θ * b) := by ring
  have t2 : 0 ≤ Real.sin θ * b := by
    rcases eq_or_ne b 0 with hb | hb
    · rw [hb, mul_zero]
    · exact (hmid hb).le
  refine ⟨by simp only [hp, t2e]; have := mul_nonneg hk.le t2; nlinarith, fun hy hz => ?_⟩
  by_cases hc : y 3 = 0
  swap
  · simp only [hp, t2e]
    have := mul_nonneg hk.le t2
    nlinarith [mul_self_pos.2 hc]
  by_cases hb : b = 0
  swap
  · simp only [hp, t2e]
    have := mul_pos hk (hmid hb)
    nlinarith
  have hy2 : y 2 = 0 := hb
  have hs : (boxSlice R L y).2 = 1 / 2 := by
    simp [boxSlice, hy2, OpenPartialHomeomorph.univUnitBall_apply]
  have hl : bornLevel r (boxSlice R L y) = 0 := by simpa [boxLevel, hc] using hz
  have hd := depth_eq_one_of_zero hl (by
    rw [hs, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two])
  have hD : D = 1 := by
    rw [← hd]
    simp only [D, bornDepth, boxSlice, norm_smul, Real.norm_of_nonneg hR.le, norm_univUnitBall]
    rfl
  have ha : 0 < a := by
    refine norm_pos_iff.2 fun h0 => hy ?_
    have h0' := congrArg Complex.re h0
    have h1' := congrArg Complex.im h0
    rw [planePart_re, Complex.zero_re] at h0'
    rw [planePart_im, Complex.zero_im] at h1'
    ext j
    fin_cases j <;> simp [h0', h1', hy2, hc]
  have t1' : 0 < deriv bornBend D * (4 * (R * ((√(1 + a ^ 2))⁻¹ / (1 + a ^ 2) * a) / r)) :=
    mul_pos (deriv_bornBend_pos (by rw [hD]; norm_num)) (by have := hr.1; positivity)
  simp only [hp, t2e]
  have := mul_nonneg hk.le t2
  nlinarith

/-- Every ray leaves the negative part. -/
theorem exists_boxLevel_pos (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 2 - 3 * r / 4 < R)
    (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) {y : Space} (hy : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ 0 < boxLevel r R L (t • y) := by
  have hR0 : 0 < R := by linarith [hr.2]
  have hbig : ∀ {c x : ℝ}, 0 ≤ c → c < 1 → 0 < x →
      ∃ t : ℝ, 0 < t ∧ c < t * x / √(1 + (t * x) ^ 2) := fun {c x} hc hc1 hx => by
    refine ⟨1 / (1 - c) / x, by have := sub_pos.2 hc1; positivity, ?_⟩
    rw [div_mul_cancel₀ _ hx.ne']
    set X := 1 / (1 - c) with hX
    have hX1 : X * (1 - c) = 1 := div_mul_cancel₀ _ (sub_pos.2 hc1).ne'
    have hXpos : 0 < X := by have := sub_pos.2 hc1; positivity
    rw [lt_div_iff₀ (by positivity)]
    have : (c * √(1 + X ^ 2)) ^ 2 < X ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hc hXpos.le, sq_nonneg (X * c)]
    exact lt_of_pow_lt_pow_left₀ 2 hXpos.le this
  by_cases hc : y 3 = 0
  swap
  · refine ⟨2 / |y 3|, by positivity, ?_⟩
    have h4 : ((2 / |y 3|) * y 3) ^ 2 = 4 := by
      rw [mul_pow, div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
      norm_num
    simp only [boxLevel, bornLevel, PiLp.smul_apply, smul_eq_mul, h4]
    linarith [bornBend_nonneg (bornDepth r (boxSlice R L ((2 / |y 3|) • y)).1),
      Real.sin_le_one (Real.pi * (boxSlice R L ((2 / |y 3|) • y)).2)]
  by_cases hz : planePart y = 0
  · have hb : y 2 ≠ 0 := fun hb => hy <| by
      have h0' := congrArg Complex.re hz
      have h1' := congrArg Complex.im hz
      rw [planePart_re, Complex.zero_re] at h0'
      rw [planePart_im, Complex.zero_im] at h1'
      ext j
      fin_cases j <;> simp [h0', h1', hb, hc]
    have hL0 : 0 < L := by linarith [hL.1]
    obtain ⟨t, ht, hlt⟩ := hbig (c := 1 / (2 * L)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith [hL.1]) (abs_pos.2 hb)
    refine ⟨t, ht, ?_⟩
    have hu : 1 / (2 * L) < |univUnitBall (t * y 2)| := by
      rw [← Real.norm_eq_abs, norm_univUnitBall, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      exact hlt
    rw [div_lt_iff₀ (by positivity)] at hu
    have hmem := boxSlice_time_mem (R := R) hL (t • y)
    have hs : Real.sin (Real.pi * (boxSlice R L (t • y)).2) < 0 := by
      simp only [boxSlice, PiLp.smul_apply, smul_eq_mul] at hmem ⊢
      rcases abs_cases (univUnitBall (t * y 2)) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hu
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hmem.2, hL.2])
          (by nlinarith [Real.pi_pos])
      · exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, hmem.1, hL.2])
    simp only [boxLevel, bornLevel, PiLp.smul_apply, hc, smul_zero]
    linarith [bornBend_nonneg (bornDepth r (boxSlice R L (t • y)).1)]
  · obtain ⟨t, ht, hlt⟩ := hbig (c := (2 - 3 * r / 4) / R) (div_nonneg (by linarith [hr.2]) hR0.le)
      ((div_lt_one hR0).2 hR) (norm_pos_iff.2 hz)
    refine ⟨t, ht, ?_⟩
    have hd : 1 < bornDepth r (boxSlice R L (t • y)).1 := by
      refine not_le.1 fun h => ?_
      have h' := norm_le_of_bornDepth_le hr.1 h
      simp only [boxSlice, norm_smul, Real.norm_of_nonneg hR0.le, norm_univUnitBall, map_smul,
        Real.norm_of_nonneg ht.le] at h'
      rw [div_lt_iff₀ hR0] at hlt
      linarith
    simp only [boxLevel, bornLevel, PiLp.smul_apply, hc, smul_zero,
      bornBend_eq_self (by linarith : (1 / 2 : ℝ) ≤ bornDepth r (boxSlice R L (t • y)).1)]
    linarith [Real.sin_le_one (Real.pi * (boxSlice R L (t • y)).2)]

/-- The zero set is compact. -/
theorem isCompact_boxLevel (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 2 - 3 * r / 4 < R)
    (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) : IsCompact {y | boxLevel r R L y = 0} := by
  have hR0 : 0 < R := by linarith [hr.2]
  have hL0 : 0 < L := by linarith [hL.1]
  set K : Set (ℂ × ℝ × ℝ) := closedBall (0 : ℂ) ((2 - 3 * r / 4) / R) ×ˢ
    closedBall (0 : ℝ) (1 / (2 * L)) ×ˢ closedBall (0 : ℝ) 1
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let back : ℂ × ℝ × ℝ → Space := fun q =>
    !₂[(univUnitBall.symm q.1).re, (univUnitBall.symm q.1).im, univUnitBall.symm q.2.1, q.2.2]
  have hcont : ContinuousOn back K := by
    have h1 : ContinuousOn (fun q : ℂ × ℝ × ℝ => univUnitBall.symm q.1) K :=
      univUnitBall.continuousOn_symm.comp continuous_fst.continuousOn fun q hq =>
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.1).trans_lt ((div_lt_one hR0).2 hR))
    have h2 : ContinuousOn (fun q : ℂ × ℝ × ℝ => univUnitBall.symm q.2.1) K :=
      univUnitBall.continuousOn_symm.comp continuous_snd.fst.continuousOn fun q hq =>
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq.2.1).trans_lt
          ((div_lt_one (by positivity)).2 (by linarith [hL.1])))
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    fin_cases j
    · exact Complex.continuous_re.comp_continuousOn h1
    · exact Complex.continuous_im.comp_continuousOn h1
    · exact h2
    · exact continuous_snd.snd.continuousOn
  refine (hK.image_of_continuousOn hcont).of_isClosed_subset
    (isClosed_eq (contDiff_boxLevel hr).continuous continuous_const) fun y hy => ?_
  obtain ⟨⟨hs0, hs1⟩, hd, h3⟩ := mem_of_boxLevel_eq_zero hL hy
  have hw := norm_le_of_bornDepth_le hr.1 hd
  simp only [boxSlice, norm_smul, Real.norm_of_nonneg hR0.le] at hw hs0 hs1
  refine ⟨(univUnitBall (planePart y), univUnitBall (y 2), y 3), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, le_div_iff₀ hR0]
    linarith
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, le_div_iff₀ (by positivity), ← le_div_iff₀
      (by positivity), abs_le]
    constructor
    · rw [neg_le_iff_add_nonneg', div_add' _ _ _ (by positivity)]
      exact div_nonneg (by linarith) (by positivity)
    · rw [le_div_iff₀ (by positivity)]
      linarith
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  · ext j
    fin_cases j <;> simp [back, symm_univUnitBall, planePart_re, planePart_im]

/-- Every ray meets the zero set exactly once. -/
theorem existsUnique_boxLevel (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 2 - 3 * r / 4 < R)
    (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) {y : Space} (hy : y ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ t • y ∈ {x | boxLevel r R L x = 0} := by
  have hR0 : 0 < R := by linarith [hr.2]
  set f : ℝ → ℝ := fun t => boxLevel r R L (t • y)
  have hfd : ∀ t, HasDerivAt f (fderiv ℝ (boxLevel r R L) (t • y) y) t := fun t =>
    ((contDiff_boxLevel hr).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq t
      (by simpa using (hasDerivAt_id t).smul_const y) rfl
  have hray : ∀ {t : ℝ}, 0 < t → 0 ≤ fderiv ℝ (boxLevel r R L) (t • y) y ∧
      (f t = 0 → 0 < fderiv ℝ (boxLevel r R L) (t • y) y) := fun {t} ht => by
    obtain ⟨h1, h2⟩ := fderiv_boxLevel_self hr hR0 hL (t • y)
    rw [map_smul, smul_eq_mul] at h1 h2
    exact ⟨nonneg_of_mul_nonneg_right h1 ht,
      fun h => pos_of_mul_pos_right (h2 (smul_ne_zero ht.ne' hy) h) ht.le⟩
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hfd t).continuousAt
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
    (fun t _ => (hfd t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hfd t).deriv]
      exact (hray (by simpa using ht)).1
  obtain ⟨T₁, hT, hpos⟩ := exists_boxLevel_pos hr hR hL hy
  have h0 : f 0 = -1 := by simp [f, boxLevel_zero hr]
  obtain ⟨t, ⟨ht, -⟩, htz⟩ := intermediate_value_Ioo hT.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (f 0) (f T₁) from ⟨by rw [h0]; norm_num, hpos⟩)
  refine ⟨t, ⟨ht, htz⟩, fun t' ⟨ht', htz'⟩ => ?_⟩
  by_contra hne
  obtain ⟨u, v, hu, huv, hfu, hfv⟩ : ∃ u v, 0 < u ∧ u < v ∧ f u = 0 ∧ f v = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t', t, ht', h, htz', htz⟩
    · exact ⟨t, t', ht, h, htz, htz'⟩
  set w := (u + v) / 2
  have hw : w ∈ Ioo u v := ⟨by simp only [w]; linarith, by simp only [w]; linarith⟩
  have heq : f =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with s hs
    refine le_antisymm ?_ ?_
    · exact hfv ▸ hmono (le_of_lt (hu.trans hs.1) : (0:ℝ) ≤ s) (le_of_lt (hu.trans huv) : (0:ℝ) ≤ v)
        hs.2.le
    · exact hfu ▸ hmono (le_of_lt hu : (0:ℝ) ≤ u) (le_of_lt (hu.trans hs.1) : (0:ℝ) ≤ s) hs.1.le
  have := (hray (hu.trans hw.1)).2 heq.self_of_nhds
  rw [← (hfd w).deriv, heq.deriv_eq, deriv_const] at this
  exact lt_irrefl _ this

/-- **A round sphere carried onto the born sphere.**  A diffeomorphism of `ℝ⁴` carries the
2-sphere of radius `1 / 2` in `x₃ = 0` onto the points of the slice of the box over the born
sphere. -/
theorem exists_roundMap (hr : r ∈ Ioo (0 : ℝ) 1) (hR : 2 - 3 * r / 4 < R)
    (hL : L ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    ∃ Φ : Space → Space, ContDiff ℝ ∞ Φ ∧ Function.Bijective Φ ∧
      (∀ x, Function.Bijective (fderiv ℝ Φ x)) ∧
      Φ '' {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} =
        {y | y 3 = 0 ∧ bornLevel r (boxSlice R L y) = 0} := by
  have hR0 : 0 < R := by linarith [hr.2]
  set T := {y : Space | boxLevel r R L y = 0} with hT
  have hTc := isCompact_boxLevel hr hR hL
  have h0T : (0 : Space) ∉ T := fun h => by
    have := (boxLevel_zero (R := R) (L := L) hr).symm.trans h
    norm_num at this
  obtain ⟨τ, hτs, hτh, hτm, hτT, -⟩ := Manifold.exists_radialFunction hTc h0T
    (fun y hy => existsUnique_boxLevel hr hR hL hy) fun x hx =>
      ⟨boxLevel r R L, (contDiff_boxLevel hr).contDiffAt, Eventually.of_forall fun z hz => hz,
        ((fderiv_boxLevel_self hr hR0 hL x).2 (fun e => h0T (e ▸ hx)) hx).ne'⟩
  have hne : T.Nonempty := ⟨_, (hτm (EuclideanSpace.single 0 1) (by simp)).2⟩
  obtain ⟨z, hz, hzmin⟩ := hTc.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨z', -, hzmax⟩ := hTc.exists_isMaxOn hne continuous_norm.continuousOn
  set ρ := ‖z‖ / 2 with hρdef
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 fun e => h0T (e ▸ hz)
  have hρ : 0 < ρ := half_pos hzpos
  have hrange : ∀ y : Space, y ≠ 0 → τ y ∈ Ioo ρ (‖z'‖ + ρ + 1) := fun y hy => by
    obtain ⟨h1, h2⟩ := hτm y hy
    have hn : ‖(τ y / ‖y‖) • y‖ = τ y := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg h1.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    have hmin : ‖z‖ ≤ τ y := hn ▸ hzmin h2
    have hmax : τ y ≤ ‖z'‖ := hn ▸ hzmax h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Θ, hΘ, hray, hΘ1, -⟩ := Manifold.exists_supportedFamily_radialGraph (E := Space) hρ
    (show ρ < ‖z'‖ + ρ + 1 by linarith [norm_nonneg z']) hτs hτh hrange
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  set Φ : Space → Space := fun x => Θ 1 ((2 * ρ) • x)
  have h2ρ : 2 * ρ ≠ 0 := by positivity
  refine ⟨Φ, (hΘ.contDiff 1).comp (contDiff_id.const_smul _),
    (hΘ.bijective 1).comp (show Function.Bijective fun x : Space => (2 * ρ) • x from
      ⟨smul_right_injective Space h2ρ, fun y => ⟨_, smul_inv_smul₀ h2ρ y⟩⟩), fun x => ?_, ?_⟩
  · rw [show Φ = Θ 1 ∘ fun x => (2 * ρ) • x from rfl,
      (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp x
        (show HasFDerivAt (fun x : Space => (2 * ρ) • x)
            ((2 * ρ) • ContinuousLinearMap.id ℝ Space) x from
          (hasFDerivAt_id x).const_smul (2 * ρ))).fderiv]
    have hdet := hΘ.det_fderiv_pos 1 ((2 * ρ) • x)
    show Function.Bijective
      ((fun v => fderiv ℝ (Θ 1) ((2 * ρ) • x) v) ∘ fun v : Space => (2 * ρ) • v)
    refine Function.Bijective.comp ?_
      ⟨smul_right_injective Space h2ρ, fun y => ⟨_, smul_inv_smul₀ h2ρ y⟩⟩
    exact (LinearMap.equivOfDetNeZero
      (fderiv ℝ (Θ 1) ((2 * ρ) • x) : Space →ₗ[ℝ] Space) hdet.ne').bijective
  · have hmem : ∀ y : Space, y 3 = 0 → (y ∈ T ↔ bornLevel r (boxSlice R L y) = 0) :=
      fun y hy => by simp [hT, boxLevel, hy]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hx3⟩, rfl⟩
      have hu : ‖(2 * ρ) • x‖ = ρ := by
        rw [norm_smul, hx, Real.norm_of_nonneg (by positivity)]
        ring
      have hu0 : (2 * ρ) • x ≠ 0 := fun e => by simp [e] at hu; linarith
      have h3 : Φ x 3 = 0 := by simp [Φ, hΘ1 _ hu, hx3]
      refine ⟨h3, (hmem _ h3).1 ?_⟩
      simp only [Φ, hΘ1 _ hu]
      have := (hτm _ hu0).2
      rwa [hu] at this
    · rintro y ⟨hy3, hy⟩
      have hyT := (hmem y hy3).2 hy
      have hy0 : y ≠ 0 := fun e => h0T (e ▸ hyT)
      set u := (ρ / ‖y‖) • y with hu
      have hun : ‖u‖ = ρ := by
        rw [hu, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy0)]
      refine ⟨(2 * ρ)⁻¹ • u, ⟨?_, by simp [hu, hy3]⟩, ?_⟩
      · rw [norm_smul, hun, Real.norm_of_nonneg (by positivity)]
        field_simp
      · simp only [Φ, smul_inv_smul₀ h2ρ, hΘ1 u hun]
        rw [hu, hτh _ _ (div_pos hρ (norm_pos_iff.2 hy0)), hτT y hyT, smul_smul,
          div_mul_div_cancel₀ hρ.ne', div_self (norm_ne_zero_iff.2 hy0), one_smul]

end Lasagna.BornSphere

end
