/-
Polar coordinates along the born arc.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Coordinates along the born arc

The born arc is drawn in polar coordinates: the angle is `π` times the parameter and the radius
is linear in it.  Continued a little beyond its ends and thickened radially it gives coordinates
`pairCoord k i d` of the disc in which the arc is the segment `[0, 1]` of the real axis, run
backwards for `d = 1`, and which meet the real axis of the disc only next to its two ends.

## Main definitions and results

* `Lasagna.TwistModel.pairCoord k i d`: the coordinates.
* `Lasagna.TwistModel.pairCoord_ofReal`: the arc.
* `Lasagna.TwistModel.mul_det_fderiv_pairCoord_pos`: the orientation is `d`.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Lasagna.TwistModel

variable {m : ℕ}

/-- A number larger than both numbers of copies by two. -/
def pairBound (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : ℝ := k.1 i + k.2 i + 2

/-- The length by which the arc is continued. -/
def pairMargin (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : ℝ := 1 / (4 * pairBound k i)

/-- The relative width of the band about the arc. -/
def pairWidth (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : ℝ := 1 / (8 * pairBound k i ^ 2)

/-- The parameter, cut off beyond the ends of the arc. -/
def pairTime (δ s : ℝ) : ℝ := s * (rise (-δ) (δ / 2) s * fall (1 + δ) (δ / 2) s)

/-- The radius along the continued arc. -/
def pairRadius (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (s : ℝ) : ℝ :=
  copyRadius (k.1 i) + pairTime (pairMargin k i) s * (copyRadius (k.2 i) - copyRadius (k.1 i))

/-- The parameter of the arc at a point of the axis: it takes the new direction `-d` to `0` and
`d` to `1`. -/
def pairArg (d x : ℝ) : ℝ := 1 / 2 - d * (2 / Real.pi) * Real.arctan (2 * (x - 1 / 2))

/-- The coordinates along the arc. -/
def pairCoord (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (d : ℝ) (z : ℂ) : ℂ :=
  (pairRadius k i (pairArg d z.re) * (1 + pairWidth k i * Real.arctan z.im) : ℝ) *
    Complex.exp ((Real.pi * pairArg d z.re : ℝ) * Complex.I)

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {d : ℝ}

theorem two_le_pairBound : 2 ≤ pairBound k i := by
  unfold pairBound
  linarith [(Nat.cast_nonneg (k.1 i) : (0 : ℝ) ≤ k.1 i), (Nat.cast_nonneg (k.2 i) : (0 : ℝ) ≤ k.2
    i)]

theorem pairMargin_mem : pairMargin k i ∈ Ioc (0 : ℝ) (1 / 8) := by
  have := two_le_pairBound (k := k) (i := i)
  refine ⟨by unfold pairMargin; positivity, ?_⟩
  unfold pairMargin
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem pairWidth_mem : pairWidth k i ∈ Ioc (0 : ℝ) (1 / 32) := by
  have := two_le_pairBound (k := k) (i := i)
  refine ⟨by unfold pairWidth; positivity, ?_⟩
  unfold pairWidth
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem copyRadius_mem (j : ℕ) : copyRadius j ∈ Ico (1 / 2 : ℝ) 1 := by
  unfold copyRadius
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith,
    (div_lt_one (by positivity)).2 (by linarith)⟩

/-- The radii of the ends stay below `1` by the margin of the arc. -/
theorem copyRadius_le_pairBound {j : ℕ} (h : (j : ℝ) + 2 ≤ pairBound k i) :
    copyRadius j ≤ 1 - 1 / pairBound k i := by
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have e : copyRadius j = 1 - 1 / ((j : ℝ) + 2) := by
    unfold copyRadius
    field_simp
    ring
  rw [e]
  linarith [one_div_le_one_div_of_le hj h]

theorem pairTime_mem {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : pairTime δ s ∈ Icc (-δ) (1 + δ) := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := -δ) (w := δ / 2) (u := s)
  obtain ⟨c, e⟩ := fall_mem_Icc (b := 1 + δ) (w := δ / 2) (u := s)
  unfold pairTime
  rcases le_or_gt s (-δ) with h | h
  · rw [rise_eq_zero (by positivity) h]
    constructor <;> linarith
  rcases le_or_gt (1 + δ) s with h' | h'
  · rw [fall_eq_zero (by positivity) h']
    constructor <;> linarith
  · have h1 : rise (-δ) (δ / 2) s * fall (1 + δ) (δ / 2) s ≤ 1 := mul_le_one₀ b c e
    have h0 := mul_nonneg a c
    constructor <;> nlinarith

theorem pairTime_eq {δ s : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : pairTime δ s = s := by
  rw [pairTime, rise_eq_one (by positivity) (by linarith), fall_eq_one (by positivity) (by
    linarith),
    mul_one, mul_one]

theorem contDiff_pairTime (δ : ℝ) : ContDiff ℝ ∞ (pairTime δ) :=
  contDiff_id.mul (contDiff_rise.mul contDiff_fall)

theorem contDiff_pairRadius : ContDiff ℝ ∞ (pairRadius k i) :=
  contDiff_const.add ((contDiff_pairTime _).mul contDiff_const)

theorem pairRadius_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    pairRadius k i s = (1 - s) * copyRadius (k.1 i) + s * copyRadius (k.2 i) := by
  rw [pairRadius, pairTime_eq pairMargin_mem.1 h0 h1]
  ring

theorem pairRadius_mem (s : ℝ) :
    pairRadius k i s ∈ Icc (1 / 4 : ℝ) (1 - 7 / (8 * pairBound k i)) := by
  set δ := pairMargin k i with hδ
  obtain ⟨t0, t1⟩ := pairTime_mem (pairMargin_mem (k := k) (i := i)).1 s
  set g := pairTime δ s
  obtain ⟨a0, a1⟩ := copyRadius_mem (k.1 i)
  obtain ⟨b0, b1⟩ := copyRadius_mem (k.2 i)
  have hd : δ ≤ 1 / 8 := pairMargin_mem.2
  have hM := two_le_pairBound (k := k) (i := i)
  have ha := copyRadius_le_pairBound (k := k) (i := i) (j := k.1 i)
    (by unfold pairBound; linarith [(Nat.cast_nonneg (k.2 i) : (0 : ℝ) ≤ k.2 i)])
  have hb := copyRadius_le_pairBound (k := k) (i := i) (j := k.2 i)
    (by unfold pairBound; linarith [(Nat.cast_nonneg (k.1 i) : (0 : ℝ) ≤ k.1 i)])
  have hδM : δ / 2 = 1 / (8 * pairBound k i) := by
    rw [hδ, pairMargin]
    field_simp
    ring
  have e7 : 1 - 7 / (8 * pairBound k i) = 1 - 1 / pairBound k i + δ / 2 := by
    rw [hδM]
    field_simp
    ring
  rw [pairRadius, e7]
  set A := copyRadius (k.1 i)
  set B := copyRadius (k.2 i)
  have hδ0 : 0 ≤ δ := (pairMargin_mem (k := k) (i := i)).1.le
  rw [← hδ] at t0 t1
  have u : δ * (B - A) ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hδ0
  have v : δ * (A - B) ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hδ0
  rcases le_total A B with h | h
  · have x0 := mul_le_mul_of_nonneg_right t0 (sub_nonneg.2 h)
    have x1 := mul_le_mul_of_nonneg_right t1 (sub_nonneg.2 h)
    constructor <;> linarith
  · have x0 := mul_le_mul_of_nonneg_right t1 (sub_nonneg.2 h)
    have x1 := mul_le_mul_of_nonneg_right t0 (sub_nonneg.2 h)
    constructor <;> linarith

theorem contDiff_pairArg : ContDiff ℝ ∞ (pairArg d) :=
  contDiff_const.sub (contDiff_const.mul (Real.contDiff_arctan.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem pairArg_mem (hd : d = 1 ∨ d = -1) (x : ℝ) : pairArg d x ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := by
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (2 * (x - 1 / 2))
  set t := Real.arctan (2 * (x - 1 / 2))
  have e1 : 2 / Real.pi * t < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one Real.pi_pos]
    linarith
  have e2 : -1 < 2 / Real.pi * t := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    linarith
  rcases hd with rfl | rfl <;> unfold pairArg <;> constructor <;> linarith

theorem pairArg_zero : pairArg d 0 = (1 + d) / 2 := by
  rw [pairArg, show (2 : ℝ) * (0 - 1 / 2) = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
  field_simp
  ring

theorem pairArg_one : pairArg d 1 = (1 - d) / 2 := by
  rw [pairArg, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.arctan_one]
  field_simp
  ring

theorem pairArg_half : pairArg d (1 / 2) = 1 / 2 := by simp [pairArg]

theorem pairArg_injective (hd : d = 1 ∨ d = -1) : Injective (pairArg d) := fun x y h => by
  have hd0 : d * (2 / Real.pi) ≠ 0 :=
    mul_ne_zero (by rcases hd with rfl | rfl <;> norm_num) (by positivity)
  have h' : 2 * (x - 1 / 2) = 2 * (y - 1 / 2) :=
    Real.arctan_injective (mul_left_cancel₀ hd0 (by unfold pairArg at h; linarith))
  linarith

/-- The derivative of the parameter has the sign of `-d`. -/
theorem exists_deriv_pairArg (x : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt (pairArg d) (-d * c) x := by
  refine ⟨2 / Real.pi * (2 / (1 + (2 * (x - 1 / 2)) ^ 2)), by positivity, ?_⟩
  have h := ((((hasDerivAt_id x).sub_const (1 / 2)).const_mul 2).arctan.const_mul
    (d * (2 / Real.pi))).const_sub (1 / 2)
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

/-- The points of the axis between the ends keep to the arc. -/
theorem pairArg_mem_Icc (hd : d = 1 ∨ d = -1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    pairArg d x ∈ Icc (0 : ℝ) 1 := by
  have a := Real.arctan_mono (show (-1 : ℝ) ≤ 2 * (x - 1 / 2) by linarith)
  have b := Real.arctan_mono (show 2 * (x - 1 / 2) ≤ (1 : ℝ) by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at a
  rw [Real.arctan_one] at b
  set t := Real.arctan (2 * (x - 1 / 2))
  have e1 : 2 / Real.pi * t ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith
  have e2 : -(1 / 2) ≤ 2 / Real.pi * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    linarith
  rcases hd with rfl | rfl <;> unfold pairArg <;> constructor <;> linarith

/-- On the segment the coordinates draw the born arc. -/
theorem pairCoord_ofReal (hd : d = 1 ∨ d = -1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    pairCoord k i d x = bornArc k i (pairArg d x) := by
  obtain ⟨a, b⟩ := pairArg_mem_Icc hd h0 h1
  simp [pairCoord, bornArc, pairRadius_eq a b]

/-- The modulus of the coordinates. -/
theorem pairScale_mem (z : ℂ) :
    pairRadius k i (pairArg d z.re) * (1 + pairWidth k i * Real.arctan z.im) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r0, r1⟩ := pairRadius_mem (k := k) (i := i) (pairArg d z.re)
  obtain ⟨w0, w1⟩ := pairWidth_mem (k := k) (i := i)
  obtain ⟨a0, a1⟩ := Real.arctan_mem_Ioo z.im
  set R := pairRadius k i (pairArg d z.re)
  set κ := pairWidth k i with hκ
  set t := Real.arctan z.im
  have ht : |t| ≤ 2 := abs_le.2 ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
  obtain ⟨t0, t1⟩ := abs_le.1 ht
  refine ⟨mul_pos (by linarith) (by nlinarith), ?_⟩
  have hM := two_le_pairBound (k := k) (i := i)
  have hκ2 : 2 * κ < 7 / (8 * pairBound k i) := by
    have e : 2 * κ = 1 / (4 * pairBound k i ^ 2) := by
      rw [hκ, pairWidth]
      field_simp
      ring
    rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show κ * t ≤ κ * 2 by nlinarith) (show 0 ≤ R by linarith),
    mul_le_mul_of_nonneg_right r1 (show 0 ≤ κ * 2 by linarith),
    show 0 ≤ 7 / (8 * pairBound k i) by positivity]

theorem norm_pairCoord (z : ℂ) : ‖pairCoord k i d z‖ =
    pairRadius k i (pairArg d z.re) * (1 + pairWidth k i * Real.arctan z.im) := by
  rw [pairCoord, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (pairScale_mem z).1.le]

theorem norm_pairCoord_lt (z : ℂ) : ‖pairCoord k i d z‖ < 1 :=
  (norm_pairCoord z).trans_lt (pairScale_mem z).2

theorem pairCoord_im (z : ℂ) : (pairCoord k i d z).im =
    pairRadius k i (pairArg d z.re) * (1 + pairWidth k i * Real.arctan z.im) *
      Real.sin (Real.pi * pairArg d z.re) := by
  rw [pairCoord, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem pairCoord_injective (hd : d = 1 ∨ d = -1) : Injective (pairCoord k i d) := fun z w h => by
  have hn := congrArg norm h
  rw [norm_pairCoord, norm_pairCoord] at hn
  rw [pairCoord, pairCoord, ← hn] at h
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pairScale_mem (k := k) (i := i) z).1.ne') h
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hre : Real.pi * pairArg d z.re = Real.pi * pairArg d w.re + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn'
    simpa using this
  have hs : pairArg d z.re = pairArg d w.re + 2 * n := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    rw [hre]
    ring
  obtain ⟨z1, z2⟩ := pairArg_mem hd z.re
  obtain ⟨w1, w2⟩ := pairArg_mem hd w.re
  obtain rfl : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      linarith
  have hx := pairArg_injective hd (by simpa using hs)
  refine Complex.ext hx (Real.arctan_injective ?_)
  rw [hx] at hn
  have hR : 0 < pairRadius k i (pairArg d w.re) := by linarith [(pairRadius_mem (k := k) (i := i)
    (pairArg d w.re)).1]
  have := mul_left_cancel₀ hR.ne' hn
  exact mul_left_cancel₀ pairWidth_mem.1.ne' (by linarith)

theorem contDiff_pairCoord : ContDiff ℝ ∞ (pairCoord k i d) := by
  refine (Complex.ofRealCLM.contDiff.comp ((contDiff_pairRadius.comp (contDiff_pairArg.comp
    Complex.reCLM.contDiff)).mul (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_arctan.comp Complex.imCLM.contDiff))))).mul ?_
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_pairArg.comp Complex.reCLM.contDiff))).mul contDiff_const)

/-- The differential: along the arc with the sign of `-d`, and radially. -/
theorem exists_fderiv_pairCoord (z : ℂ) : ∃ a c b : ℝ, 0 < c ∧ 0 < b ∧
    fderiv ℝ (pairCoord k i d) z 1 =
      ⟨a, -d * c⟩ * Complex.exp ((Real.pi * pairArg d z.re : ℝ) * Complex.I) ∧
    fderiv ℝ (pairCoord k i d) z Complex.I =
      (b : ℂ) * Complex.exp ((Real.pi * pairArg d z.re : ℝ) * Complex.I) := by
  obtain ⟨c, hc, hA⟩ := exists_deriv_pairArg (d := d) z.re
  set s := pairArg d z.re
  set κ := pairWidth k i
  set q := pairRadius k i s * (1 + κ * Real.arctan z.im) with hq
  have hs : HasFDerivAt (fun y : ℂ => pairArg d y.re) ((-d * c) • Complex.reCLM) z :=
    hA.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hR : HasDerivAt (pairRadius k i) (deriv (pairRadius k i) s) s :=
    ((contDiff_pairRadius (k := k) (i := i)).differentiable (by simp) s).hasDerivAt
  have hρ := ((hR.comp_hasFDerivAt z hs).mul
    (((Complex.imCLM.hasFDerivAt (x := z)).arctan.const_mul κ).const_add 1))
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp z (hs.const_mul Real.pi)).mul_const
    Complex.I).cexp
  have h : HasFDerivAt (pairCoord k i d) _ z := (Complex.ofRealCLM.hasFDerivAt.comp z hρ).mul he
  refine ⟨(1 + κ * Real.arctan z.im) * deriv (pairRadius k i) s * (-d * c), q * Real.pi * c,
    pairRadius k i s * κ / (1 + z.im ^ 2),
    mul_pos (mul_pos (pairScale_mem z).1 Real.pi_pos) hc,
    div_pos (mul_pos (by linarith [(pairRadius_mem (k := k) (i := i) s).1]) pairWidth_mem.1)
      (by positivity), ?_, ?_⟩
  · rw [h.fderiv]
    apply Complex.ext <;> simp [q, s, κ, -Complex.ofReal_arctan] <;> ring
  · rw [h.fderiv]
    simp [s, κ, div_eq_mul_inv]
    ring

/-- **The orientation of the coordinates is `d`.** -/
theorem mul_det_fderiv_pairCoord_pos (hd : d = 1 ∨ d = -1) (z : ℂ) :
    0 < d * (fderiv ℝ (pairCoord k i d) z).det := by
  obtain ⟨a, c, b, hc, hb, h1, hI⟩ := exists_fderiv_pairCoord (k := k) (i := i) (d := d) z
  have hdet : ∀ L : ℂ →L[ℝ] ℂ,
      L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := fun L => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI (L : ℂ →ₗ[ℝ] ℂ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    ring
  rw [hdet, h1, hI]
  set θ := Real.pi * pairArg d z.re
  have hθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have e : d * ((a * Real.cos θ - -d * c * Real.sin θ) * (b * Real.sin θ) -
      (a * Real.sin θ + -d * c * Real.cos θ) * (b * Real.cos θ)) = b * c := by
    linear_combination b * c * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hdd + b * c * hθ
  rw [e]
  exact mul_pos hb hc

/-- The coordinates meet the real axis only next to the ends of the arc. -/
theorem pairArg_eq_of_im_eq_zero (hd : d = 1 ∨ d = -1) {z : ℂ}
    (h : (pairCoord k i d z).im = 0) : pairArg d z.re = 0 ∨ pairArg d z.re = 1 := by
  rw [pairCoord_im] at h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1
    ((mul_eq_zero.1 h).resolve_left (pairScale_mem (k := k) (i := i) z).1.ne')
  have hs : pairArg d z.re = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  obtain ⟨a, b⟩ := pairArg_mem hd z.re
  rw [hs] at a b
  have h0 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have h2 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact Or.inl (by simpa using hs)
  · exact Or.inr (by simpa using hs)

/-- The coordinates miss the old strands of the component. -/
theorem pairCoord_ne_point (hd : d = 1 ∨ d = -1) (z : ℂ) {a : Strand k} (ha : a.1 = i) :
    pairCoord k i d z ≠ a.point := fun h => by
  have him : (pairCoord k i d z).im = 0 := by
    rw [h]
    obtain ⟨j, x | x⟩ := a <;> simp [Strand.point]
  obtain ⟨a0, a1⟩ := Real.arctan_mem_Ioo z.im
  obtain ⟨w0, -⟩ := pairWidth_mem (k := k) (i := i)
  set κ := pairWidth k i with hκ
  set t := Real.arctan z.im
  have ht : -2 < t := by linarith [Real.pi_le_four]
  have key : ∀ (j n : ℕ), j < n → (n : ℝ) + 2 ≤ pairBound k i →
      copyRadius j < copyRadius n * (1 + κ * t) := fun j n hjn hn => by
    obtain ⟨r0, r1⟩ := copyRadius_mem n
    have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hj : copyRadius j ≤ copyRadius n - 1 / ((n + 1) * (n + 2)) := by
      have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have e : copyRadius n - 1 / ((n + 1) * (n + 2)) = (n : ℝ) / (n + 1) := by
        unfold copyRadius
        field_simp
        ring
      rw [e, copyRadius, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 2 * κ < 1 / ((n + 1) * (n + 2)) := by
      have hM := two_le_pairBound (k := k) (i := i)
      have e : 2 * κ = 1 / (4 * pairBound k i ^ 2) := by
        rw [hκ, pairWidth]
        field_simp
        ring
      rw [e]
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      nlinarith
    have h3 : copyRadius n * (-2 * κ) ≤ copyRadius n * (κ * t) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h4 : copyRadius n * (2 * κ) ≤ 2 * κ := mul_le_of_le_one_left (by linarith) r1.le
    linarith
  have hpos : ∀ n, 0 < copyRadius n * (1 + κ * t) := fun n =>
    mul_pos (Strand.copyRadius_pos n) (by
      nlinarith [(pairWidth_mem (k := k) (i := i)).2])
  rcases pairArg_eq_of_im_eq_zero hd him with h0 | h1
  · have e : pairCoord k i d z = ((copyRadius (k.1 i) * (1 + κ * t) : ℝ) : ℂ) := by
      simp [pairCoord, h0, pairRadius_eq le_rfl zero_le_one, t, κ]
    obtain ⟨j, x | x⟩ := a <;> obtain rfl : j = i := ha <;> rw [e] at h <;>
      simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, ← Complex.ofReal_neg,
        Complex.ofReal_inj] at h
    · have := key x (k.1 j) x.2 (by
        unfold pairBound; linarith [(Nat.cast_nonneg (k.2 j) : (0 : ℝ) ≤ k.2 j)])
      linarith
    · linarith [hpos (k.1 j), Strand.copyRadius_pos (x : ℕ)]
  · have e : pairCoord k i d z = ((-(copyRadius (k.2 i) * (1 + κ * t)) : ℝ) : ℂ) := by
      simp [pairCoord, h1, pairRadius_eq zero_le_one le_rfl, t, κ, Complex.exp_pi_mul_I]
    obtain ⟨j, x | x⟩ := a <;> obtain rfl : j = i := ha <;> rw [e] at h <;>
      simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, ← Complex.ofReal_neg,
        Complex.ofReal_inj] at h
    · linarith [hpos (k.2 j), Strand.copyRadius_pos (x : ℕ)]
    · have := key x (k.2 j) x.2 (by
        unfold pairBound; linarith [(Nat.cast_nonneg (k.1 j) : (0 : ℝ) ≤ k.1 j)])
      linarith

end Lasagna.TwistModel

end
