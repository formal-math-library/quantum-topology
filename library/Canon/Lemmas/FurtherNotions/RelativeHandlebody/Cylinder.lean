/-
The product handlebody `M_s × [0, 1]`.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The identity of relative 2-handlebodies

The product `M_s × [0, 1]`, as a relative 2-handlebody built on `M_{s,s}`, has no 1-handles and one
2-handle for each handle of `M_s`.  The attaching circle runs up from one foot of the handle on the
floor to the same foot of the handle on the ceiling, over the latter, down from its other foot, and
over the handle on the floor.  Its framing is the plane of the picture, `y = 0`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.cylinder`: the product handlebody.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The shape of the strips -/

/-- Half the width of the strips at height `z`, up to a factor: it is `z` near the floor and `2 - z`
near the ceiling. -/
def stripWidth (z : ℝ) : ℝ :=
  z + (2 - 2 * z) * Real.smoothTransition (z - 1 / 2)

/-- Near the floor the strip is as wide as it is high. -/
theorem stripWidth_of_le {z : ℝ} (h : z ≤ 1 / 2) : stripWidth z = z := by
  rw [stripWidth, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- Near the ceiling the width of the strip is the distance from the ceiling. -/
theorem stripWidth_of_ge {z : ℝ} (h : 3 / 2 ≤ z) : stripWidth z = 2 - z := by
  rw [stripWidth, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The width of the strip is positive between the floor and the ceiling. -/
theorem stripWidth_pos {z : ℝ} (h0 : 0 < z) (h2 : z < 2) : 0 < stripWidth z := by
  have h := Real.smoothTransition.nonneg (z - 1 / 2)
  obtain h1 | h1 := (Real.smoothTransition.le_one (z - 1 / 2)).lt_or_eq
  · rw [stripWidth, show z + (2 - 2 * z) * Real.smoothTransition (z - 1 / 2) =
      (1 - Real.smoothTransition (z - 1 / 2)) * z +
        Real.smoothTransition (z - 1 / 2) * (2 - z) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h0) (mul_nonneg h (by linarith))
  · rw [stripWidth, h1]
    linarith

/-- The width of the strip is at most `3 / 2`. -/
theorem stripWidth_le {z : ℝ} (h0 : 0 < z) (h2 : z < 2) : stripWidth z ≤ 3 / 2 := by
  obtain h | h := le_total z (1 / 2)
  · rw [stripWidth_of_le h]
    linarith
  obtain h' | h' := le_total (3 / 2) z
  · rw [stripWidth_of_ge h']
    linarith
  have h3 := Real.smoothTransition.nonneg (z - 1 / 2)
  have h4 := Real.smoothTransition.le_one (z - 1 / 2)
  rw [stripWidth]
  nlinarith

/-- The width of the strip depends smoothly on the height. -/
theorem contDiff_stripWidth : ContDiff ℝ ∞ stripWidth := by
  unfold stripWidth
  exact contDiff_id.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The slope of the ray with parameter `t`; the rays with `|t| ≤ 1` sweep out the strip. -/
def slope (t : ℝ) : ℝ :=
  t / (3 + t ^ 2)

/-- The slope of a ray depends smoothly on its parameter. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  contDiff_id.div (by fun_prop) fun t => by positivity

/-- The slope of every ray is less than `1 / 3`. -/
theorem abs_slope_lt (t : ℝ) : |slope t| < 1 / 3 := by
  rw [slope, abs_div, abs_of_pos (by positivity : 0 < 3 + t ^ 2), div_lt_iff₀ (by positivity)]
  nlinarith [sq_abs t, sq_nonneg (|t| - 3 / 2)]

/-- The derivative of the slope. -/
theorem hasDerivAt_slope (t : ℝ) : HasDerivAt slope ((3 - t ^ 2) / (3 + t ^ 2) ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => 3 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 3
  refine ((hasDerivAt_id t).div h (by positivity)).congr_deriv ?_
  simp only [id]
  ring

/-- The rays of the strip have different slopes. -/
theorem injOn_slope {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : slope t = slope t') :
    t = t' := by
  rw [slope, slope, div_eq_div_iff (by positivity) (by positivity)] at h
  have h1 : (t - t') * (3 - t * t') = 0 := by linarith
  have h2 : t * t' ≤ 1 := by
    calc t * t' ≤ |t * t'| := le_abs_self _
      _ = |t| * |t'| := abs_mul _ _
      _ ≤ 1 := mul_le_one₀ ht (abs_nonneg _) ht'
  obtain h3 | h3 := mul_eq_zero.1 h1
  · linarith
  · linarith

/-- The length of the vector with slope `slope t` and height one. -/
def raySize (t : ℝ) : ℝ :=
  √(1 + slope t ^ 2)

/-- The vector of a ray has at least length one. -/
theorem one_le_raySize (t : ℝ) : 1 ≤ raySize t := by
  rw [raySize, Real.one_le_sqrt]
  linarith [sq_nonneg (slope t)]

/-- The length of the vector of a ray is positive. -/
theorem raySize_pos (t : ℝ) : 0 < raySize t :=
  one_pos.trans_le (one_le_raySize t)

/-- The square of the length of the vector of a ray. -/
theorem sq_raySize (t : ℝ) : raySize t ^ 2 = 1 + slope t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The length of the vector of a ray depends smoothly on the parameter. -/
theorem contDiff_raySize : ContDiff ℝ ∞ raySize :=
  (contDiff_const.add (contDiff_slope.pow 2)).sqrt fun t => by positivity

/-- The height of the point with parameters `s` and `t` on a strip that runs from the floor,
`s = 0`, to the ceiling, `s = 1 / 2`. -/
def stripHeight (s t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * s - 1 / 2)) * (Real.exp (4 * s) / (8 * raySize t)) +
    Real.smoothTransition (4 * s - 1 / 2) * (2 - Real.exp (2 - 4 * s) / (8 * raySize t))

/-- The height of a point of the strip near the floor. -/
theorem stripHeight_of_le {s : ℝ} (h : s ≤ 1 / 8) (t : ℝ) :
    stripHeight s t = Real.exp (4 * s) / (8 * raySize t) := by
  rw [stripHeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The height of a point of the strip near the ceiling. -/
theorem stripHeight_of_ge {s : ℝ} (h : 3 / 8 ≤ s) (t : ℝ) :
    stripHeight s t = 2 - Real.exp (2 - 4 * s) / (8 * raySize t) := by
  rw [stripHeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The height of a point of the strip depends smoothly on both parameters. -/
theorem contDiff_stripHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => stripHeight p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (4 * p.1 - 1 / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 8 * raySize p.2 :=
    contDiff_const.mul (contDiff_raySize.comp contDiff_snd)
  have h3 : ∀ p : ℝ × ℝ, 8 * raySize p.2 ≠ 0 := fun p => by
    have := raySize_pos p.2
    positivity
  unfold stripHeight
  exact ((contDiff_const.sub h1).mul ((contDiff_const.mul contDiff_fst).exp.div h2 h3)).add
    (h1.mul (contDiff_const.sub
      ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).exp.div h2 h3)))

/-- The square of `e` is less than `8`. -/
theorem exp_two_lt : Real.exp 2 < 8 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

/-- The square root of `e` is less than `2`. -/
theorem exp_half_lt : Real.exp (1 / 2) < 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

/-- The distances from the floor and the ceiling that occur in the height of a strip are positive.
-/
theorem exp_div_pos (r t : ℝ) : 0 < Real.exp r / (8 * raySize t) :=
  div_pos (Real.exp_pos r) (mul_pos (by norm_num) (raySize_pos t))

/-- These distances are largest on the vertical ray. -/
theorem exp_div_le (r t : ℝ) : Real.exp r / (8 * raySize t) ≤ Real.exp r / 8 :=
  div_le_div_of_nonneg_left (Real.exp_pos r).le (by norm_num) (by linarith [one_le_raySize t])

/-- These distances are less than `1` for exponents of at most `2`. -/
theorem exp_div_lt_one {r : ℝ} (hr : r ≤ 2) (t : ℝ) : Real.exp r / (8 * raySize t) < 1 := by
  refine (exp_div_le r t).trans_lt ?_
  rw [div_lt_one (by norm_num)]
  exact (Real.exp_le_exp.2 hr).trans_lt exp_two_lt

/-- These distances are less than `2` for exponents of at most `5 / 2`. -/
theorem exp_div_lt_two {r : ℝ} (hr : r ≤ 5 / 2) (t : ℝ) : Real.exp r / (8 * raySize t) < 2 := by
  refine (exp_div_le r t).trans_lt ?_
  rw [div_lt_iff₀ (by norm_num)]
  calc Real.exp r ≤ Real.exp (2 + 1 / 2) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 2 * Real.exp (1 / 2) := Real.exp_add _ _
    _ < 8 * 2 := mul_lt_mul'' exp_two_lt exp_half_lt (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 2 * 8 := by norm_num

/-- The strip lies between the floor and the ceiling, even a little beyond its ends. -/
theorem stripHeight_mem {s : ℝ} (h1 : -(1 / 8) < s) (h2 : s < 5 / 8) (t : ℝ) :
    stripHeight s t ∈ Ioo (0 : ℝ) 2 := by
  have h3 := Real.smoothTransition.nonneg (4 * s - 1 / 2)
  have h4 := Real.smoothTransition.le_one (4 * s - 1 / 2)
  exact convex_Ioo (0 : ℝ) 2 ⟨exp_div_pos _ t, exp_div_lt_two (by linarith) t⟩
    ⟨by linarith [exp_div_lt_two (show 2 - 4 * s ≤ 5 / 2 by linarith) t],
      by linarith [exp_div_pos (2 - 4 * s) t]⟩ (by linarith) h3 (by ring)

/-- The height increases along every ray of the strip. -/
theorem strictMonoOn_stripHeight (t : ℝ) :
    StrictMonoOn (fun s => stripHeight s t) (Icc 0 (1 / 2)) := by
  intro s hs s' hs' h
  have hρ : Real.smoothTransition (4 * s - 1 / 2) ≤ Real.smoothTransition (4 * s' - 1 / 2) :=
    Real.smoothTransition.monotone (by linarith)
  have h0 := Real.smoothTransition.nonneg (4 * s' - 1 / 2)
  have h1 := Real.smoothTransition.le_one (4 * s' - 1 / 2)
  have hc : 0 < 8 * raySize t := mul_pos (by norm_num) (raySize_pos t)
  have hA : Real.exp (4 * s) / (8 * raySize t) < Real.exp (4 * s') / (8 * raySize t) :=
    div_lt_div_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hc
  have hB : Real.exp (2 - 4 * s') / (8 * raySize t) < Real.exp (2 - 4 * s) / (8 * raySize t) :=
    div_lt_div_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hc
  have hA1 := exp_div_lt_one (show 4 * s ≤ 2 by linarith [hs.2]) t
  have hB1 := exp_div_lt_one (show 2 - 4 * s ≤ 2 by linarith [hs.1]) t
  simp only [stripHeight]
  generalize Real.smoothTransition (4 * s - 1 / 2) = ρ at *
  generalize Real.smoothTransition (4 * s' - 1 / 2) = ρ' at *
  generalize Real.exp (4 * s) / (8 * raySize t) = A at *
  generalize Real.exp (4 * s') / (8 * raySize t) = A' at *
  generalize Real.exp (2 - 4 * s) / (8 * raySize t) = B at *
  generalize Real.exp (2 - 4 * s') / (8 * raySize t) = B' at *
  have h2 : 0 ≤ (ρ' - ρ) * (2 - A - B) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (1 - ρ') * (A' - A) + ρ' * (B - B') := by
    obtain h | h := h0.eq_or_lt
    · rw [← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
        (mul_pos h (by linarith))
  linarith

/-- The derivative of the height along a ray of the strip is positive. -/
theorem exists_hasDerivAt_stripHeight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun s => stripHeight s t) d s := by
  have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 s := by simpa using (hasDerivAt_id s).const_mul 4
  have h2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (4 * s - 1 / 2))
      (deriv Real.smoothTransition (4 * s - 1 / 2) * 4) s :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.hasDerivAt.comp s
      (h1.sub_const _)
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (4 * s) / (8 * raySize t))
      (Real.exp (4 * s) * 4 / (8 * raySize t)) s := h1.exp.div_const _
  have h4 : HasDerivAt (fun s : ℝ => 2 - Real.exp (2 - 4 * s) / (8 * raySize t))
      (-(Real.exp (2 - 4 * s) * (-4) / (8 * raySize t))) s :=
    ((h1.const_sub 2).exp.div_const _).const_sub 2
  refine ⟨_, ?_, ((h2.const_sub 1).mul h3).add (h2.mul h4)⟩
  have h0 := Real.smoothTransition.nonneg (4 * s - 1 / 2)
  have h1 := Real.smoothTransition.le_one (4 * s - 1 / 2)
  have hd : 0 ≤ deriv Real.smoothTransition (4 * s - 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hA := exp_div_pos (4 * s) t
  have hB := exp_div_pos (2 - 4 * s) t
  have hA1 := exp_div_lt_one (show 4 * s ≤ 2 by linarith [hs.2]) t
  have hB1 := exp_div_lt_one (show 2 - 4 * s ≤ 2 by linarith [hs.1]) t
  have e1 : Real.exp (4 * s) * 4 / (8 * raySize t) = 4 * (Real.exp (4 * s) / (8 * raySize t)) := by
    ring
  have e2 : Real.exp (2 - 4 * s) * (-4) / (8 * raySize t) =
      -4 * (Real.exp (2 - 4 * s) / (8 * raySize t)) := by ring
  rw [e1, e2]
  generalize Real.smoothTransition (4 * s - 1 / 2) = ρ at *
  generalize deriv Real.smoothTransition (4 * s - 1 / 2) = ρ' at *
  generalize Real.exp (4 * s) / (8 * raySize t) = A at *
  generalize Real.exp (2 - 4 * s) / (8 * raySize t) = B at *
  have h2 : 0 ≤ ρ' * 4 * (2 - A - B) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (1 - ρ) * (4 * A) + ρ * (4 * B) := by
    obtain h | h := h0.eq_or_lt
    · rw [← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
        (mul_pos h (by linarith))
  linarith

/-! ### The strips in the coordinates of the feet -/

/-- The point with parameters `s` and `t` on a strip that runs from the floor to the ceiling, in the
coordinates of the foot on the floor. -/
def strip (s t : ℝ) : Space :=
  !₂[8 * (slope t * stripWidth (stripHeight s t)), 0, 8 * stripHeight s t]

/-- The direction of the strip at its end on the floor. -/
def rayUp (t : ℝ) : Space :=
  !₂[slope t / raySize t, 0, 1 / raySize t]

/-- The direction of the strip at its end on the ceiling. -/
def rayDown (t : ℝ) : Space :=
  !₂[slope t / raySize t, 0, -1 / raySize t]

/-- The direction of the strip on the floor is a unit vector. -/
theorem norm_rayUp (t : ℝ) : ‖rayUp t‖ = 1 := by
  have h := sq_raySize t
  have h0 := raySize_pos t
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [rayUp, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  linarith

/-- The direction of the strip on the ceiling is a unit vector. -/
theorem norm_rayDown (t : ℝ) : ‖rayDown t‖ = 1 := by
  have h := sq_raySize t
  have h0 := raySize_pos t
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [rayDown, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  linarith

/-- The inversion of a multiple of a unit vector. -/
theorem invert_smul {u : Space} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) : invert (r • u) = r⁻¹ • u := by
  ext i
  rw [invert_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

/-- Near the floor the strip is radial. -/
theorem strip_of_le {s : ℝ} (h : s ≤ 1 / 8) (t : ℝ) : strip s t = Real.exp (4 * s) • rayUp t := by
  have h0 := raySize_pos t
  have h1 : stripHeight s t ≤ 1 / 2 := by
    rw [stripHeight_of_le h]
    refine (exp_div_le _ t).trans ?_
    have := (Real.exp_le_exp.2 (show 4 * s ≤ 1 / 2 by linarith)).trans_lt exp_half_lt
    linarith
  have h2 := (stripWidth_of_le h1).trans (stripHeight_of_le h t)
  ext i
  fin_cases i
  · simp [strip, rayUp, h2]
    field_simp
  · simp [strip, rayUp]
  · simp [strip, rayUp, stripHeight_of_le h]
    field_simp

/-- Near the ceiling the strip is radial. -/
theorem strip_of_ge {s : ℝ} (h : 3 / 8 ≤ s) (t : ℝ) :
    strip s t = raise 16 (Real.exp (2 - 4 * s) • rayDown t) := by
  have h0 := raySize_pos t
  have h1 : 3 / 2 ≤ stripHeight s t := by
    rw [stripHeight_of_ge h]
    have h2 := exp_div_le (2 - 4 * s) t
    have := (Real.exp_le_exp.2 (show 2 - 4 * s ≤ 1 / 2 by linarith)).trans_lt exp_half_lt
    linarith
  have h2 : stripWidth (stripHeight s t) = Real.exp (2 - 4 * s) / (8 * raySize t) := by
    rw [stripWidth_of_ge h1, stripHeight_of_ge h, sub_sub_cancel]
  ext i
  fin_cases i
  · simp [strip, rayDown, h2]
    field_simp
  · simp [strip, rayDown]
  · simp [strip, rayDown, stripHeight_of_ge h]
    field_simp
    ring

/-- A foot on the ceiling is the foot on the floor below it, raised. -/
theorem standardFoot_two (i : ℕ) (b : Bool) (v : Space) :
    standardFoot i 2 b v = standardFoot i 0 b (raise 16 v) := by
  ext j
  cases b <;> fin_cases j <;> simp [standardFoot] <;> ring

/-! ### The base and its front boundary -/

/-- The cylinder `M_n × [0, 1]` before the 2-handles are attached. -/
def cylinderBase (n : ℕ) : OneHandlebody n n where
  height := 2
  one_le_height := by norm_num
  handles := ∅
  isFeet := by
    rw [union_empty]
    refine (isFeet_standardFeet n 0).union (isFeet_standardFeet n 2)
      fun φ hφ ψ hψ b c v hv w hw e => ?_
    have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
    have h2 := abs_le.1 (abs_sub_le_of_mem_standardFeet hψ c hw)
    rw [e] at h1
    linarith
  mem_slab φ hφ := hφ.elim

variable {n i : ℕ}

/-- The standard feet on the floor and on the ceiling are feet of the cylinder. -/
theorem standardFoot_mem_cylinderBase_feet (hi : i < n) {z : ℝ} (hz : z = 0 ∨ z = 2) :
    standardFoot i z ∈ (cylinderBase n).region.feet := by
  obtain rfl | rfl := hz
  · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr ⟨i, hi, rfl⟩

/-- The multiples of a unit vector by numbers close to one lie in the shell. -/
theorem exp_mem_shell {r : ℝ} (h1 : -(1 / 2) ≤ r) (h2 : r ≤ 1 / 2) {u : Space} (hu : ‖u‖ = 1) :
    Real.exp r • u ∈ shell := by
  rw [shell, mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_of_nonneg (Real.exp_pos r).le]
  refine ⟨?_, (Real.exp_le_exp.2 h2).trans_lt exp_half_lt⟩
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 h1)
  have h3 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [exp_half_lt, Real.exp_pos (-(1 / 2))]

/-- At the floor the strip over one foot continues in the strip over the other foot. -/
theorem rel_floor (hi : i < n) (b : Bool) {s : ℝ} (hs : |s| ≤ 1 / 8) (t : ℝ) :
    (cylinderBase n).region.Rel (standardFoot i 0 b (strip s t))
      (standardFoot i 0 (!b) (strip (-s) t)) := by
  have h := abs_le.1 hs
  refine Or.inr ⟨_, standardFoot_mem_cylinderBase_feet hi (Or.inl rfl), b,
    Real.exp (4 * s) • rayUp t, exp_mem_shell (by linarith) (by linarith) (norm_rayUp t), ?_, ?_⟩
  · rw [strip_of_le h.2]
  · rw [invert_smul (norm_rayUp t) (Real.exp_pos _), strip_of_le (by linarith), ← Real.exp_neg,
      mul_neg]

/-- At the ceiling the strip over one foot continues in the strip over the other foot. -/
theorem rel_ceiling (hi : i < n) (b : Bool) {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 8) (t : ℝ) :
    (cylinderBase n).region.Rel (standardFoot i 0 b (strip s t))
      (standardFoot i 0 (!b) (strip (1 - s) t)) := by
  have h := abs_le.1 hs
  refine Or.inr ⟨_, standardFoot_mem_cylinderBase_feet hi (Or.inr rfl), b,
    Real.exp (2 - 4 * s) • rayDown t,
    exp_mem_shell (by linarith) (by linarith) (norm_rayDown t), ?_, ?_⟩
  · rw [strip_of_ge (by linarith), standardFoot_two]
  · rw [invert_smul (norm_rayDown t) (Real.exp_pos _), strip_of_ge (by linarith), ← Real.exp_neg,
      standardFoot_two]
    congr 4
    ring

/-- The point at the distance `e ^ (1 / 2)` on a ray has a height greater than one. -/
theorem one_lt_exp_div (t : ℝ) : 1 < Real.exp (1 / 2) / raySize t := by
  have h1 : raySize t ≤ 5 / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := sq_le_sq' (by linarith [neg_abs_le (slope t), abs_slope_lt t])
      ((le_abs_self _).trans (abs_slope_lt t).le)
    linarith
  rw [one_lt_div (raySize_pos t)]
  linarith [Real.add_one_le_exp (1 / 2 : ℝ)]

/-- Away from the floor the strip lies above the foot on the floor. -/
theorem one_lt_stripHeight {s : ℝ} (h1 : 1 / 8 ≤ s) (t : ℝ) :
    1 < 8 * stripHeight s t := by
  obtain h | h := le_total s (1 / 2)
  · have h3 := (strictMonoOn_stripHeight t).monotoneOn (a := 1 / 8) (b := s)
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, h⟩ h1
    have h4 : 8 * stripHeight (1 / 8) t = Real.exp (1 / 2) / raySize t := by
      rw [stripHeight_of_le le_rfl]
      have := raySize_pos t
      field_simp
      norm_num
    have h5 := one_lt_exp_div t
    linarith
  · rw [stripHeight_of_ge (by linarith)]
    linarith [exp_div_lt_one (show 2 - 4 * s ≤ 2 by linarith) t]

/-- Away from the ceiling the strip lies below the foot on the ceiling. -/
theorem stripHeight_lt {s : ℝ} (h2 : s ≤ 3 / 8) (t : ℝ) :
    8 * stripHeight s t < 15 := by
  obtain h | h := le_total 0 s
  · have h3 := (strictMonoOn_stripHeight t).monotoneOn (a := s) (b := 3 / 8)
      ⟨h, by linarith⟩ ⟨by norm_num, by norm_num⟩ h2
    have h4 : 8 * stripHeight (3 / 8) t = 16 - Real.exp (1 / 2) / raySize t := by
      rw [stripHeight_of_ge le_rfl]
      have := raySize_pos t
      field_simp
      norm_num
      ring
    have h5 := one_lt_exp_div t
    linarith
  · rw [stripHeight_of_le (by linarith)]
    linarith [exp_div_lt_one (show 4 * s ≤ 2 by linarith) t]

/-- In the coordinates of the foot on the floor, the strip stays outside the ball. -/
theorem norm_strip {s : ℝ} (h1 : -(1 / 8) < s) (t : ℝ) :
    1 / 2 < ‖strip s t‖ ∧ (0 ≤ s → 1 ≤ ‖strip s t‖) ∧ (0 < s → 1 < ‖strip s t‖) := by
  obtain h | h := le_total s (1 / 8)
  · refine ⟨?_, ?_⟩
    · rw [strip_of_le h]
      exact (exp_mem_shell (by linarith) (by linarith) (norm_rayUp t)).1
    · rw [strip_of_le h, norm_smul, norm_rayUp, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ⟨fun h => Real.one_le_exp (by linarith), fun h => Real.one_lt_exp_iff.2 (by linarith)⟩
  · have h3 : 1 < ‖strip s t‖ := (one_lt_stripHeight h t).trans_le
      ((le_abs_self _).trans (PiLp.norm_apply_le (strip s t) 2))
    exact ⟨by linarith, fun _ => h3.le, fun _ => h3⟩

/-- In the coordinates of the foot on the ceiling, the strip stays outside the ball. -/
theorem norm_of_raise_eq_strip {s : ℝ} (h2 : s < 5 / 8) {t : ℝ} {v : Space}
    (hv : raise 16 v = strip s t) :
    1 / 2 < ‖v‖ ∧ (s ≤ 1 / 2 → 1 ≤ ‖v‖) ∧ (s < 1 / 2 → 1 < ‖v‖) := by
  obtain h | h := le_total (3 / 8) s
  · rw [strip_of_ge h] at hv
    obtain rfl := injective_raise _ hv
    refine ⟨(exp_mem_shell (by linarith) (by linarith) (norm_rayDown t)).1, ?_⟩
    rw [norm_smul, norm_rayDown, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨fun h => Real.one_le_exp (by linarith), fun h => Real.one_lt_exp_iff.2 (by linarith)⟩
  · have h3 : 1 < ‖v‖ := by
      have h4 := stripHeight_lt h t
      have h5 : v 2 + 16 = 8 * stripHeight s t := by
        rw [← raise_apply_two, hv]
        rfl
      have h6 := (neg_abs_le (v 2)).trans' (neg_le_neg (PiLp.norm_apply_le v 2))
      linarith
    exact ⟨by linarith, fun _ => h3.le, fun _ => h3⟩

/-- The strip stays close to the vertical line through the foot. -/
theorem abs_strip_apply_zero_lt {s : ℝ} (h1 : -(1 / 8) < s) (h2 : s < 5 / 8) (t : ℝ) :
    |strip s t 0| < 4 := by
  have h3 := stripHeight_mem h1 h2 t
  have h4 := stripWidth_pos h3.1 h3.2
  have h5 := stripWidth_le h3.1 h3.2
  have h6 : |slope t * stripWidth (stripHeight s t)| < 1 / 3 * (3 / 2) := by
    rw [abs_mul, abs_of_pos h4]
    exact mul_lt_mul (abs_slope_lt t) h5 h4 (by norm_num)
  show |8 * (slope t * stripWidth (stripHeight s t))| < 4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith

/-- The strip over a foot lies in the region outside the feet. -/
theorem standardFoot_strip_mem_outside (n i : ℕ) (b : Bool) {s : ℝ} (h1 : -(1 / 8) < s)
    (h2 : s < 5 / 8) (t : ℝ) :
    standardFoot i 0 b (strip s t) ∈ (cylinderBase n).region.outside := by
  have h3 := stripHeight_mem h1 h2 t
  have h4 : standardFoot i 0 b (strip s t) 2 = stripHeight s t := by
    rw [standardFoot_apply_two, show strip s t 2 = 8 * stripHeight s t from rfl]
    ring
  refine ⟨?_, fun h => ?_⟩
  · rw [← h4] at h3
    exact h3
  simp only [mem_iUnion] at h
  obtain ⟨φ, hφ, c, v, hv, e⟩ := h
  have hv' := mem_closedBall_zero_iff.1 hv
  have hv2 := abs_apply_le (closedBall_subset_closedBall (by norm_num) hv) 0
  obtain (⟨j, -, rfl⟩ | hφ) | ⟨j, -, rfl⟩ := hφ
  · obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1 h2 t).le
      (hv2.trans_lt (by norm_num)) (congrArg (fun p : Space => p 0) e.symm)
    obtain rfl := standardFoot_injective _ _ _ e
    linarith [(norm_strip h1 t).1]
  · exact hφ.elim
  · obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1 h2 t).le
      (hv2.trans_lt (by norm_num)) (congrArg (fun p : Space => p 0) e.symm)
    exact absurd (norm_of_raise_eq_strip h2 (standardFoot_injective _ _ _
      ((standardFoot_two _ _ _).symm.trans e))).1 hv'.not_gt

/-! ### The bands of the identity -/

/-- The strip is a smooth map. -/
theorem contDiff_strip : ContDiff ℝ ∞ fun p : ℝ × ℝ => strip p.1 p.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const.mul ((contDiff_slope.comp contDiff_snd).mul
      (contDiff_stripWidth.comp contDiff_stripHeight))
  · exact contDiff_const
  · exact contDiff_const.mul contDiff_stripHeight

/-- The strip is an immersion. -/
theorem injective_fderiv_strip {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (ht : |t| ≤ 1) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => strip p.1 p.2) (s, t)) := by
  have hF := (contDiff_strip.differentiable (by simp) (s, t)).hasFDerivAt
  have hg := (contDiff_stripHeight.differentiable (by simp) (s, t)).hasFDerivAt
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_stripHeight hs t
  have hp : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have e1 : fderiv ℝ (fun p : ℝ × ℝ => stripHeight p.1 p.2) (s, t) (1, 0) = d :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s hg hp).unique hd'
  have hW := ((contDiff_stripWidth.differentiable (by simp) (stripHeight s t)).hasDerivAt)
  have h0 := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.comp (s, t) hF
  have h2 := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt.comp (s, t) hF
  have hs1 : HasFDerivAt (fun p : ℝ × ℝ => slope p.2)
      (((3 - t ^ 2) / (3 + t ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := slope) (s, t) (hasDerivAt_slope t) hasFDerivAt_snd
  have hw1 : HasFDerivAt (fun p : ℝ × ℝ => stripWidth (stripHeight p.1 p.2))
      (deriv stripWidth (stripHeight s t) • fderiv ℝ (fun p : ℝ × ℝ => stripHeight p.1 p.2) (s, t))
      (s, t) := HasDerivAt.comp_hasFDerivAt (h₂ := stripWidth) (s, t) hW hg
  have h0' := (hs1.mul hw1).const_mul 8
  have h2' : HasFDerivAt (fun p : ℝ × ℝ => 8 * stripHeight p.1 p.2) _ (s, t) := hg.const_mul 8
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have k2 : fderiv ℝ (fun p : ℝ × ℝ => stripHeight p.1 p.2) (s, t) v = 0 := by
    simpa [hv] using DFunLike.congr_fun (h2.unique h2') v
  have k0 : stripWidth (stripHeight s t) * ((3 - t ^ 2) / (3 + t ^ 2) ^ 2 * v.2) = 0 := by
    simpa [hv, k2] using (DFunLike.congr_fun (h0.unique h0') v).symm
  have hm := stripHeight_mem (s := s) (by linarith [hs.1]) (by linarith [hs.2]) t
  have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  have hv2 : v.2 = 0 := by
    have h1 := (stripWidth_pos hm.1 hm.2).ne'
    have h3 : (3 - t ^ 2) / (3 + t ^ 2) ^ 2 ≠ 0 :=
      (div_pos (by linarith) (by positivity)).ne'
    simpa [h1, h3] using k0
  have hv1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [hv2])
  rw [hv1, map_smul, e1, smul_eq_mul] at k2
  rw [hv1, (mul_eq_zero.1 k2).resolve_right hd.ne', zero_smul]

variable (n) in
/-- A point of the front boundary of the cylinder. -/
def cylinderPoint : (cylinderBase n).region.Front :=
  Region.toFront _
    ⟨_, standardFoot_strip_mem_outside n 0 false (s := 0) (by norm_num) (by norm_num) 0⟩

variable (n i) in
/-- The band along which the 2-handle `i` of the cylinder is attached: it runs up over the left foot
for `0 ≤ s ≤ 1 / 2` and down over the right foot for `1 / 2 ≤ s ≤ 1`. -/
def cylinderBand (p : ℝ × ℝ) : (cylinderBase n).region.Front :=
  (cylinderBase n).region.point (cylinderPoint n) <|
    if Int.fract p.1 ≤ 1 / 2 then standardFoot i 0 false (strip (Int.fract p.1) p.2)
    else standardFoot i 0 true (strip (1 - Int.fract p.1) p.2)

/-- The fractional part of a number that is the sum of an integer and a number in `[0, 1)`. -/
theorem fract_eq_of_mem {s r : ℝ} (k : ℤ) (h : s = k + r) (h0 : 0 ≤ r) (h1 : r < 1) :
    Int.fract s = r :=
  Int.fract_eq_iff.2 ⟨h0, h1, k, by rw [h, add_sub_cancel_right]⟩

/-- The band near its part over the left foot, where it runs up. -/
theorem cylinderBand_of_left (hi : i < n) (k : ℤ) {r : ℝ} (h1 : -(1 / 8) < r) (h2 : r < 5 / 8)
    (t : ℝ) : cylinderBand n i (k + r, t) = (cylinderBase n).region.point (cylinderPoint n)
      (standardFoot i 0 false (strip r t)) := by
  obtain h | h := lt_or_ge r 0
  · rw [cylinderBand, fract_eq_of_mem (k - 1) (r := r + 1) (by push_cast; ring) (by linarith)
      (by linarith), if_neg (by linarith), show 1 - (r + 1) = -r by ring]
    exact (Region.point_eq_point_iff
      (standardFoot_strip_mem_outside n i true (by linarith) (by linarith) t)
      (standardFoot_strip_mem_outside n i false h1 h2 t)).2
        (rel_floor hi false (abs_le.2 ⟨by linarith, by linarith⟩) t).symm
  rw [cylinderBand, fract_eq_of_mem k rfl h (by linarith)]
  split_ifs with h3
  · rfl
  · rw [not_le] at h3
    exact (Region.point_eq_point_iff
      (standardFoot_strip_mem_outside n i true (by linarith) (by linarith) t)
      (standardFoot_strip_mem_outside n i false h1 h2 t)).2
        (rel_ceiling hi false (abs_le.2 ⟨by linarith, by linarith⟩) t).symm

/-- The band near its part over the right foot, where it runs down. -/
theorem cylinderBand_of_right (hi : i < n) (k : ℤ) {r : ℝ} (h1 : -(1 / 8) < r) (h2 : r < 5 / 8)
    (t : ℝ) : cylinderBand n i (k - r, t) = (cylinderBase n).region.point (cylinderPoint n)
      (standardFoot i 0 true (strip r t)) := by
  obtain h | h := lt_or_ge 0 r
  · rw [cylinderBand, fract_eq_of_mem (k - 1) (r := 1 - r) (by push_cast; ring) (by linarith)
      (by linarith)]
    split_ifs with h3
    · exact (Region.point_eq_point_iff
        (standardFoot_strip_mem_outside n i false (by linarith) (by linarith) t)
        (standardFoot_strip_mem_outside n i true h1 h2 t)).2
          (rel_ceiling hi true (abs_le.2 ⟨by linarith, by linarith⟩) t).symm
    · rw [sub_sub_cancel]
  · rw [cylinderBand, fract_eq_of_mem k (r := -r) (by ring) (by linarith) (by linarith),
      if_pos (by linarith)]
    exact (Region.point_eq_point_iff
      (standardFoot_strip_mem_outside n i false (by linarith) (by linarith) t)
      (standardFoot_strip_mem_outside n i true h1 h2 t)).2
        (rel_floor hi true (abs_le.2 ⟨by linarith, by linarith⟩) t).symm

/-- Near every point the band is given by the strip over one foot, up to a change of the first
parameter. -/
theorem exists_cylinderBand_eventuallyEq (hi : i < n) (p : ℝ × ℝ) :
    ∃ (b : Bool) (ε c : ℝ), ε ≠ 0 ∧ c + ε * p.1 ∈ Icc (0 : ℝ) (1 / 2) ∧
      cylinderBand n i =ᶠ[𝓝 p] fun q => (cylinderBase n).region.point (cylinderPoint n)
        (standardFoot i 0 b (strip (c + ε * q.1) q.2)) := by
  have h0 := Int.fract_nonneg p.1
  have h1 := Int.fract_lt_one p.1
  have h2 : ((⌊p.1⌋ : ℤ) : ℝ) + Int.fract p.1 = p.1 := Int.floor_add_fract p.1
  obtain h | h := le_or_gt (Int.fract p.1) (1 / 2)
  · refine ⟨false, 1, -⌊p.1⌋, one_ne_zero, ⟨by linarith, by linarith⟩, ?_⟩
    have hU : Continuous fun q : ℝ × ℝ => -(⌊p.1⌋ : ℝ) + 1 * q.1 := by fun_prop
    filter_upwards [hU.continuousAt.eventually (Ioo_mem_nhds (show -(1 / 8) < _ by linarith)
      (show _ < 5 / 8 by linarith))] with q hq
    rw [← cylinderBand_of_left hi ⌊p.1⌋ hq.1 hq.2]
    congr 1
    exact Prod.ext (by simp) rfl
  · refine ⟨true, -1, ⌊p.1⌋ + 1, by norm_num, ⟨by linarith, by linarith⟩, ?_⟩
    have hU : Continuous fun q : ℝ × ℝ => (⌊p.1⌋ : ℝ) + 1 + -1 * q.1 := by fun_prop
    filter_upwards [hU.continuousAt.eventually (Ioo_mem_nhds (show -(1 / 8) < _ by linarith)
      (show _ < 5 / 8 by linarith))] with q hq
    rw [← cylinderBand_of_right hi (⌊p.1⌋ + 1) hq.1 hq.2]
    congr 1
    exact Prod.ext (by push_cast; ring) rfl

/-- The band is a smooth map. -/
theorem contMDiff_cylinderBand (hi : i < n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (cylinderBand n i) := by
  intro p
  obtain ⟨b, ε, c, -, hc, h⟩ := exists_cylinderBand_eventuallyEq hi p
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => standardFoot i 0 b (strip (c + ε * q.1) q.2) :=
    (contDiff_standardFoot i 0 b).comp (contDiff_strip.comp
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd))
  exact (Region.contMDiffAt_point (standardFoot_strip_mem_outside n i b (by linarith [hc.1])
    (by linarith [hc.2]) p.2)).comp p hf.contMDiff.contMDiffAt

/-- The band is an immersion. -/
theorem injective_mfderiv_cylinderBand (hi : i < n) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (cylinderBand n i) p) := by
  obtain ⟨b, ε, c, hε, hc, h⟩ := exists_cylinderBand_eventuallyEq hi p
  have hA : HasFDerivAt (fun q : ℝ × ℝ => (c + ε * q.1, q.2))
      ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst.const_mul ε).const_add c).prodMk hasFDerivAt_snd
  have hS := (contDiff_strip.differentiable (by simp) (c + ε * p.1, p.2)).hasFDerivAt
  have hφ : HasFDerivAt (standardFoot i 0 b) (footLinear b).toContinuousLinearMap
      (strip (c + ε * p.1) p.2) := by
    rw [← fderiv_standardFoot i 0 b (strip (c + ε * p.1) p.2)]
    exact ((contDiff_standardFoot i 0 b).differentiable (by simp) _).hasFDerivAt
  have h1 := HasFDerivAt.comp (g := fun q : ℝ × ℝ => strip q.1 q.2) p hS hA
  have h2 := HasFDerivAt.comp (g := standardFoot i 0 b) p hφ h1
  have hm := standardFoot_strip_mem_outside n i b (show -(1 / 8) < c + ε * p.1 by linarith [hc.1])
    (show c + ε * p.1 < 5 / 8 by linarith [hc.2]) p.2
  have e := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) p
    ((Region.contMDiffAt_point (x₀ := cylinderPoint n) hm).mdifferentiableAt (by simp))
    h2.hasMFDerivAt.mdifferentiableAt
  have i1 : Injective (footLinear b) := fun v w hvw => standardFoot_injective i 0 b (by
    rw [standardFoot_eq]
    exact congrArg (· + standardFoot i 0 b 0) hvw)
  have i2 : Injective ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    fun v w hvw => Prod.ext (mul_left_cancel₀ hε (congrArg Prod.fst hvw :))
      (congrArg Prod.snd hvw :)
  have i3 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (standardFoot i 0 b ∘
      (fun q : ℝ × ℝ => strip q.1 q.2) ∘ fun q : ℝ × ℝ => (c + ε * q.1, q.2)) p) := by
    rw [h2.hasMFDerivAt.mfderiv]
    exact i1.comp ((injective_fderiv_strip hc hp).comp i2)
  rw [h.mfderiv_eq]
  intro v w hvw
  exact i3 (Region.injective_mfderiv_point hm ((DFunLike.congr_fun e v).symm.trans
    (hvw.trans (DFunLike.congr_fun e w))))

/-- Two points on strips are identified only when they are equal or lie over the two feet of one
handle, both at the same end. -/
theorem eq_of_rel_strip {i j : ℕ} {b c : Bool} {s s' t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (hs' : s' ∈ Icc (0 : ℝ) (1 / 2))
    (h : (cylinderBase n).region.Rel (standardFoot i 0 b (strip s t))
      (standardFoot j 0 c (strip s' t'))) :
    i = j ∧ (b = c ∧ strip s t = strip s' t' ∨
      b ≠ c ∧ (s = 0 ∧ s' = 0 ∨ s = 1 / 2 ∧ s' = 1 / 2)) := by
  have h1 : -(1 / 8) < s := by linarith [hs.1]
  have h1' : -(1 / 8) < s' := by linarith [hs'.1]
  have h2 : s < 5 / 8 := by linarith [hs.2]
  have h2' : s' < 5 / 8 := by linarith [hs'.2]
  obtain e | ⟨φ, hφ, d, v, hv, e, e'⟩ := h
  · obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1 h2 t).le
      (abs_strip_apply_zero_lt h1' h2' t') (congrArg (fun p : Space => p 0) e)
    exact ⟨rfl, Or.inl ⟨rfl, standardFoot_injective _ _ _ e⟩⟩
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hv)
  have k1 := (abs_apply_le (mem_closedBall_of_mem_shell hv) 0).trans_lt (by norm_num : (2 : ℝ) < 4)
  have k2 := (abs_apply_le (mem_closedBall_of_mem_shell (invert_mem_shell hv)) 0).trans_lt
    (by norm_num : (2 : ℝ) < 4)
  obtain (⟨k, -, rfl⟩ | hφ) | ⟨k, -, rfl⟩ := hφ
  · obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1 h2 t).le k1
      (congrArg (fun p : Space => p 0) e)
    obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1' h2' t').le k2
      (congrArg (fun p : Space => p 0) e')
    refine ⟨rfl, Or.inr ⟨by cases b <;> simp, Or.inl ?_⟩⟩
    have n1 := norm_strip h1 t
    have n2 := norm_strip h1' t'
    rw [standardFoot_injective _ _ _ e] at n1
    rw [standardFoot_injective _ _ _ e', norm_invert] at n2
    have n3 : ‖v‖ ≤ 1 := (one_le_inv₀ hv0).1 (n2.2.1 hs'.1)
    have n4 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (n1.2.1 hs.1)
    exact ⟨hs.1.eq_or_lt.elim Eq.symm fun h => absurd (n1.2.2 h) n3.not_gt,
      hs'.1.eq_or_lt.elim Eq.symm fun h => absurd (n2.2.2 h) n4.not_gt⟩
  · exact hφ.elim
  · obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1 h2 t).le k1
      (congrArg (fun p : Space => p 0) e)
    obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (abs_strip_apply_zero_lt h1' h2' t').le k2
      (congrArg (fun p : Space => p 0) e')
    refine ⟨rfl, Or.inr ⟨by cases b <;> simp, Or.inr ?_⟩⟩
    have n1 := norm_of_raise_eq_strip h2
      (standardFoot_injective _ _ _ (e.trans (standardFoot_two _ _ _))).symm
    have n2 := norm_of_raise_eq_strip h2'
      (standardFoot_injective _ _ _ (e'.trans (standardFoot_two _ _ _))).symm
    rw [norm_invert] at n2
    have n3 : ‖v‖ ≤ 1 := (one_le_inv₀ hv0).1 (n2.2.1 hs'.2)
    have n4 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (n1.2.1 hs.2)
    exact ⟨hs.2.eq_or_lt.elim id fun h => absurd (n1.2.2 h) n3.not_gt,
      hs'.2.eq_or_lt.elim id fun h => absurd (n2.2.2 h) n4.not_gt⟩

/-- The strip is injective. -/
theorem eq_of_strip_eq_strip {s s' t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (hs' : s' ∈ Icc (0 : ℝ) (1 / 2)) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : strip s t = strip s' t') :
    s = s' ∧ t = t' := by
  have h2 : stripHeight s t = stripHeight s' t' := by
    have := congrArg (fun p : Space => p 2) h
    exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) this
  have h0 : slope t * stripWidth (stripHeight s t) = slope t' * stripWidth (stripHeight s' t') := by
    have := congrArg (fun p : Space => p 0) h
    exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) this
  have hm := stripHeight_mem (s := s) (by linarith [hs.1]) (by linarith [hs.2]) t
  rw [← h2] at h0
  obtain rfl := injOn_slope ht ht' (mul_right_cancel₀ (stripWidth_pos hm.1 hm.2).ne' h0)
  exact ⟨(strictMonoOn_stripHeight t).injOn hs hs' h2, rfl⟩

/-- Every point of the band lies on the strip over one of the two feet, and the ends of the strips
are counted for the left foot. -/
theorem exists_cylinderBand_eq (n i : ℕ) (s t : ℝ) :
    ∃ (b : Bool) (r : ℝ), r ∈ Icc (0 : ℝ) (1 / 2) ∧ (b = true → r ≠ 0 ∧ r ≠ 1 / 2) ∧
      Int.fract s = (if b then 1 - r else r) ∧ cylinderBand n i (s, t) =
        (cylinderBase n).region.point (cylinderPoint n) (standardFoot i 0 b (strip r t)) := by
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  obtain h | h := le_or_gt (Int.fract s) (1 / 2)
  · exact ⟨false, Int.fract s, ⟨h0, h⟩, by simp, by simp, by rw [cylinderBand, if_pos h]⟩
  · exact ⟨true, 1 - Int.fract s, ⟨by linarith, by linarith⟩,
      fun _ => ⟨by linarith, by linarith⟩, by simp, by rw [cylinderBand, if_neg h.not_ge]⟩

/-- The attaching bands of the 2-handles of the cylinder are disjoint embedded annuli. -/
theorem isBandFamily_cylinderBand (n : ℕ) :
    IsBandFamily (𝓡 3) fun i : Fin n => cylinderBand n i := by
  refine ⟨fun i => contMDiff_cylinderBand i.2, fun i s t => ?_,
    fun i s t ht => injective_mfderiv_cylinderBand i.2 ht, fun i j s t s' t' ht ht' h => ?_,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · simp only [cylinderBand, Int.fract_add_one]
  obtain ⟨b, r, hr, hb, hs, e⟩ := exists_cylinderBand_eq n i s t
  obtain ⟨c, r', hr', hc, hs', e'⟩ := exists_cylinderBand_eq n j s' t'
  have h' := (e.symm.trans h).trans e'
  rw [Region.point_eq_point_iff
    (standardFoot_strip_mem_outside n i b (by linarith [hr.1]) (by linarith [hr.2]) t)
    (standardFoot_strip_mem_outside n j c (by linarith [hr'.1]) (by linarith [hr'.2]) t')] at h'
  obtain ⟨hij, ⟨rfl, h1⟩ | ⟨hbc, h1⟩⟩ := eq_of_rel_strip hr hr' h'
  · obtain ⟨rfl, rfl⟩ := eq_of_strip_eq_strip hr hr' ht ht' h1
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (hs'.trans hs.symm)
    exact ⟨Fin.ext hij, rfl, k, by linarith⟩
  · exfalso
    cases b <;> cases c
    · exact hbc rfl
    · have := hc rfl
      tauto
    · have := hb rfl
      tauto
    · exact hbc rfl

namespace Handlebody

/-- The product `M_n × [0, 1]` as a relative 2-handlebody built on `M_{n,n}`, the **identity** of
`M_n`: there is one 2-handle for each handle of `M_n`, attached along a circle that runs once over
the handle on the floor and once over the handle on the ceiling. -/
def cylinder (n : ℕ) : Handlebody n n where
  toOneHandlebody := cylinderBase n
  link := ⟨bandSet fun i : Fin n => cylinderBand n i, n, _, isBandFamily_cylinderBand n, rfl⟩

end Handlebody

end FurtherNotions.RelativeHandlebody

end
