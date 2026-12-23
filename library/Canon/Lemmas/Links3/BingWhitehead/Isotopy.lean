import Canon.Knot.BingDouble
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Links3.BingWhitehead.Pattern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The cores of the patterns of a Bing–Whitehead decomposition

The cores of the two components of the Bing double are isotopic to the curves `Knot.bingPattern`,
and the core of a Whitehead double to the curve `Knot.whiteheadClasp`.  The isotopies pass through
closed curves around the centre of the rectangle.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Real

/-- The factor that moves the unit circle to the boundary of a rectangle while `u` grows from `0` to
`1`. -/
def stretch (h u : ℝ) (z : Circle) : ℝ := 1 - u + u / shrink h (1 / 4) z

variable {h u : ℝ}

theorem stretch_pos (hh : 0 ≤ h) (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Circle) : 0 < stretch h u z := by
  have h1 := shrink_pos hh (by norm_num : (0 : ℝ) < 1 / 4) z
  obtain ⟨h2, h3⟩ := hu
  rcases h3.lt_or_eq with h3 | rfl
  · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  · rw [stretch, sub_self, zero_add]
    positivity

theorem continuous_shrink (h : ℝ) : Continuous fun z : Circle => shrink h (1 / 4) z := by
  unfold shrink
  fun_prop

theorem continuous_stretch {X : Type*} [TopologicalSpace X] (hh : 0 ≤ h) {f : X → ℝ}
    {g : X → Circle} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => stretch h (f x) (g x) :=
  (continuous_const.sub hf).add
    (hf.div ((continuous_shrink h).comp hg) fun x => (shrink_pos hh (by norm_num) (g x)).ne')

theorem abs_stretch_mul_im_le (hh : 0 ≤ h) (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Circle) :
    |stretch h u z * (z : ℂ).im| ≤ 1 - u + u * (h + 1 / 16) := by
  have h1 := shrink_pos hh (by norm_num : (0 : ℝ) < 1 / 4) z
  have h2 : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le
  have h3 : |(z : ℂ).im| / shrink h (1 / 4) z ≤ h + 1 / 16 := by
    rw [div_le_iff₀ h1, mul_comm, ← div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    norm_num
  rw [abs_mul, abs_of_pos (stretch_pos hh hu z), stretch, add_mul, div_mul_eq_mul_div,
    mul_div_assoc]
  exact add_le_add (mul_le_of_le_one_right (by linarith [hu.2]) h2)
    (mul_le_mul_of_nonneg_left h3 hu.1)

theorem abs_stretch_mul_im_eq (hh : 0 ≤ h) (hu : u ∈ Set.Icc (0 : ℝ) 1) {z : Circle}
    (hz : (z : ℂ).re = 0) : |stretch h u z * (z : ℂ).im| = 1 - u + u * (h + 1 / 16) := by
  have h2 : |(z : ℂ).im| = 1 := by
    rw [← Circle.norm_coe z, Complex.abs_im_eq_norm.2 hz]
  have h3 : shrink h (1 / 4) z = 1 / (h + 1 / 16) := by
    rw [shrink, hz, h2, abs_zero, zero_div, max_eq_right (by positivity)]
    norm_num
  rw [abs_mul, abs_of_pos (stretch_pos hh hu z), stretch, h2, h3, mul_one, div_div_eq_mul_div,
    div_one]

/-- A point of a curve around the centre determines the parameter. -/
theorem eq_of_stretch_eq (hh : 0 ≤ h) (hu : u ∈ Set.Icc (0 : ℝ) 1) {y z : Circle}
    (h1 : stretch h u y * (y : ℂ).re = stretch h u z * (z : ℂ).re)
    (h2 : stretch h u y * (y : ℂ).im = stretch h u z * (z : ℂ).im) : y = z := by
  have h3 : (stretch h u y : ℂ) * y = stretch h u z * z := by
    apply Complex.ext <;> simpa using by assumption
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (stretch_pos hh hu y).le,
    Real.norm_of_nonneg (stretch_pos hh hu z).le] at h4
  rw [h4] at h3
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (stretch_pos hh hu z).ne') h3)

/-- The core of a ring is the boundary of a rectangle. -/
theorem ringMap_core (c h : ℝ) (z : Circle) : ringMap c h (z, 0) =
    ((((z : ℂ).re / shrink h (1 / 4) z : ℝ) : ℂ), c + (z : ℂ).im / shrink h (1 / 4) z) := by
  have h1 : size ((0 : closedBall (0 : ℂ) 1) : ℂ) = 1 / 4 := by simp [size]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · rw [Complex.ofReal_re, ringMap, h1]
  · simp [ringMap]
  · rw [ringMap, h1]

/-! ### The Bing double -/

theorem bingMap_core (j : Fin 2) (z : Circle) :
    (bingMap j (z, 0)).1 =
        Circle.exp (2 * π * (1 / 4 + j / 2 + (z : ℂ).im / shrink (1 / 4) (1 / 4) z)) ∧
      ((bingMap j (z, 0)).2 : ℂ) =
        Complex.I ^ (j : ℕ) * ((z : ℂ).re / shrink (1 / 4) (1 / 4) z : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [bingMap, torusMap_fst, ringMap_core]
  · rw [bingMap, torusMap_snd, ringMap_core, exp_neg_pi_div_two_pow, ← inv_pow, inv_neg,
      Complex.inv_I, neg_neg]

theorem bingPattern_eq (j : Fin 2) (s : ℝ) : Knot.bingPattern j s =
    (2 * π * (j / 2 + (Circle.exp s : ℂ).im / 3),
      Complex.I ^ (j : ℕ) * ((Circle.exp s : ℂ).re / 2 : ℝ)) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  match j with
  | 0 =>
    rw [Knot.bingPattern, if_pos rfl]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only [Fin.val_zero]
      push_cast
      ring
    · rw [Fin.val_zero, pow_zero, one_mul, Complex.ofReal_re]
    · rw [Fin.val_zero, pow_zero, one_mul, Complex.ofReal_im]
  | 1 =>
    rw [Knot.bingPattern, if_neg one_ne_zero]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp only [Fin.val_one]
      push_cast
      ring
    · rw [Fin.val_one, pow_one, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    · rw [Fin.val_one, pow_one, Complex.I_mul_im, Complex.ofReal_re]

/-- **The Bing double.** The cores of the two solid tori are isotopic to the curves of
`Knot.bingPattern`. -/
theorem exists_isotopy_bingPattern :
    ∃ (e : Fin 2 → Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (H : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle → Circle × ℂ),
      (∀ j, Topology.IsClosedEmbedding (e j) ∧ Set.range (e j) = bingTorus j) ∧
      Continuous H ∧ (∀ u, Function.Injective fun p => H (u, p)) ∧
      (∀ j s, H (0, j, Circle.exp s) =
        (Circle.exp (Knot.bingPattern j s).1, (Knot.bingPattern j s).2)) ∧
      ∀ j z, H (1, j, z) = ((e j (z, 0)).1, ((e j (z, 0)).2 : ℂ)) := by
  have hh : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hcases : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  let H : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle → Circle × ℂ := fun x =>
    (Circle.exp (2 * π * (x.1 / 4 + x.2.1 / 2 +
        ((1 - x.1) / 3 + x.1) * (stretch (1 / 4) x.1 x.2.2 * (x.2.2 : ℂ).im))),
      Complex.I ^ (x.2.1 : ℕ) *
        (((1 - x.1) / 2 + x.1) * (stretch (1 / 4) x.1 x.2.2 * (x.2.2 : ℂ).re) : ℝ))
  refine ⟨bingMap, H, fun j => ⟨isClosedEmbedding_bingMap j, range_bingMap j⟩, ?_, ?_,
    fun j s => ?_, fun j z => ?_⟩
  · have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle =>
        stretch (1 / 4) x.1 x.2.2 := continuous_stretch hh (by fun_prop) (by fun_prop)
    have h2 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle => (x.2.1 / 2 : ℝ) :=
      (continuous_of_discreteTopology (f := fun j : Fin 2 => (j / 2 : ℝ))).comp (by fun_prop)
    have h3 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Fin 2 × Circle =>
        Complex.I ^ (x.2.1 : ℕ) :=
      (continuous_of_discreteTopology (f := fun j : Fin 2 => Complex.I ^ (j : ℕ))).comp
        (by fun_prop)
    fun_prop
  · rintro u ⟨i, y⟩ ⟨j, z⟩ hyz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyz
    obtain ⟨n, hn⟩ := exp_eq_exp_iff.1 h1
    obtain ⟨hu0, hu1⟩ := u.2
    have ha : 0 < (1 - (u : ℝ)) / 2 + u := by linarith
    have hb : 0 < (1 - (u : ℝ)) / 3 + u := by linarith
    have hb1 : ((1 - (u : ℝ)) / 3 + u) * (1 - u + u * (1 / 4 + 1 / 16)) < 1 / 2 := by
      nlinarith [sq_nonneg ((u : ℝ) - 21 / 44)]
    have hb2 : 1 / 4 < ((1 - (u : ℝ)) / 3 + u) * (1 - u + u * (1 / 4 + 1 / 16)) := by nlinarith
    rcases eq_or_ne i j with rfl | hij
    · have h3 := abs_le.1 (abs_stretch_mul_im_le hh u.2 y)
      have h4 := abs_le.1 (abs_stretch_mul_im_le hh u.2 z)
      have h5 : (n : ℝ) < 1 := by nlinarith
      have h6 : (-1 : ℝ) < n := by nlinarith
      have h7 : n = 0 := by
        norm_cast at h5 h6
        omega
      rw [h7, Int.cast_zero, add_zero, add_right_inj] at hn
      refine congrArg (Prod.mk i) (eq_of_stretch_eq hh u.2 ?_ (mul_left_cancel₀ hb.ne' hn))
      exact mul_left_cancel₀ ha.ne' (Complex.ofReal_injective
        (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h2))
    · have h3 : (y : ℂ).re = 0 ∧ (z : ℂ).re = 0 := by
        have h3 : ((1 - (u : ℝ)) / 2 + u) * (stretch (1 / 4) u y * (y : ℂ).re) = 0 ∧
            ((1 - (u : ℝ)) / 2 + u) * (stretch (1 / 4) u z * (z : ℂ).re) = 0 := by
          have h4 := congrArg Complex.re h2
          have h5 := congrArg Complex.im h2
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcases i j hij <;>
          simp only [H, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, Complex.I_mul_re,
            Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero] at h4 h5
          exacts [⟨h4, h5.symm⟩, ⟨h5, h4.symm⟩]
        exact ⟨(mul_eq_zero_iff_left (stretch_pos hh u.2 y).ne').1
            ((mul_eq_zero_iff_left ha.ne').1 h3.1),
          (mul_eq_zero_iff_left (stretch_pos hh u.2 z).ne').1
            ((mul_eq_zero_iff_left ha.ne').1 h3.2)⟩
      set c := ((1 - (u : ℝ)) / 3 + u) * (1 - u + u * (1 / 4 + 1 / 16))
      have h4 : ∀ z : Circle, (z : ℂ).re = 0 →
          ((1 - (u : ℝ)) / 3 + u) * (stretch (1 / 4) u z * (z : ℂ).im) = c ∨
          ((1 - (u : ℝ)) / 3 + u) * (stretch (1 / 4) u z * (z : ℂ).im) = -c := fun z hz => by
        rcases eq_or_eq_neg_of_abs_eq (abs_stretch_mul_im_eq hh u.2 hz) with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h, mul_neg])
      exfalso
      have h5 : (n : ℝ) < 2 ∧ -2 < (n : ℝ) := by
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcases i j hij <;> rcases h4 y h3.1 with h | h <;>
          rcases h4 z h3.2 with h' | h' <;> rw [h, h'] at hn <;> norm_num at hn <;>
            constructor <;> linarith
      have h6 : n = -1 ∨ n = 0 ∨ n = 1 := by
        norm_cast at h5
        omega
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcases i j hij <;> rcases h4 y h3.1 with h | h <;>
        rcases h4 z h3.2 with h' | h' <;> rw [h, h'] at hn <;> rcases h6 with rfl | rfl | rfl <;>
          norm_num at hn <;> linarith
  · rw [bingPattern_eq]
    simp only [H, Set.Icc.coe_zero, stretch]
    refine Prod.ext (congrArg Circle.exp ?_)
      (congrArg (fun r : ℝ => Complex.I ^ (j : ℕ) * (r : ℂ)) ?_) <;> ring
  · obtain ⟨h1, h2⟩ := bingMap_core j z
    rw [h1, h2]
    simp only [H, Set.Icc.coe_one, stretch]
    refine Prod.ext (congrArg Circle.exp ?_)
      (congrArg (fun r : ℝ => Complex.I ^ (j : ℕ) * (r : ℂ)) ?_) <;> ring

/-! ### The Whitehead doubles -/

theorem whiteheadMap_core (b : Bool) (z : Circle) :
    (whiteheadMap b (z, 0)).1 =
        Circle.exp (2 * π * (1 / 2 + (z : ℂ).im / shrink (1 / 2) (1 / 4) z)) ∧
      ((whiteheadMap b (z, 0)).2 : ℂ) =
        Circle.exp ((if b then 1 else -1) *
            (π / 2 * (1 / 2 + (z : ℂ).im / shrink (1 / 2) (1 / 4) z))) *
          ((z : ℂ).re / shrink (1 / 2) (1 / 4) z : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [whiteheadMap, torusMap_fst, ringMap_core]
  · rw [whiteheadMap, torusMap_snd, ringMap_core, ← Circle.coe_inv, ← Circle.exp_neg]
    cases b <;> simp

/-- The direction, at the height `t`, of the plane of the closed curves in the isotopy. -/
def turn (u t : ℝ) : ℝ := (1 - u) * arctan (8 / 3 * t) + u * (π / 2 * (1 / 2 + t))

theorem turn_add_one_sub (hu : u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    turn u (t + 1) - turn u t ∈ Set.Ioo 0 π := by
  have h1 : arctan (8 / 3 * t) < arctan (8 / 3 * (t + 1)) := arctan_strictMono (by linarith)
  have h2 := arctan_lt_pi_div_two (8 / 3 * (t + 1))
  have h3 := neg_pi_div_two_lt_arctan (8 / 3 * t)
  have h4 := convex_Ioo 0 π (x := arctan (8 / 3 * (t + 1)) - arctan (8 / 3 * t)) (y := π / 2)
    ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [pi_pos]⟩ (sub_nonneg.2 hu.2) hu.1
    (by ring)
  convert h4 using 1
  simp only [turn, smul_eq_mul]
  ring

theorem exp_arctan_mul_sqrt (b : Bool) (x : ℝ) :
    (Circle.exp ((if b then 1 else -1) * arctan x) : ℂ) * (√(1 + x ^ 2) : ℝ) =
      ⟨1, (if b then 1 else -1) * x⟩ := by
  have h : √(1 + x ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [Circle.coe_exp]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    cases b <;> simp [cos_arctan, h]
  · rw [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im]
    cases b <;> simp [sin_arctan, h]

theorem whiteheadClasp_eq (b : Bool) (s : ℝ) : Knot.whiteheadClasp b s =
    (2 * π * (3 / 4 * (Circle.exp s : ℂ).im),
      1 / 2 + (Circle.exp ((if b then 1 else -1) *
          arctan (8 / 3 * (3 / 4 * (Circle.exp s : ℂ).im))) : ℂ) *
        (√(1 + (8 / 3 * (3 / 4 * (Circle.exp s : ℂ).im)) ^ 2) *
          ((Circle.exp s : ℂ).re / 4) : ℝ)) := by
  rw [Complex.ofReal_mul, ← mul_assoc (Circle.exp _ : ℂ), exp_arctan_mul_sqrt, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Knot.whiteheadClasp, sin_two_mul]
  have h : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by norm_num
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · ring
  · rw [Complex.add_re, Complex.re_mul_ofReal, h.1, one_mul]
  · rw [Complex.add_im, Complex.im_mul_ofReal, h.2]
    ring

/-- Points on two different lines through the centre are different, except for the centre. -/
theorem eq_zero_of_exp_mul_eq {b : Bool} {α β p q : ℝ} (h : sin (α - β) ≠ 0)
    (e : (Circle.exp ((if b then 1 else -1) * α) : ℂ) * p =
      Circle.exp ((if b then 1 else -1) * β) * q) : p = 0 ∧ q = 0 := by
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  rw [Circle.coe_exp, Circle.coe_exp, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h1
  rw [Circle.coe_exp, Circle.coe_exp, Complex.im_mul_ofReal, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h2
  replace h1 : cos α * p = cos β * q := by cases b <;> simpa using h1
  replace h2 : sin α * p = sin β * q := by cases b <;> simpa using h2
  rw [sin_sub] at h
  refine ⟨(mul_eq_zero_iff_left h).1 ?_, (mul_eq_zero_iff_left h).1 ?_⟩
  · linear_combination cos β * h2 - sin β * h1
  · linear_combination cos α * h2 - sin α * h1

/-- **The Whitehead doubles.** The core of the solid torus is isotopic to the curve
`Knot.whiteheadClasp` with the same sign. -/
theorem exists_isotopy_whiteheadClasp (b : Bool) :
    ∃ (e : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1)
      (H : Set.Icc (0 : ℝ) 1 × Circle → Circle × ℂ),
      (Topology.IsClosedEmbedding e ∧ Set.range e = whiteheadTorus b) ∧
      Continuous H ∧ (∀ u, Function.Injective fun z => H (u, z)) ∧
      (∀ s, H (0, Circle.exp s) =
        (Circle.exp (Knot.whiteheadClasp b s).1, (Knot.whiteheadClasp b s).2)) ∧
      ∀ z, H (1, z) = ((e (z, 0)).1, ((e (z, 0)).2 : ℂ)) := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  let height : Set.Icc (0 : ℝ) 1 × Circle → ℝ := fun x =>
    ((1 - x.1) * (3 / 4) + x.1) * (stretch (1 / 2) x.1 x.2 * (x.2 : ℂ).im)
  let width : Set.Icc (0 : ℝ) 1 × Circle → ℝ := fun x =>
    ((1 - x.1) * √(1 + (8 / 3 * height x) ^ 2) + x.1) *
      (((1 - x.1) / 4 + x.1) * (stretch (1 / 2) x.1 x.2 * (x.2 : ℂ).re))
  let H : Set.Icc (0 : ℝ) 1 × Circle → Circle × ℂ := fun x =>
    (Circle.exp (2 * π * (x.1 / 2 + height x)),
      (1 - x.1) / 2 + Circle.exp ((if b then 1 else -1) * turn x.1 (height x)) * (width x : ℂ))
  refine ⟨whiteheadMap b, H, ⟨isClosedEmbedding_whiteheadMap b, range_whiteheadMap b⟩, ?_, ?_,
    fun s => ?_, fun z => ?_⟩
  · have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Circle => stretch (1 / 2) x.1 x.2 :=
      continuous_stretch hh (by fun_prop) (by fun_prop)
    have h2 : Continuous height := by fun_prop
    have h3 : Continuous width := by fun_prop
    have h4 : Continuous fun x : Set.Icc (0 : ℝ) 1 × Circle => turn x.1 (height x) := by
      unfold turn
      fun_prop
    fun_prop
  · intro u y z hyz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyz
    obtain ⟨n, hn⟩ := exp_eq_exp_iff.1 h1
    replace hn : height (u, y) = height (u, z) + n := by linarith
    obtain ⟨hu0, hu1⟩ := u.2
    have ha : 0 < (1 - (u : ℝ)) / 4 + u := by linarith
    have hb : 0 < (1 - (u : ℝ)) * (3 / 4) + u := by linarith
    obtain ⟨c, hc0⟩ : ∃ c, c = ((1 - (u : ℝ)) * (3 / 4) + u) * (1 - u + u * (1 / 2 + 1 / 16)) :=
      ⟨_, rfl⟩
    have hc1 : c < 1 := by nlinarith
    have hc2 : 1 / 2 < c := by nlinarith
    have hc : ∀ x : ℝ, 0 < (1 - (u : ℝ)) * √(1 + (8 / 3 * x) ^ 2) + u := fun x => by
      have h3 : 1 ≤ √(1 + (8 / 3 * x) ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg (8 / 3 * x)])
      nlinarith
    have h3 : ∀ z : Circle, |height (u, z)| < 1 := fun z => by
      rw [abs_mul, abs_of_pos hb]
      exact (mul_le_mul_of_nonneg_left (abs_stretch_mul_im_le hh u.2 z) hb.le).trans_lt (hc0 ▸ hc1)
    have h4 := abs_lt.1 (h3 y)
    have h5 := abs_lt.1 (h3 z)
    have h6 : n = 0 ∨ n = 1 ∨ n = -1 := by
      have h6 : (n : ℝ) < 2 := by linarith
      have h7 : (-2 : ℝ) < n := by linarith
      norm_cast at h6 h7
      omega
    replace h2 := add_left_cancel h2
    rcases h6 with rfl | h6
    · rw [Int.cast_zero, add_zero] at hn
      simp only [width, hn] at h2
      have h7 := Complex.ofReal_injective (mul_left_cancel₀ (Circle.exp _).coe_ne_zero h2)
      refine eq_of_stretch_eq hh u.2 (mul_left_cancel₀ ha.ne' (mul_left_cancel₀ (hc _).ne' h7))
        (mul_left_cancel₀ hb.ne' hn)
    · have h7 : sin (turn u (height (u, y)) - turn u (height (u, z))) ≠ 0 := by
        rcases h6 with rfl | rfl
        · rw [hn, Int.cast_one]
          exact (sin_pos_of_mem_Ioo (turn_add_one_sub u.2 _)).ne'
        · rw [← neg_sub, sin_neg, neg_ne_zero,
            show height (u, z) = height (u, y) + 1 by rw [hn]; simp]
          exact (sin_pos_of_mem_Ioo (turn_add_one_sub u.2 _)).ne'
      obtain ⟨h8, h9⟩ := eq_zero_of_exp_mul_eq h7 h2
      have h10 : ∀ z, width (u, z) = 0 → height (u, z) = c ∨ height (u, z) = -c := fun z hz => by
        have h10 := (mul_eq_zero_iff_left (stretch_pos hh u.2 z).ne').1
          ((mul_eq_zero_iff_left ha.ne').1 ((mul_eq_zero_iff_left (hc _).ne').1 hz))
        rcases eq_or_eq_neg_of_abs_eq (abs_stretch_mul_im_eq hh u.2 h10) with h | h
        · exact Or.inl (by simp only [height, h, hc0])
        · exact Or.inr (by simp only [height, h, hc0, mul_neg])
      exfalso
      rcases h10 y h8 with h | h <;> rcases h10 z h9 with h' | h' <;> rw [h, h'] at hn <;>
        rcases h6 with rfl | rfl <;> push_cast at hn <;> linarith
  · rw [whiteheadClasp_eq]
    have h1 : height (0, Circle.exp s) = 3 / 4 * (Circle.exp s : ℂ).im := by
      simp [height, stretch]
    have h2 : width (0, Circle.exp s) = √(1 + (8 / 3 * (3 / 4 * (Circle.exp s : ℂ).im)) ^ 2) *
        ((Circle.exp s : ℂ).re / 4) := by
      simp only [width, h1, Set.Icc.coe_zero, stretch]
      ring
    simp only [H, h1, h2, turn, Set.Icc.coe_zero]
    norm_num
  · obtain ⟨h1, h2⟩ := whiteheadMap_core b z
    have h3 : height (1, z) = (z : ℂ).im / shrink (1 / 2) (1 / 4) z := by
      simp only [height, Set.Icc.coe_one, stretch]
      ring
    have h4 : width (1, z) = (z : ℂ).re / shrink (1 / 2) (1 / 4) z := by
      simp only [width, Set.Icc.coe_one, stretch]
      ring
    rw [h1, h2]
    simp only [H, h3, h4, turn, Set.Icc.coe_one]
    norm_num

end Published3.BingWhitehead

end
