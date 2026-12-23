/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the indices of the
zeros of the combing.
-/
import Canon.Lemmas.Kuperberg.CliffordFrameDefs
import Canon.Lemmas.Kuperberg.FramedSaddleCircle

/-!
# Indices of the combing of the Clifford torus for the turned frame

Around the unit circles of three charts of the torus, with angle coordinates
`θ₀ + 2 arctan (κ v)`, the projection of the first frame vector turns `-1`, `-1` and `2` times.
-/

open scoped Real Topology
open Set Filter

namespace Kuperberg

/-! ### Angles of stretched vectors -/

/-- A positive multiple of a plane vector has the angles of the vector. -/
private theorem W3_isAngle_smul {x y a r : ℝ} (h : IsAngle x y a) (hr : 0 < r) :
    IsAngle (r * x) (r * y) a := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination r * h1, ?_⟩
  have e : r * x * Real.cos (2 * π * a) + r * y * Real.sin (2 * π * a) =
      r * (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) := by ring
  rw [e]
  exact mul_pos hr h2

/-- A positive combination of the squares of the coordinates of a nonzero plane vector is
positive. -/
private theorem W3_stretch_pos {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : 0 < x ^ 2 + y ^ 2) : 0 < p * x ^ 2 + q * y ^ 2 := by
  rcases eq_or_ne x 0 with hx | hx
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [hx] at h
      simp at h
    positivity
  · positivity

/-- Stretching the two coordinates of a plane vector by positive factors `p` and `q` adds to its
angles the argument of `(p x² + q y², (q - p) x y)`, a vector with positive first coordinate. -/
private theorem W3_isAngle_stretch {x y a p q : ℝ} (h : IsAngle x y a) (hp : 0 < p)
    (hq : 0 < q) :
    IsAngle (p * x) (q * y)
      (a + Complex.arg ⟨p * x ^ 2 + q * y ^ 2, (q - p) * x * y⟩ / (2 * π)) := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    rcases eq_or_ne x 0 with hx | hx
    · rcases eq_or_ne y 0 with hy | hy
      · have h2 := h.2
        rw [hx, hy] at h2
        simp at h2
      · positivity
    · positivity
  have hre : 0 < p * x ^ 2 + q * y ^ 2 := W3_stretch_pos hp hq hxy
  set z : ℂ := ⟨p * x ^ 2 + q * y ^ 2, (q - p) * x * y⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : z.re = 0 := by rw [h0]; rfl
    have h2 : z.re = p * x ^ 2 + q * y ^ 2 := rfl
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hc : ‖z‖ * Real.cos (Complex.arg z) = p * x ^ 2 + q * y ^ 2 :=
    Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin (Complex.arg z) = (q - p) * x * y := Complex.norm_mul_sin_arg z
  have h1 := W3_isAngle_smul (h.rotate (Complex.arg z)) (div_pos hn hxy)
  have e1 : ‖z‖ / (x ^ 2 + y ^ 2) *
      (x * Real.cos (Complex.arg z) - y * Real.sin (Complex.arg z)) = p * x := by
    field_simp
    linear_combination x * hc - y * hs
  have e2 : ‖z‖ / (x ^ 2 + y ^ 2) *
      (x * Real.sin (Complex.arg z) + y * Real.cos (Complex.arg z)) = q * y := by
    field_simp
    linear_combination x * hs + y * hc
  rw [e1, e2] at h1
  exact h1

/-! ### The functions of the chart -/

/-- The number `1 - |w|²` at the point of the torus whose chart coordinates are `(c, s)`. -/
private noncomputable def W3m (c s : ℝ) : ℝ :=
  1 - cliffRe (cliffCos 0 (-1) (2 / 3) c) (cliffSin 0 (-1) (2 / 3) c)
        (cliffCos 0 1 (2 / 3) s) (cliffSin 0 1 (2 / 3) s) ^ 2 -
    cliffIm (cliffCos 0 (-1) (2 / 3) c) (cliffSin 0 (-1) (2 / 3) c)
        (cliffCos 0 1 (2 / 3) s) (cliffSin 0 1 (2 / 3) s) ^ 2

/-- The number `2 Im w` at the point of the torus whose chart coordinates are `(c, s)`. -/
private noncomputable def W3n (c s : ℝ) : ℝ :=
  2 * cliffIm (cliffCos 0 (-1) (2 / 3) c) (cliffSin 0 (-1) (2 / 3) c)
        (cliffCos 0 1 (2 / 3) s) (cliffSin 0 1 (2 / 3) s)

/-- The number `1 - |w|²` as a quotient of polynomials in the chart coordinates. -/
private theorem W3m_eq (c s : ℝ) :
    W3m c s =
      (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2 -
          (2 / 3 * c + 2 / 3 * s) ^ 2 *
            ((11 + 4 / 9 * c * s) ^ 2 + 25 * (2 / 3 * c - 2 / 3 * s) ^ 2)) /
        (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2) := by
  have h1 : (1 + (2 / 3 : ℝ) ^ 2 * c ^ 2) ≠ 0 := by positivity
  have h2 : (1 + (2 / 3 : ℝ) ^ 2 * s ^ 2) ≠ 0 := by positivity
  have h3 : (1 + 4 / 9 * c ^ 2 : ℝ) ≠ 0 := by positivity
  have h4 : (1 + 4 / 9 * s ^ 2 : ℝ) ≠ 0 := by positivity
  unfold W3m cliffRe cliffIm cliffCos cliffSin
  field_simp
  ring

/-- The number `2 Im w` as a quotient of polynomials in the chart coordinates. -/
private theorem W3n_eq (c s : ℝ) :
    W3n c s =
      60 * (4 / 9 * c ^ 2 - 4 / 9 * s ^ 2) * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) /
        (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2) := by
  have h1 : (1 + (2 / 3 : ℝ) ^ 2 * c ^ 2) ≠ 0 := by positivity
  have h2 : (1 + (2 / 3 : ℝ) ^ 2 * s ^ 2) ≠ 0 := by positivity
  have h3 : (1 + 4 / 9 * c ^ 2 : ℝ) ≠ 0 := by positivity
  have h4 : (1 + 4 / 9 * s ^ 2 : ℝ) ≠ 0 := by positivity
  unfold W3n cliffIm cliffSin
  field_simp
  ring

/-- The polynomial inequality behind the index: on the unit circle `c² + s² = 1` the numerator
of the first coordinate of the vector `(1 - |w|², 2 Im w)`, turned back by twice the angle of
`(c, s)` and a quarter turn, is a polynomial in `2 s c` that is positive on `[-1, 1]`. -/
private theorem W3_poly_pos (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    0 < (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2 -
          (2 / 3 * c + 2 / 3 * s) ^ 2 *
            ((11 + 4 / 9 * c * s) ^ 2 + 25 * (2 / 3 * c - 2 / 3 * s) ^ 2)) * (-(2 * s * c)) +
        60 * (4 / 9 * c ^ 2 - 4 / 9 * s ^ 2) * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) *
          (c ^ 2 - s ^ 2) := by
  have hu : |2 * s * c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (c - s), sq_nonneg (c + s)]
  have hpow : ∀ n : ℕ, (2 * s * c) ^ n ≤ 1 := fun n =>
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hu)
  have e : (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2 -
          (2 / 3 * c + 2 / 3 * s) ^ 2 *
            ((11 + 4 / 9 * c * s) ^ 2 + 25 * (2 / 3 * c - 2 / 3 * s) ^ 2)) * (-(2 * s * c)) +
        60 * (4 / 9 * c ^ 2 - 4 / 9 * s ^ 2) * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) *
          (c ^ 2 - s ^ 2) =
      1040 / 27 - 1328 / 81 * (2 * s * c) + 4556 / 243 * (2 * s * c) ^ 2 -
        5744 / 729 * (2 * s * c) ^ 3 - 944 / 729 * (2 * s * c) ^ 4 -
        64 / 729 * (2 * s * c) ^ 5 := by
    linear_combination (1280 / 243 * c ^ 4 * s ^ 2 + (-9088 / 729) * c ^ 3 * s ^ 3 +
      1280 / 243 * c ^ 2 * s ^ 4 + 320 / 27 * c ^ 4 + (-352 / 81) * c ^ 3 * s +
      (-2368 / 243) * c ^ 2 * s ^ 2 + (-352 / 81) * c * s ^ 3 + 320 / 27 * s ^ 4 +
      1040 / 27 * c ^ 2 + 3176 / 81 * c * s + 1040 / 27 * s ^ 2 + 1040 / 27) * h
  rw [e]
  have h1 : 2 * s * c ≤ 1 := (abs_le.1 hu).2
  have h2 : 0 ≤ (2 * s * c) ^ 2 := sq_nonneg _
  have h3 := hpow 3
  have h4 := hpow 4
  have h5 := hpow 5
  generalize 2 * s * c = u at *
  linarith

/-- On the unit circle of the chart the vector `(1 - |w|², 2 Im w)`, turned back by twice the
angle of the point and a quarter turn, has a positive first coordinate. -/
private theorem W3_turned_pos (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    0 < W3m c s * (-(2 * s * c)) + W3n c s * (c ^ 2 - s ^ 2) := by
  have hD : (0 : ℝ) < 36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2 := by positivity
  have e : W3m c s * (-(2 * s * c)) + W3n c s * (c ^ 2 - s ^ 2) =
      ((36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2 -
          (2 / 3 * c + 2 / 3 * s) ^ 2 *
            ((11 + 4 / 9 * c * s) ^ 2 + 25 * (2 / 3 * c - 2 / 3 * s) ^ 2)) * (-(2 * s * c)) +
        60 * (4 / 9 * c ^ 2 - 4 / 9 * s ^ 2) * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) *
          (c ^ 2 - s ^ 2)) /
        (36 * ((1 + 4 / 9 * c ^ 2) * (1 + 4 / 9 * s ^ 2)) ^ 2) := by
    rw [W3m_eq, W3n_eq]
    ring
  rw [e]
  exact div_pos (W3_poly_pos c s h) hD

/-! ### The angle -/

/-- The vector `(1 - |w|², 2 Im w)` at the point of parameter `σ` of the unit circle of the
chart, turned back by the angle `2 σ + π / 2`. -/
private noncomputable def W3Z (σ : ℝ) : ℂ :=
  ⟨W3m (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ)) +
      W3n (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2),
    -(W3m (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2)) +
      W3n (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ))⟩

/-- The vector whose argument is the turn between `(1 - |w|² + 2 Im w, -(1 - |w|²) + 2 Im w)`
and the same vector with its coordinates divided by `1 + (4 / 9) cos² σ` and
`1 + (4 / 9) sin² σ`. -/
private noncomputable def W3S (σ : ℝ) : ℂ :=
  ⟨(1 + (2 / 3) ^ 2 * Real.cos σ ^ 2)⁻¹ *
        (W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) ^ 2 +
      (1 + (2 / 3) ^ 2 * Real.sin σ ^ 2)⁻¹ *
        (-W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) ^ 2,
    ((1 + (2 / 3) ^ 2 * Real.sin σ ^ 2)⁻¹ - (1 + (2 / 3) ^ 2 * Real.cos σ ^ 2)⁻¹) *
        (W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) *
      (-W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ))⟩

/-- The angle of the projection of the first frame vector at the point of parameter `σ`. -/
private noncomputable def W3a (σ : ℝ) : ℝ :=
  Complex.arg (W3Z σ) / (2 * π) + (2 * σ + π / 2) / (2 * π) + -(π / 4) / (2 * π) +
    Complex.arg (W3S σ) / (2 * π)

/-- The first coordinate of the turned vector is positive. -/
private theorem W3Z_re_pos (σ : ℝ) : 0 < (W3Z σ).re :=
  W3_turned_pos (Real.cos σ) (Real.sin σ) (Real.cos_sq_add_sin_sq σ)

/-- The first coordinate of the vector of the stretch is positive. -/
private theorem W3S_re_pos (σ : ℝ) : 0 < (W3S σ).re := by
  have hX := W3Z_re_pos σ
  have hp : (0 : ℝ) < (1 + (2 / 3) ^ 2 * Real.cos σ ^ 2)⁻¹ := by positivity
  have hq : (0 : ℝ) < (1 + (2 / 3) ^ 2 * Real.sin σ ^ 2)⁻¹ := by positivity
  refine W3_stretch_pos hp hq ?_
  change 0 < W3m (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ)) +
      W3n (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2) at hX
  generalize W3m (Real.cos σ) (Real.sin σ) = m at hX ⊢
  generalize W3n (Real.cos σ) (Real.sin σ) = n at hX ⊢
  by_contra hneg
  have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
  have hn : n = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
  rw [hm, hn] at hX
  simp at hX

/-- A pair of continuous real functions is a continuous complex function. -/
private theorem W3_continuous_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun σ : ℝ => (⟨f σ, g σ⟩ : ℂ) := by
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The number `1 - |w|²` depends continuously on the parameter of the circle. -/
private theorem W3m_continuous : Continuous fun σ : ℝ => W3m (Real.cos σ) (Real.sin σ) := by
  have e : (fun σ : ℝ => W3m (Real.cos σ) (Real.sin σ)) = fun σ : ℝ =>
      (36 * ((1 + 4 / 9 * Real.cos σ ^ 2) * (1 + 4 / 9 * Real.sin σ ^ 2)) ^ 2 -
          (2 / 3 * Real.cos σ + 2 / 3 * Real.sin σ) ^ 2 *
            ((11 + 4 / 9 * Real.cos σ * Real.sin σ) ^ 2 +
              25 * (2 / 3 * Real.cos σ - 2 / 3 * Real.sin σ) ^ 2)) /
        (36 * ((1 + 4 / 9 * Real.cos σ ^ 2) * (1 + 4 / 9 * Real.sin σ ^ 2)) ^ 2) :=
    funext fun σ => W3m_eq _ _
  rw [e]
  exact Continuous.div (by fun_prop) (by fun_prop) fun σ => by positivity

/-- The number `2 Im w` depends continuously on the parameter of the circle. -/
private theorem W3n_continuous : Continuous fun σ : ℝ => W3n (Real.cos σ) (Real.sin σ) := by
  have e : (fun σ : ℝ => W3n (Real.cos σ) (Real.sin σ)) = fun σ : ℝ =>
      60 * (4 / 9 * Real.cos σ ^ 2 - 4 / 9 * Real.sin σ ^ 2) *
          ((1 + 4 / 9 * Real.cos σ ^ 2) * (1 + 4 / 9 * Real.sin σ ^ 2)) /
        (36 * ((1 + 4 / 9 * Real.cos σ ^ 2) * (1 + 4 / 9 * Real.sin σ ^ 2)) ^ 2) :=
    funext fun σ => W3n_eq _ _
  rw [e]
  exact Continuous.div (by fun_prop) (by fun_prop) fun σ => by positivity

/-- The angle depends continuously on the parameter of the circle. -/
private theorem W3a_continuous : Continuous W3a := by
  have hm := W3m_continuous
  have hn := W3n_continuous
  have hZ : Continuous W3Z :=
    W3_continuous_mk ((hm.mul (by fun_prop)).add (hn.mul (by fun_prop)))
      ((hm.mul (by fun_prop)).neg.add (hn.mul (by fun_prop)))
  have hp : Continuous fun σ : ℝ => (1 + (2 / 3 : ℝ) ^ 2 * Real.cos σ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun σ => by positivity
  have hq : Continuous fun σ : ℝ => (1 + (2 / 3 : ℝ) ^ 2 * Real.sin σ ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun σ => by positivity
  have hS : Continuous W3S :=
    W3_continuous_mk ((hp.mul ((hm.add hn).pow 2)).add (hq.mul ((hm.neg.add hn).pow 2)))
      (((hq.sub hp).mul (hm.add hn)).mul (hm.neg.add hn))
  have hZa : Continuous fun σ : ℝ => Complex.arg (W3Z σ) :=
    continuous_iff_continuousAt.2 fun σ =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (W3Z_re_pos σ)))).comp
        hZ.continuousAt
  have hSa : Continuous fun σ : ℝ => Complex.arg (W3S σ) :=
    continuous_iff_continuousAt.2 fun σ =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (W3S_re_pos σ)))).comp
        hS.continuousAt
  unfold W3a
  fun_prop

/-- One turn of the circle adds two full turns to the angle. -/
private theorem W3a_add_two_pi (σ : ℝ) : W3a (σ + 2 * π) = W3a σ + 2 := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hZ : W3Z (σ + 2 * π) = W3Z σ := by
    simp only [W3Z, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hS : W3S (σ + 2 * π) = W3S σ := by
    simp only [W3S, Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold W3a
  rw [hZ, hS]
  field_simp
  ring

/-- Around the unit circle of the chart centred at `(0, -1, 0, 1) / √2`, which holds the two
other zeros, the combing has index `2`. -/
theorem exists_cliffordWinding_two :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + ((2 : ℤ) : ℝ)) ∧
      ∀ s : ℝ,
        IsAngle
          (cliffXA (cliffCos 0 (-1) (2 / 3) (Real.cos s)) (cliffSin 0 (-1) (2 / 3) (Real.cos s))
              (cliffCos 0 1 (2 / 3) (Real.sin s)) (cliffSin 0 1 (2 / 3) (Real.sin s)) /
            (1 + (2 / 3) ^ 2 * Real.cos s ^ 2))
          (cliffXB (cliffCos 0 (-1) (2 / 3) (Real.cos s)) (cliffSin 0 (-1) (2 / 3) (Real.cos s))
              (cliffCos 0 1 (2 / 3) (Real.sin s)) (cliffSin 0 1 (2 / 3) (Real.sin s)) /
            (1 + (2 / 3) ^ 2 * Real.sin s ^ 2))
          (a s) := by
  refine ⟨W3a, W3a_continuous, fun σ => ?_, fun σ => ?_⟩
  · rw [W3a_add_two_pi]
    norm_num
  have hcs : Real.cos σ ^ 2 + Real.sin σ ^ 2 = 1 := Real.cos_sq_add_sin_sq σ
  have hcβ : Real.cos (2 * σ + π / 2) = -(2 * Real.sin σ * Real.cos σ) := by
    rw [Real.cos_add_pi_div_two, Real.sin_two_mul]
  have hsβ : Real.sin (2 * σ + π / 2) = Real.cos σ ^ 2 - Real.sin σ ^ 2 := by
    rw [Real.sin_add_pi_div_two, Real.cos_two_mul']
  have hc4 : Real.cos (-(π / 4)) = √2 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_four]
  have hs4 : Real.sin (-(π / 4)) = -(√2 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_four]
  have h22 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : (0 : ℝ) < (1 + (2 / 3) ^ 2 * Real.cos σ ^ 2)⁻¹ := by positivity
  have hq : (0 : ℝ) < (1 + (2 / 3) ^ 2 * Real.sin σ ^ 2)⁻¹ := by positivity
  -- the turned vector has its argument as an angle
  have hA1 : IsAngle (W3Z σ).re (W3Z σ).im (Complex.arg (W3Z σ) / (2 * π)) :=
    isAngle_arg (Or.inl (W3Z_re_pos σ).ne')
  -- turning it forward gives `(1 - |w|², 2 Im w)`
  have hA2 := hA1.rotate (2 * σ + π / 2)
  rw [hcβ, hsβ] at hA2
  have e1 : (W3Z σ).re * -(2 * Real.sin σ * Real.cos σ) -
      (W3Z σ).im * (Real.cos σ ^ 2 - Real.sin σ ^ 2) = W3m (Real.cos σ) (Real.sin σ) := by
    change (W3m (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ)) +
        W3n (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2)) *
          -(2 * Real.sin σ * Real.cos σ) -
        (-(W3m (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2)) +
          W3n (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ))) *
          (Real.cos σ ^ 2 - Real.sin σ ^ 2) = W3m (Real.cos σ) (Real.sin σ)
    linear_combination (W3m (Real.cos σ) (Real.sin σ) *
      (Real.cos σ ^ 2 + Real.sin σ ^ 2 + 1)) * hcs
  have e2 : (W3Z σ).re * (Real.cos σ ^ 2 - Real.sin σ ^ 2) +
      (W3Z σ).im * -(2 * Real.sin σ * Real.cos σ) = W3n (Real.cos σ) (Real.sin σ) := by
    change (W3m (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ)) +
        W3n (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2)) *
          (Real.cos σ ^ 2 - Real.sin σ ^ 2) +
        (-(W3m (Real.cos σ) (Real.sin σ) * (Real.cos σ ^ 2 - Real.sin σ ^ 2)) +
          W3n (Real.cos σ) (Real.sin σ) * (-(2 * Real.sin σ * Real.cos σ))) *
          -(2 * Real.sin σ * Real.cos σ) = W3n (Real.cos σ) (Real.sin σ)
    linear_combination (W3n (Real.cos σ) (Real.sin σ) *
      (Real.cos σ ^ 2 + Real.sin σ ^ 2 + 1)) * hcs
  rw [e1, e2] at hA2
  -- an eighth of a turn backwards and the factor `√2` give the pair of the statement
  have hA3 := W3_isAngle_smul (hA2.rotate (-(π / 4)))
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  rw [hc4, hs4] at hA3
  have e3 : √2 * (W3m (Real.cos σ) (Real.sin σ) * (√2 / 2) -
      W3n (Real.cos σ) (Real.sin σ) * -(√2 / 2)) =
      W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ) := by
    linear_combination
      ((W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) / 2) * h22
  have e4 : √2 * (W3m (Real.cos σ) (Real.sin σ) * -(√2 / 2) +
      W3n (Real.cos σ) (Real.sin σ) * (√2 / 2)) =
      -W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ) := by
    linear_combination
      ((-W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) / 2) * h22
  rw [e3, e4] at hA3
  -- the two coordinates are divided by the two positive numbers
  have hA4 := W3_isAngle_stretch hA3 hp hq
  have e5 : cliffXA (cliffCos 0 (-1) (2 / 3) (Real.cos σ)) (cliffSin 0 (-1) (2 / 3) (Real.cos σ))
        (cliffCos 0 1 (2 / 3) (Real.sin σ)) (cliffSin 0 1 (2 / 3) (Real.sin σ)) /
      (1 + (2 / 3) ^ 2 * Real.cos σ ^ 2) = (1 + (2 / 3) ^ 2 * Real.cos σ ^ 2)⁻¹ *
      (W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) := div_eq_inv_mul _ _
  have e6 : cliffXB (cliffCos 0 (-1) (2 / 3) (Real.cos σ)) (cliffSin 0 (-1) (2 / 3) (Real.cos σ))
        (cliffCos 0 1 (2 / 3) (Real.sin σ)) (cliffSin 0 1 (2 / 3) (Real.sin σ)) /
      (1 + (2 / 3) ^ 2 * Real.sin σ ^ 2) = (1 + (2 / 3) ^ 2 * Real.sin σ ^ 2)⁻¹ *
      (-W3m (Real.cos σ) (Real.sin σ) + W3n (Real.cos σ) (Real.sin σ)) := div_eq_inv_mul _ _
  rw [e5, e6]
  exact hA4

end Kuperberg
