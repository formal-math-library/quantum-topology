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

/-! ### Angles of products and of rescaled vectors -/

/-- The product of two plane vectors, as complex numbers, has the sum of their angles as an
angle. -/
private theorem IsAngle.mul {x₁ y₁ a₁ x₂ y₂ a₂ : ℝ} (h₁ : IsAngle x₁ y₁ a₁)
    (h₂ : IsAngle x₂ y₂ a₂) :
    IsAngle (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) (a₁ + a₂) := by
  obtain ⟨p₁, q₁⟩ := h₁
  obtain ⟨p₂, q₂⟩ := h₂
  have e : 2 * π * (a₁ + a₂) = 2 * π * a₁ + 2 * π * a₂ := by ring
  unfold IsAngle
  rw [e, Real.sin_add, Real.cos_add]
  generalize Real.cos (2 * π * a₁) = C₁ at p₁ q₁ ⊢
  generalize Real.sin (2 * π * a₁) = S₁ at p₁ q₁ ⊢
  generalize Real.cos (2 * π * a₂) = C₂ at p₂ q₂ ⊢
  generalize Real.sin (2 * π * a₂) = S₂ at p₂ q₂ ⊢
  constructor
  · linear_combination (x₂ * C₂ + y₂ * S₂) * p₁ + (x₁ * C₁ + y₁ * S₁) * p₂
  · have e2 : (x₁ * x₂ - y₁ * y₂) * (C₁ * C₂ - S₁ * S₂) +
        (x₁ * y₂ + y₁ * x₂) * (S₁ * C₂ + C₁ * S₂) =
        (x₁ * C₁ + y₁ * S₁) * (x₂ * C₂ + y₂ * S₂) := by
      linear_combination (-(x₂ * S₂ - y₂ * C₂)) * p₁
    rw [e2]
    exact mul_pos q₁ q₂

/-- A plane vector has the angles of its positive multiples. -/
private theorem IsAngle.of_mul_pos {x y a t : ℝ} (ht : 0 < t) (h : IsAngle (t * x) (t * y) a) :
    IsAngle x y a := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · exact mul_left_cancel₀ ht.ne' (by linear_combination h1)
  · have e : t * x * Real.cos (2 * π * a) + t * y * Real.sin (2 * π * a) =
        t * (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) := by ring
    rw [e] at h2
    exact (mul_pos_iff_of_pos_left ht).1 h2

/-- A plane vector with an angle is not zero: the sum of the squares of its coordinates, divided
by positive numbers, is positive. -/
private theorem IsAngle.sq_div_add_sq_div_pos {x y a p q : ℝ} (h : IsAngle x y a) (hp : 0 < p)
    (hq : 0 < q) : 0 < x ^ 2 / p + y ^ 2 / q := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h2 := h.2
    rw [hcon.1, hcon.2] at h2
    simp at h2
  rcases hxy with hx | hy
  · have h1 : 0 < x ^ 2 / p := by positivity
    have h2 : 0 ≤ y ^ 2 / q := by positivity
    linarith
  · have h1 : 0 ≤ x ^ 2 / p := by positivity
    have h2 : 0 < y ^ 2 / q := by positivity
    linarith

/-- Dividing the coordinates of a plane vector by positive numbers adds to its angles the
argument of a complex number with positive real part. -/
private theorem IsAngle.div_div {x y a p q : ℝ} (h : IsAngle x y a) (hp : 0 < p) (hq : 0 < q) :
    IsAngle (x / p) (y / q)
      (a + Complex.arg ⟨x ^ 2 / p + y ^ 2 / q, (1 / q - 1 / p) * x * y⟩ / (2 * π)) := by
  have hE : 0 < x ^ 2 / p + y ^ 2 / q := h.sq_div_add_sq_div_pos hp hq
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    have := h.sq_div_add_sq_div_pos one_pos one_pos
    simpa using this
  refine IsAngle.of_mul_pos hxy ?_
  convert h.mul (isAngle_arg (y := (1 / q - 1 / p) * x * y) (Or.inl hE.ne')) using 1 <;>
    field_simp <;> ring

/-- The vector `(1, -1)` has the angle `-1 / 8`. -/
private theorem isAngle_one_neg_one : IsAngle 1 (-1) (-1 / 8) := by
  have e : 2 * π * (-1 / 8) = -(π / 4) := by ring
  have h2 : 0 < √2 := by positivity
  unfold IsAngle
  rw [e, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor
  · ring
  · linarith

/-- The argument of a continuous path in the right half plane is continuous. -/
private theorem continuous_arg_of_re_pos {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ s, 0 < x s) : Continuous fun s => Complex.arg ⟨x s, y s⟩ := by
  have hc : Continuous fun s => (⟨x s, y s⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (h s)))).comp hc.continuousAt

/-! ### A winding criterion -/

/-- Let `w = U + V i` be a closed path such that `1 + w` and `(1 - conj w) e^(-i (s - π / 4))`
stay in the right half plane. Then the vector with the coordinates `1 - |w|² + 2 Im w` and
`-(1 - |w|²) + 2 Im w`, divided by positive periodic functions, turns `-1` times. -/
private theorem exists_isAngle_of_re_pos {U V P Q : ℝ → ℝ} (hU : Continuous U)
    (hV : Continuous V) (hP : Continuous P) (hQ : Continuous Q)
    (hU' : ∀ s, U (s + 2 * π) = U s) (hV' : ∀ s, V (s + 2 * π) = V s)
    (hP' : ∀ s, P (s + 2 * π) = P s) (hQ' : ∀ s, Q (s + 2 * π) = Q s)
    (hP0 : ∀ s, 0 < P s) (hQ0 : ∀ s, 0 < Q s) (h1 : ∀ s, 0 < 1 + U s)
    (hg : ∀ s, 0 < (1 - U s) * Real.cos (s - π / 4) - V s * Real.sin (s - π / 4)) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + ((-1 : ℤ) : ℝ)) ∧
      ∀ s, IsAngle ((1 - U s ^ 2 - V s ^ 2 + 2 * V s) / P s)
        ((-(1 - U s ^ 2 - V s ^ 2) + 2 * V s) / Q s) (a s) := by
  -- the angle of the vector before the division
  have hz : ∀ s, IsAngle (1 - U s ^ 2 - V s ^ 2 + 2 * V s) (-(1 - U s ^ 2 - V s ^ 2) + 2 * V s)
      (-1 / 8 + Complex.arg ⟨1 + U s, V s⟩ / (2 * π) -
        (Complex.arg ⟨(1 - U s) * Real.cos (s - π / 4) - V s * Real.sin (s - π / 4),
          -(V s * Real.cos (s - π / 4)) - (1 - U s) * Real.sin (s - π / 4)⟩ / (2 * π) +
          (s - π / 4) / (2 * π))) := by
    intro s
    have hb : IsAngle (1 + U s) (V s) (Complex.arg ⟨1 + U s, V s⟩ / (2 * π)) :=
      isAngle_arg (Or.inl (h1 s).ne')
    have hm : IsAngle (1 - U s) (-V s)
        (Complex.arg ⟨(1 - U s) * Real.cos (s - π / 4) - V s * Real.sin (s - π / 4),
          -(V s * Real.cos (s - π / 4)) - (1 - U s) * Real.sin (s - π / 4)⟩ / (2 * π) +
          (s - π / 4) / (2 * π)) := by
      convert (isAngle_arg (y := -(V s * Real.cos (s - π / 4)) -
        (1 - U s) * Real.sin (s - π / 4)) (Or.inl (hg s).ne')).rotate (s - π / 4) using 1
      · linear_combination (-(1 - U s)) * Real.sin_sq_add_cos_sq (s - π / 4)
      · linear_combination (V s) * Real.sin_sq_add_cos_sq (s - π / 4)
    have hm' := hm.neg_right
    rw [neg_neg] at hm'
    convert (hb.mul hm').mul isAngle_one_neg_one using 1 <;> ring
  refine ⟨fun s => -1 / 8 + Complex.arg ⟨1 + U s, V s⟩ / (2 * π) -
      (Complex.arg ⟨(1 - U s) * Real.cos (s - π / 4) - V s * Real.sin (s - π / 4),
        -(V s * Real.cos (s - π / 4)) - (1 - U s) * Real.sin (s - π / 4)⟩ / (2 * π) +
        (s - π / 4) / (2 * π)) +
      Complex.arg ⟨(1 - U s ^ 2 - V s ^ 2 + 2 * V s) ^ 2 / P s +
        (-(1 - U s ^ 2 - V s ^ 2) + 2 * V s) ^ 2 / Q s,
        (1 / Q s - 1 / P s) * (1 - U s ^ 2 - V s ^ 2 + 2 * V s) *
          (-(1 - U s ^ 2 - V s ^ 2) + 2 * V s)⟩ / (2 * π), ?_, ?_,
    fun s => (hz s).div_div (hP0 s) (hQ0 s)⟩
  · have hb : Continuous fun s => Complex.arg ⟨1 + U s, V s⟩ :=
      continuous_arg_of_re_pos (by fun_prop) hV h1
    have hc : Continuous fun s : ℝ =>
        Complex.arg ⟨(1 - U s) * Real.cos (s - π / 4) - V s * Real.sin (s - π / 4),
          -(V s * Real.cos (s - π / 4)) - (1 - U s) * Real.sin (s - π / 4)⟩ :=
      continuous_arg_of_re_pos (by fun_prop) (by fun_prop) hg
    have he : Continuous fun s : ℝ =>
        Complex.arg ⟨(1 - U s ^ 2 - V s ^ 2 + 2 * V s) ^ 2 / P s +
          (-(1 - U s ^ 2 - V s ^ 2) + 2 * V s) ^ 2 / Q s,
          (1 / Q s - 1 / P s) * (1 - U s ^ 2 - V s ^ 2 + 2 * V s) *
            (-(1 - U s ^ 2 - V s ^ 2) + 2 * V s)⟩ := by
      have hP1 : ∀ s, P s ≠ 0 := fun s => (hP0 s).ne'
      have hQ1 : ∀ s, Q s ≠ 0 := fun s => (hQ0 s).ne'
      exact continuous_arg_of_re_pos (by fun_prop (disch := assumption))
        (by fun_prop (disch := assumption))
        fun s => (hz s).sq_div_add_sq_div_pos (hP0 s) (hQ0 s)
    exact ((continuous_const.add (hb.div_const _)).sub ((hc.div_const _).add
      ((continuous_id.sub continuous_const).div_const _))).add (he.div_const _)
  · intro s
    have e : s + 2 * π - π / 4 = s - π / 4 + 2 * π := by ring
    simp only [hU', hV', hP', hQ', e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    field_simp
    ring

/-! ### The lower circle -/

/-- Bounds for the product and the sum of the coordinates of a point of the unit circle. -/
private theorem mul_le_and_add_le_of_sq_add_sq {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) :
    c * σ ≤ 1 / 2 ∧ -1 / 2 ≤ c * σ ∧ c + σ ≤ 3 / 2 ∧ -3 / 2 ≤ c + σ := by
  refine ⟨by nlinarith [sq_nonneg (c - σ)], by nlinarith [sq_nonneg (c + σ)], ?_, ?_⟩
  · nlinarith [sq_nonneg (c - σ), sq_nonneg (c + σ - 3 / 2)]
  · nlinarith [sq_nonneg (c - σ), sq_nonneg (c + σ + 3 / 2)]

/-- On the unit circle of the chart at the base point of the lower circle, `1 + w` has positive
real part. -/
private theorem cliffLower_one_add_re_pos {c σ : ℝ} (h : c ^ 2 + σ ^ 2 = 1) :
    0 < 1 + cliffRe (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
      (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ) := by
  have hc : (1 + (1 / 2) ^ 2 * c ^ 2 : ℝ) ≠ 0 := by positivity
  have hσ : (1 + (1 / 2) ^ 2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hD : (0 : ℝ) < (1 + (1 / 2) ^ 2 * c ^ 2) * (1 + (1 / 2) ^ 2 * σ ^ 2) := by positivity
  have e : (1 + cliffRe (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
      (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ)) *
      ((1 + (1 / 2) ^ 2 * c ^ 2) * (1 + (1 / 2) ^ 2 * σ ^ 2)) =
      2 + c ^ 2 / 4 + σ ^ 2 / 4 - 5 / 12 * (1 - c * σ / 4) * (c + σ) := by
    unfold cliffRe cliffCos cliffSin
    field_simp
    ring
  obtain ⟨h1, h2, h3, h4⟩ := mul_le_and_add_le_of_sq_add_sq h
  refine (mul_pos_iff_of_pos_right hD).1 ?_
  rw [e]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c * σ / 4)
    (by linarith : (0 : ℝ) ≤ 3 / 2 - (c + σ))]

/-- On the unit circle of the chart at the base point of the lower circle, `1 - conj w` turned
back by an eighth of a turn less than the angle of the point has positive real part; here
`r = √2 / 2`. -/
private theorem cliffLower_turned_re_pos {c σ r : ℝ} (h : c ^ 2 + σ ^ 2 = 1) (hr : 0 < r) :
    0 < (1 - cliffRe (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
        (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ)) * (c * r + σ * r) -
      cliffIm (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
        (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ) * (σ * r - c * r) := by
  have hc : (1 + (1 / 2) ^ 2 * c ^ 2 : ℝ) ≠ 0 := by positivity
  have hσ : (1 + (1 / 2) ^ 2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hD : (0 : ℝ) < (1 + (1 / 2) ^ 2 * c ^ 2) * (1 + (1 / 2) ^ 2 * σ ^ 2) := by positivity
  have e : ((1 - cliffRe (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
        (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ)) * (c * r + σ * r) -
      cliffIm (cliffCos 1 0 (1 / 2) c) (cliffSin 1 0 (1 / 2) c)
        (cliffCos (-1) 0 (1 / 2) σ) (cliffSin (-1) 0 (1 / 2) σ) * (σ * r - c * r)) *
      ((1 + (1 / 2) ^ 2 * c ^ 2) * (1 + (1 / 2) ^ 2 * σ ^ 2)) =
      r * ((c ^ 2 / 4 + σ ^ 2 / 4 + c ^ 2 * σ ^ 2 / 8) * (c + σ) +
        5 / 6 * (1 - c * σ / 4) * (c ^ 2 + σ ^ 2)) := by
    unfold cliffRe cliffIm cliffCos cliffSin
    field_simp
    ring
  have e' : (c ^ 2 / 4 + σ ^ 2 / 4 + c ^ 2 * σ ^ 2 / 8) * (c + σ) +
      5 / 6 * (1 - c * σ / 4) * (c ^ 2 + σ ^ 2) =
      (1 / 4 + (c * σ) ^ 2 / 8) * (c + σ) + 5 / 6 * (1 - c * σ / 4) := by
    linear_combination ((c + σ) / 4 + 5 / 6 * (1 - c * σ / 4)) * h
  obtain ⟨h1, h2, h3, h4⟩ := mul_le_and_add_le_of_sq_add_sq h
  have hq : (c * σ) ^ 2 ≤ 1 / 4 := by nlinarith
  refine (mul_pos_iff_of_pos_right hD).1 ?_
  rw [e, e']
  refine mul_pos hr ?_
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4 + (c * σ) ^ 2 / 8)
    (by linarith : (0 : ℝ) ≤ c + σ + 3 / 2)]

/-- Around the base point `(1, 0, -1, 0) / √2` of the lower circle the combing has index `-1`. -/
theorem exists_cliffordWinding_lower :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + ((-1 : ℤ) : ℝ)) ∧
      ∀ s : ℝ,
        IsAngle
          (cliffXA (cliffCos 1 0 (1 / 2) (Real.cos s)) (cliffSin 1 0 (1 / 2) (Real.cos s))
              (cliffCos (-1) 0 (1 / 2) (Real.sin s)) (cliffSin (-1) 0 (1 / 2) (Real.sin s)) /
            (1 + (1 / 2) ^ 2 * Real.cos s ^ 2))
          (cliffXB (cliffCos 1 0 (1 / 2) (Real.cos s)) (cliffSin 1 0 (1 / 2) (Real.cos s))
              (cliffCos (-1) 0 (1 / 2) (Real.sin s)) (cliffSin (-1) 0 (1 / 2) (Real.sin s)) /
            (1 + (1 / 2) ^ 2 * Real.sin s ^ 2))
          (a s) := by
  have hU : Continuous fun s : ℝ =>
      cliffRe (cliffCos 1 0 (1 / 2) (Real.cos s)) (cliffSin 1 0 (1 / 2) (Real.cos s))
        (cliffCos (-1) 0 (1 / 2) (Real.sin s)) (cliffSin (-1) 0 (1 / 2) (Real.sin s)) := by
    unfold cliffRe cliffCos cliffSin
    fun_prop (disch := intro; positivity)
  have hV : Continuous fun s : ℝ =>
      cliffIm (cliffCos 1 0 (1 / 2) (Real.cos s)) (cliffSin 1 0 (1 / 2) (Real.cos s))
        (cliffCos (-1) 0 (1 / 2) (Real.sin s)) (cliffSin (-1) 0 (1 / 2) (Real.sin s)) := by
    unfold cliffIm cliffSin
    fun_prop (disch := intro; positivity)
  refine exists_isAngle_of_re_pos hU hV (P := fun s => 1 + (1 / 2) ^ 2 * Real.cos s ^ 2)
    (Q := fun s => 1 + (1 / 2) ^ 2 * Real.sin s ^ 2) (by fun_prop) (by fun_prop)
    (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun s => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun s => by simp only [Real.cos_add_two_pi])
    (fun s => by simp only [Real.sin_add_two_pi])
    (fun s => by positivity) (fun s => by positivity)
    (fun s => cliffLower_one_add_re_pos (Real.cos_sq_add_sin_sq s)) fun s => ?_
  rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact cliffLower_turned_re_pos (Real.cos_sq_add_sin_sq s) (by positivity)

end Kuperberg
