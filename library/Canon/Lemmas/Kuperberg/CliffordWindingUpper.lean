/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the indices of the
zeros of the combing.
-/
import Canon.Lemmas.Kuperberg.CliffordFrameDefs
import Canon.Lemmas.Kuperberg.FramedParaboloid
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

/-- A positive multiple of a plane vector has the angles of the vector. -/
private theorem fcw2_isAngle_smul {x y a r : ℝ} (hr : 0 < r) (h : IsAngle x y a) :
    IsAngle (r * x) (r * y) a := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination r * h1, ?_⟩
  have e : r * x * Real.cos (2 * π * a) + r * y * Real.sin (2 * π * a) =
      r * (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) := by ring
  rw [e]
  exact mul_pos hr h2

/-- The product of two complex numbers has the sums of angles of the factors as angles. -/
private theorem fcw2_isAngle_mul {x₁ y₁ a₁ x₂ y₂ a₂ : ℝ} (h₁ : IsAngle x₁ y₁ a₁)
    (h₂ : IsAngle x₂ y₂ a₂) :
    IsAngle (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) (a₁ + a₂) := by
  obtain ⟨e₁, p₁⟩ := h₁
  obtain ⟨e₂, p₂⟩ := h₂
  have e : 2 * π * (a₁ + a₂) = 2 * π * a₁ + 2 * π * a₂ := by ring
  unfold IsAngle
  rw [e, Real.sin_add, Real.cos_add]
  generalize 2 * π * a₁ = α at e₁ p₁ ⊢
  generalize 2 * π * a₂ = β at e₂ p₂ ⊢
  constructor
  · linear_combination (x₂ * Real.cos β + y₂ * Real.sin β) * e₁ +
      (x₁ * Real.cos α + y₁ * Real.sin α) * e₂
  · have e' : (x₁ * x₂ - y₁ * y₂) * (Real.cos α * Real.cos β - Real.sin α * Real.sin β) +
        (x₁ * y₂ + y₁ * x₂) * (Real.sin α * Real.cos β + Real.cos α * Real.sin β) =
        (x₁ * Real.cos α + y₁ * Real.sin α) * (x₂ * Real.cos β + y₂ * Real.sin β) := by
      linear_combination (-(x₂ * Real.sin β - y₂ * Real.cos β)) * e₁
    rw [e']
    exact mul_pos p₁ p₂

/-- Dividing the two coordinates of a plane vector by positive numbers `p` and `q` changes its
angles by the argument of a point of the open right half-plane. -/
private theorem fcw2_isAngle_div {x y a p q : ℝ} (h : IsAngle x y a) (hp : 0 < p) (hq : 0 < q) :
    0 < q * x ^ 2 + p * y ^ 2 ∧
      IsAngle (x / p) (y / q)
        (a + Complex.arg ⟨q * x ^ 2 + p * y ^ 2, (p - q) * x * y⟩ / (2 * π)) := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    obtain ⟨-, h2⟩ := h
    by_contra hne
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy] at h2
  have hE : 0 < q * x ^ 2 + p * y ^ 2 := by
    rcases eq_or_ne x 0 with hx | hx
    · have hy : y ≠ 0 := by
        rintro rfl
        simp [hx] at hxy
      have h1 : 0 < p * y ^ 2 := by positivity
      have h2 : 0 ≤ q * x ^ 2 := by positivity
      linarith
    · have h1 : 0 < q * x ^ 2 := by positivity
      have h2 : 0 ≤ p * y ^ 2 := by positivity
      linarith
  refine ⟨hE, ?_⟩
  have key := fcw2_isAngle_smul (r := 1 / (p * q * (x ^ 2 + y ^ 2))) (by positivity)
    (fcw2_isAngle_mul h (isAngle_arg (y := (p - q) * x * y) (Or.inl hE.ne')))
  convert key using 1
  · field_simp
    ring
  · field_simp
    ring

/-- The argument of a point which moves continuously in the open right half-plane is
continuous. -/
private theorem fcw2_continuous_arg {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ s, 0 < f s) : Continuous fun s => Complex.arg ⟨f s, g s⟩ := by
  have hc : Continuous fun s : ℝ => (⟨f s, g s⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hpos t)))).comp
    hc.continuousAt

/-- The vector `(1 - i) (1 - conj w) (1 + w)`, for `w = w₁ + w₂ i`, has the angle `1 / 2 - s / 2π`
plus the arguments, in units of a full turn, of `1 - conj w` and of `(1 + w) (-1 + i) e^(i s)`,
if both lie in the open right half-plane. -/
private theorem fcw2_isAngle_core {w₁ w₂ s : ℝ} (h₁ : w₁ < 1)
    (h₂ : 0 < (1 + w₁) * (-Real.cos s - Real.sin s) - w₂ * (Real.cos s - Real.sin s)) :
    IsAngle (1 - w₁ ^ 2 - w₂ ^ 2 + 2 * w₂) (-(1 - w₁ ^ 2 - w₂ ^ 2) + 2 * w₂)
      (Complex.arg ⟨1 - w₁, w₂⟩ / (2 * π) +
        Complex.arg ⟨(1 + w₁) * (-Real.cos s - Real.sin s) - w₂ * (Real.cos s - Real.sin s),
          (1 + w₁) * (Real.cos s - Real.sin s) + w₂ * (-Real.cos s - Real.sin s)⟩ / (2 * π) +
        -s / (2 * π) + 1 / 2) := by
  have hcs := Real.cos_sq_add_sin_sq s
  have key := (((fcw2_isAngle_mul (isAngle_arg (x := 1 - w₁) (y := w₂) (Or.inl (by linarith)))
    (isAngle_arg (y := (1 + w₁) * (Real.cos s - Real.sin s) + w₂ * (-Real.cos s - Real.sin s))
      (Or.inl h₂.ne'))).rotate (-s)).neg_neg)
  rw [Real.cos_neg, Real.sin_neg] at key
  convert key using 1
  · linear_combination (-(1 - w₁ ^ 2 - w₂ ^ 2 + 2 * w₂)) * hcs
  · linear_combination (-(-(1 - w₁ ^ 2 - w₂ ^ 2) + 2 * w₂)) * hcs

/-! ### The circle of the chart at the base point of the upper circle -/

/-- The real part of `w` at the point of parameter `s` of the circle of the chart. -/
private noncomputable def fcw2Re (s : ℝ) : ℝ :=
  cliffRe (cliffCos (-1) 0 (1 / 2) (Real.cos s)) (cliffSin (-1) 0 (1 / 2) (Real.cos s))
    (cliffCos 1 0 (1 / 2) (Real.sin s)) (cliffSin 1 0 (1 / 2) (Real.sin s))

/-- The imaginary part of `w` at the point of parameter `s` of the circle of the chart. -/
private noncomputable def fcw2Im (s : ℝ) : ℝ :=
  cliffIm (cliffCos (-1) 0 (1 / 2) (Real.cos s)) (cliffSin (-1) 0 (1 / 2) (Real.cos s))
    (cliffCos 1 0 (1 / 2) (Real.sin s)) (cliffSin 1 0 (1 / 2) (Real.sin s))

/-- The real part of `w` on the circle, as a rational function of `cos s` and `sin s`. -/
private theorem fcw2Re_eq (s : ℝ) :
    fcw2Re s = -((4 - Real.cos s * Real.sin s) *
      (12 + 3 * (Real.cos s * Real.sin s) + 5 * (Real.cos s + Real.sin s))) /
      (3 * ((4 + Real.cos s ^ 2) * (4 + Real.sin s ^ 2))) := by
  unfold fcw2Re cliffRe cliffCos cliffSin
  field_simp
  ring

/-- The imaginary part of `w` on the circle, as a rational function of `cos s` and `sin s`. -/
private theorem fcw2Im_eq (s : ℝ) :
    fcw2Im s = -(5 * (4 - Real.cos s * Real.sin s) * (Real.cos s - Real.sin s)) /
      (3 * ((4 + Real.cos s ^ 2) * (4 + Real.sin s ^ 2))) := by
  unfold fcw2Im cliffIm cliffSin
  field_simp
  ring

/-- The real part of `w` on the circle depends continuously on the parameter. -/
@[fun_prop]
private theorem fcw2_continuous_re : Continuous fcw2Re := by
  rw [funext fcw2Re_eq]
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity

/-- The imaginary part of `w` on the circle depends continuously on the parameter. -/
@[fun_prop]
private theorem fcw2_continuous_im : Continuous fcw2Im := by
  rw [funext fcw2Im_eq]
  exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity

/-- On the circle, `1 - w` lies in the open right half-plane. -/
private theorem fcw2Re_lt_one (s : ℝ) : fcw2Re s < 1 := by
  rw [fcw2Re_eq, div_lt_one (by positivity)]
  have h := Real.cos_sq_add_sin_sq s
  generalize Real.cos s = C at h ⊢
  generalize Real.sin s = S at h ⊢
  have hm1 : C * S ≤ 1 / 2 := by nlinarith [sq_nonneg (C - S)]
  have hm2 : -(1 / 2) ≤ C * S := by nlinarith [sq_nonneg (C + S)]
  have ht : -(3 / 2) ≤ C + S := by nlinarith [sq_nonneg (C + S + 3 / 2)]
  have hpos : 0 < (4 - C * S) * (12 + 3 * (C * S) + 5 * (C + S)) :=
    mul_pos (by linarith) (by linarith)
  have hD : 0 < 3 * ((4 + C ^ 2) * (4 + S ^ 2)) := by positivity
  linarith

/-- On the circle, `(1 + w) (-1 + i) e^(i s)` lies in the open right half-plane. -/
private theorem fcw2_turned_pos (s : ℝ) :
    0 < (1 + fcw2Re s) * (-Real.cos s - Real.sin s) - fcw2Im s * (Real.cos s - Real.sin s) := by
  rw [fcw2Re_eq, fcw2Im_eq]
  have h := Real.cos_sq_add_sin_sq s
  generalize Real.cos s = C at h ⊢
  generalize Real.sin s = S at h ⊢
  have hD : 0 < 3 * ((4 + C ^ 2) * (4 + S ^ 2)) := by positivity
  have e : ∀ A B t u D : ℝ, D ≠ 0 →
      ((1 + A / D) * t - B / D * u) * D = (D + A) * t - B * u := by
    intro A B t u D hD
    field_simp
  have key : ((1 + -((4 - C * S) * (12 + 3 * (C * S) + 5 * (C + S))) /
      (3 * ((4 + C ^ 2) * (4 + S ^ 2)))) * (-C - S) -
      -(5 * (4 - C * S) * (C - S)) / (3 * ((4 + C ^ 2) * (4 + S ^ 2))) * (C - S)) *
      (3 * ((4 + C ^ 2) * (4 + S ^ 2))) =
      10 * (4 - C * S) - 6 * (C + S) * (2 + C ^ 2 * S ^ 2) := by
    rw [e _ _ _ _ _ hD.ne']
    linear_combination (-10 * C * S - 12 * C - 12 * S + 40) * h
  have hm1 : C * S ≤ 1 / 2 := by nlinarith [sq_nonneg (C - S)]
  have hm2 : -(1 / 2) ≤ C * S := by nlinarith [sq_nonneg (C + S)]
  have hmm : C ^ 2 * S ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) (by linarith : (0 : ℝ) ≤ 1 / 2 + C * S)]
  have ht : C + S ≤ 3 / 2 := by nlinarith [sq_nonneg (C + S - 3 / 2)]
  have hQ : 0 < 10 * (4 - C * S) - 6 * (C + S) * (2 + C ^ 2 * S ^ 2) := by
    rcases le_or_gt (C + S) 0 with h0 | h0
    · have h1 : 0 ≤ -(C + S) * (2 + C ^ 2 * S ^ 2) :=
        mul_nonneg (neg_nonneg.2 h0) (by positivity)
      linarith
    · have h1 : (C + S) * (2 + C ^ 2 * S ^ 2) ≤ 3 / 2 * (9 / 4) :=
        mul_le_mul ht (by linarith) (by positivity) (by norm_num)
      linarith
  rw [← key] at hQ
  exact (mul_pos_iff_of_pos_right hD).1 hQ

/-- The real part of `w` on the circle is periodic. -/
private theorem fcw2Re_add_two_pi (s : ℝ) : fcw2Re (s + 2 * π) = fcw2Re s := by
  unfold fcw2Re
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The imaginary part of `w` on the circle is periodic. -/
private theorem fcw2Im_add_two_pi (s : ℝ) : fcw2Im (s + 2 * π) = fcw2Im s := by
  unfold fcw2Im
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The angle of the combing at the point of parameter `s` of the circle of the chart: a half
turn minus `s / 2π`, plus the arguments, in units of a full turn, of three points of the open
right half-plane. -/
private noncomputable def fcw2Angle (s : ℝ) : ℝ :=
  Complex.arg ⟨1 - fcw2Re s, fcw2Im s⟩ / (2 * π) +
    Complex.arg ⟨(1 + fcw2Re s) * (-Real.cos s - Real.sin s) -
        fcw2Im s * (Real.cos s - Real.sin s),
      (1 + fcw2Re s) * (Real.cos s - Real.sin s) +
        fcw2Im s * (-Real.cos s - Real.sin s)⟩ / (2 * π) +
    -s / (2 * π) + 1 / 2 +
    Complex.arg ⟨(1 + (1 / 2) ^ 2 * Real.sin s ^ 2) *
          (1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) ^ 2 +
        (1 + (1 / 2) ^ 2 * Real.cos s ^ 2) *
          (-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s) ^ 2,
      (1 + (1 / 2) ^ 2 * Real.cos s ^ 2 - (1 + (1 / 2) ^ 2 * Real.sin s ^ 2)) *
        (1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) *
        (-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s)⟩ / (2 * π)

/-- The function `Kuperberg.fcw2Angle` gives angles of the combing, with its coordinates divided
by `1 + cos² s / 4` and `1 + sin² s / 4`; the third point lies in the open right half-plane. -/
private theorem fcw2_isAngle (s : ℝ) :
    0 < (1 + (1 / 2) ^ 2 * Real.sin s ^ 2) *
          (1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) ^ 2 +
        (1 + (1 / 2) ^ 2 * Real.cos s ^ 2) *
          (-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s) ^ 2 ∧
      IsAngle
        ((1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) / (1 + (1 / 2) ^ 2 * Real.cos s ^ 2))
        ((-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s) /
          (1 + (1 / 2) ^ 2 * Real.sin s ^ 2))
        (fcw2Angle s) :=
  fcw2_isAngle_div (fcw2_isAngle_core (fcw2Re_lt_one s) (fcw2_turned_pos s)) (by positivity)
    (by positivity)

/-- Around the base point `(-1, 0, 1, 0) / √2` of the upper circle the combing has index `-1`. -/
theorem exists_cliffordWinding_upper :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + ((-1 : ℤ) : ℝ)) ∧
      ∀ s : ℝ,
        IsAngle
          (cliffXA (cliffCos (-1) 0 (1 / 2) (Real.cos s)) (cliffSin (-1) 0 (1 / 2) (Real.cos s))
              (cliffCos 1 0 (1 / 2) (Real.sin s)) (cliffSin 1 0 (1 / 2) (Real.sin s)) /
            (1 + (1 / 2) ^ 2 * Real.cos s ^ 2))
          (cliffXB (cliffCos (-1) 0 (1 / 2) (Real.cos s)) (cliffSin (-1) 0 (1 / 2) (Real.cos s))
              (cliffCos 1 0 (1 / 2) (Real.sin s)) (cliffSin 1 0 (1 / 2) (Real.sin s)) /
            (1 + (1 / 2) ^ 2 * Real.sin s ^ 2))
          (a s) := by
  have hπ : 0 < π := Real.pi_pos
  refine ⟨fcw2Angle, ?_, fun s => ?_, fun s => (fcw2_isAngle s).2⟩
  · have c₁ : Continuous fun s => Complex.arg ⟨1 - fcw2Re s, fcw2Im s⟩ :=
      fcw2_continuous_arg (by fun_prop) fcw2_continuous_im fun s => by
        linarith [fcw2Re_lt_one s]
    have c₂ := fcw2_continuous_arg
      (f := fun s => (1 + fcw2Re s) * (-Real.cos s - Real.sin s) -
        fcw2Im s * (Real.cos s - Real.sin s))
      (g := fun s => (1 + fcw2Re s) * (Real.cos s - Real.sin s) +
        fcw2Im s * (-Real.cos s - Real.sin s)) (by fun_prop) (by fun_prop) fcw2_turned_pos
    have c₃ := fcw2_continuous_arg
      (f := fun s => (1 + (1 / 2) ^ 2 * Real.sin s ^ 2) *
          (1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) ^ 2 +
        (1 + (1 / 2) ^ 2 * Real.cos s ^ 2) *
          (-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s) ^ 2)
      (g := fun s => (1 + (1 / 2) ^ 2 * Real.cos s ^ 2 - (1 + (1 / 2) ^ 2 * Real.sin s ^ 2)) *
        (1 - fcw2Re s ^ 2 - fcw2Im s ^ 2 + 2 * fcw2Im s) *
        (-(1 - fcw2Re s ^ 2 - fcw2Im s ^ 2) + 2 * fcw2Im s)) (by fun_prop) (by fun_prop)
      fun s => (fcw2_isAngle s).1
    exact ((((c₁.div_const _).add (c₂.div_const _)).add (by fun_prop)).add
      continuous_const).add (c₃.div_const _)
  · unfold fcw2Angle
    rw [fcw2Re_add_two_pi, fcw2Im_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    field_simp
    ring

end Kuperberg
