/-
Oriented planes of hyperbolic 3-space and the reflections in them, in linear coordinates.
-/
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# Oriented planes and their reflections

The quantities `N = |z|² + t²` and `z`, both divided by the height `t`, and `1 / t` are the
linear coordinates of the point `(z, t)` on the hyperboloid. An oriented plane is given by real
numbers `a`, `d` and a complex number `b` with `|b|² - a d = 1`; it is the zero set of the linear
function `(a N + 2 Re (conj b z) + d) / t`, and its positive side is where this is positive. For
`a ≠ 0` it is the hemisphere over the circle of centre `-b / a` and radius `1 / |a|`, for `a = 0`
a vertical plane.

The reflection in the plane acts on these coordinates by the formula of an orthogonal reflection.

## Main definitions and results

* `Hyperbolic.Wall`, `Hyperbolic.Wall.value`, `Hyperbolic.Wall.refl`.
* `Hyperbolic.Wall.value_refl`: the values of the linear functions after a reflection.
* `Hyperbolic.Wall.refl_comm`: reflections in orthogonal planes commute.
* `Hyperbolic.Wall.value_add_pos_or_neg`: for walls of product at most `-1` the sum of the two
  functions has a constant sign.
* `Hyperbolic.Wall.dist_refl_lt`: a reflection brings a point of the negative side closer to
  every point of the positive side.
-/

open Matrix Complex ComplexConjugate

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- An oriented plane of hyperbolic 3-space, by the coefficients of its linear function. -/
@[ext]
structure Wall where
  /-- The coefficient of `N / t`. -/
  a : ℝ
  /-- The coefficient of `z / t`. -/
  b : ℂ
  /-- The coefficient of `1 / t`. -/
  d : ℝ
  /-- The coefficients are those of a unit spacelike vector. -/
  normal : normSq b - a * d = 1

namespace Wall

variable (u v : Wall) (p q : UpperHalfSpace)

/-- The coordinate `(|z|² + t²) / t` of a point. -/
def coordN : ℝ := (normSq p.z + p.t ^ 2) / p.t

/-- The coordinate `z / t` of a point. -/
def coordW : ℂ := p.z / p.t

/-- The coordinate `1 / t` of a point. -/
def coordD : ℝ := 1 / p.t

/-- A point is determined by its linear coordinates. -/
theorem ext_coord {p q : UpperHalfSpace} (hw : coordW p = coordW q) (hd : coordD p = coordD q) :
    p = q := by
  have ht : p.t = q.t := by simpa [coordD] using hd
  refine UpperHalfSpace.ext ?_ ht
  rw [coordW, coordW, ← ht] at hw
  have hne : (p.t : ℂ) ≠ 0 := ofReal_ne_zero.2 p.t_pos.ne'
  exact (div_left_inj' hne).1 hw

/-- The linear function of the plane, with values on points of hyperbolic space. -/
def value : ℝ := u.a * coordN p + 2 * (conj u.b * coordW p).re + u.d * coordD p

/-- The bilinear product of two oriented planes: the cosine of their angle, with the sign of the
orientation, when they meet. -/
def inner : ℝ := (conj u.b * v.b).re - (u.a * v.d + v.a * u.d) / 2

/-- The product of two planes is symmetric. -/
theorem inner_comm : u.inner v = v.inner u := by
  simp only [inner, mul_re, conj_re, conj_im]
  ring

/-- The matrix of the antiholomorphic Möbius transformation of a plane. -/
def reflMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![-I * u.b, -I * u.d; I * u.a, I * conj u.b], by
    have h : u.b * conj u.b = ((1 + u.a * u.d : ℝ) : ℂ) := by
      rw [mul_conj, ← u.normal, sub_add_cancel]
    rw [det_fin_two_of]
    push_cast at h
    linear_combination (-(I ^ 2)) * h - I_sq⟩

/-- The reflection in the plane. -/
def refl : UpperHalfSpace ≃ᵢ UpperHalfSpace := moebius u.reflMatrix * reflection

/-- The denominator in the formulas for a reflection is positive. -/
theorem one_add_mul_value_pos : 0 < 1 + u.a * (p.t * u.value p) := by
  have h := denom_pos u.reflMatrix (reflection p)
  convert h using 1
  have hn := u.normal
  have hp : p.t ≠ 0 := p.t_pos.ne'
  simp only [denom, reflMatrix, reflection_apply_z, reflection_apply_t, value, coordN, coordW,
    coordD, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero, cons_val_one,
    normSq_apply, mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im, conj_re,
    conj_im, div_ofReal_re, div_ofReal_im] at hn ⊢
  field_simp
  linear_combination -hn

/-- The height of the reflected point. -/
theorem refl_t : (u.refl p).t = p.t / (1 + u.a * (p.t * u.value p)) := by
  change (u.reflMatrix • reflection p).t = _
  rw [smul_t, reflection_apply_t]
  congr 1
  have hn := u.normal
  have hp : p.t ≠ 0 := p.t_pos.ne'
  simp only [denom, reflMatrix, reflection_apply_z, reflection_apply_t, value, coordN, coordW,
    coordD, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero, cons_val_one,
    normSq_apply, mul_re, mul_im, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im, conj_re,
    conj_im, div_ofReal_re, div_ofReal_im] at hn ⊢
  field_simp
  linear_combination hn

/-- The complex coordinate of the reflected point. -/
theorem refl_z : (u.refl p).z =
    (p.z - u.b * (p.t * u.value p : ℝ)) / (1 + u.a * (p.t * u.value p) : ℝ) := by
  have ht := u.refl_t p
  change (u.reflMatrix • reflection p).t = _ at ht
  rw [smul_t, reflection_apply_t, div_eq_div_iff (denom_pos _ _).ne'
    (u.one_add_mul_value_pos p).ne', mul_right_inj' p.t_pos.ne'] at ht
  change (u.reflMatrix • reflection p).z = _
  rw [smul_z, ht]
  congr 1
  have hn := u.normal
  have hp : p.t ≠ 0 := p.t_pos.ne'
  apply Complex.ext <;>
    simp only [reflMatrix, reflection_apply_z, reflection_apply_t, value, coordN, coordW, coordD,
      SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero, cons_val_one, normSq_apply,
      pow_two, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im, I_re, I_im,
      ofReal_re, ofReal_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im] at hn ⊢ <;>
    field_simp
  · linear_combination p.z.re * hn
  · linear_combination p.z.im * hn

/-- The coordinate `1 / t` of the reflected point. -/
theorem coordD_refl : coordD (u.refl p) = coordD p + u.a * u.value p := by
  have hp : p.t ≠ 0 := p.t_pos.ne'
  rw [coordD, coordD, refl_t, one_div_div]
  field_simp

/-- The coordinate `z / t` of the reflected point. -/
theorem coordW_refl : coordW (u.refl p) = coordW p - u.b * u.value p := by
  have hp : (p.t : ℂ) ≠ 0 := ofReal_ne_zero.2 p.t_pos.ne'
  have h : ((1 + u.a * (p.t * u.value p) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (u.one_add_mul_value_pos p).ne'
  rw [coordW, coordW, refl_z, refl_t, ofReal_div, div_div_div_cancel_right₀ h, ofReal_mul]
  field_simp

/-- The coordinate `N / t` of the reflected point. -/
theorem coordN_refl : coordN (u.refl p) = coordN p + u.d * u.value p := by
  have hp : p.t ≠ 0 := p.t_pos.ne'
  have h := (u.one_add_mul_value_pos p).ne'
  set Φ := p.t * u.value p with hΦ
  have hv : u.value p = Φ / p.t := by rw [hΦ, mul_div_cancel_left₀ _ hp]
  have key : normSq (p.z - u.b * (Φ : ℂ)) + p.t ^ 2 =
      (normSq p.z + p.t ^ 2 + u.d * Φ) * (1 + u.a * Φ) := by
    have hn := u.normal
    have he : Φ = u.a * (normSq p.z + p.t ^ 2) + 2 * (conj u.b * p.z).re + u.d := by
      simp only [hΦ, value, coordN, coordW, coordD, mul_re, conj_re, conj_im, div_ofReal_re,
        div_ofReal_im]
      field_simp
    simp only [normSq_apply, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, conj_re,
      conj_im] at hn he ⊢
    linear_combination Φ ^ 2 * hn + Φ * he
  rw [coordN, coordN, refl_z, refl_t, ← hΦ, hv, normSq_div, normSq_ofReal]
  field_simp
  linear_combination key

/-- **The reflection formula.** -/
theorem value_refl : v.value (u.refl p) = v.value p - 2 * u.inner v * u.value p := by
  simp only [value, coordN_refl, coordW_refl, coordD_refl, inner, mul_re, mul_im, sub_re, sub_im,
    ofReal_re, ofReal_im, conj_re, conj_im]
  ring

/-- A plane has product one with itself. -/
theorem inner_self : u.inner u = 1 := by
  have h := u.normal
  simp only [inner, normSq_apply, mul_re, conj_re, conj_im] at h ⊢
  linear_combination h

/-- The reflection in a plane changes the sign of its function. -/
theorem value_refl_self : u.value (u.refl p) = -u.value p := by
  rw [value_refl, inner_self]
  ring

/-- A point of the plane is fixed by the reflection. -/
theorem refl_eq_self {u : Wall} {p : UpperHalfSpace} (h : u.value p = 0) : u.refl p = p :=
  ext_coord (by simp [coordW_refl, h]) (by simp [coordD_refl, h])

/-- A reflection is an involution. -/
theorem refl_refl : u.refl (u.refl p) = p :=
  ext_coord (by simp [coordW_refl, value_refl_self])
    (by simp [coordD_refl, value_refl_self])

/-- The square of a reflection is the identity. -/
theorem refl_mul_refl : u.refl * u.refl = 1 := IsometryEquiv.ext fun p => u.refl_refl p

/-- Reflections in orthogonal planes commute. -/
theorem refl_comm {u v : Wall} (h : u.inner v = 0) : u.refl * v.refl = v.refl * u.refl := by
  have h' : v.inner u = 0 := by rw [inner_comm, h]
  refine IsometryEquiv.ext fun p => ext_coord ?_ ?_ <;>
    simp only [IsometryEquiv.mul_apply, coordW_refl, coordD_refl, value_refl, h, h', mul_zero,
      zero_mul, sub_zero] <;> ring

/-- For two planes of product at most `-1` the sum of their functions is everywhere positive as
soon as it is positive at one point. -/
theorem value_add_pos {u v : Wall} (h : u.inner v ≤ -1) {o : UpperHalfSpace}
    (ho : 0 < u.value o + v.value o) : 0 < u.value p + v.value p := by
  set A := u.a + v.a
  set B := u.b + v.b
  set D := u.d + v.d
  have hsum : ∀ r, u.value r + v.value r =
      A * coordN r + 2 * (conj B * coordW r).re + D * coordD r := fun r => by
    simp only [value, A, B, D, map_add, add_mul, add_re]
    ring
  have hB : normSq B ≤ A * D := by
    have e : normSq B = normSq u.b + normSq v.b + 2 * (conj u.b * v.b).re := by
      simp only [B, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
      ring
    simp only [inner] at h
    nlinarith [u.normal, v.normal, e]
  have key : ∀ r, A * (r.t * (u.value r + v.value r)) =
      normSq ((A : ℂ) * r.z + B) + (A * r.t) ^ 2 + (A * D - normSq B) := fun r => by
    have hr : r.t ≠ 0 := r.t_pos.ne'
    simp only [hsum, coordN, coordW, coordD, normSq_apply, mul_re, mul_im, add_re, add_im,
      ofReal_re, ofReal_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im]
    field_simp
    ring
  rcases eq_or_ne A 0 with hA | hA
  · have hB0 : B = 0 := normSq_eq_zero.1 (le_antisymm (by simpa [hA] using hB) (normSq_nonneg B))
    simp only [hsum, hA, hB0, map_zero, zero_mul, zero_re, mul_zero, zero_add, coordD] at ho ⊢
    have hD : 0 < D := by
      have := mul_pos ho o.t_pos
      rwa [mul_one_div, div_mul_cancel₀ _ o.t_pos.ne'] at this
    exact mul_pos hD (one_div_pos.2 p.t_pos)
  · have hpos : ∀ r : UpperHalfSpace, 0 < A * (r.t * (u.value r + v.value r)) := fun r => by
      rw [key]
      have := normSq_nonneg ((A : ℂ) * r.z + B)
      have : 0 < (A * r.t) ^ 2 := pow_two_pos_of_ne_zero (mul_ne_zero hA r.t_pos.ne')
      linarith
    have hA' : 0 < A := pos_of_mul_pos_left (hpos o) (mul_pos o.t_pos ho).le
    exact pos_of_mul_pos_right (pos_of_mul_pos_right (hpos p) hA'.le) p.t_pos.le

/-- The hyperbolic cosine of the distance in linear coordinates. -/
theorem cosh_dist_coord : Real.cosh (dist p q) =
    (coordN p * coordD q + coordD p * coordN q) / 2 - (conj (coordW p) * coordW q).re := by
  have hp : p.t ≠ 0 := p.t_pos.ne'
  have hq : q.t ≠ 0 := q.t_pos.ne'
  simp only [UpperHalfSpace.cosh_dist, coordN, coordW, coordD, normSq_apply, mul_re, sub_re,
    sub_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- The hyperbolic cosine of the distance from a reflected point. -/
theorem cosh_dist_refl : Real.cosh (dist (u.refl p) q) =
    Real.cosh (dist p q) + u.value p * u.value q / 2 := by
  simp only [cosh_dist_coord, coordN_refl, coordW_refl, coordD_refl, value, map_sub, map_mul,
    conj_ofReal, sub_mul, mul_re, mul_im, sub_re, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

/-- A reflection brings a point of the negative side closer to a point of the positive side. -/
theorem dist_refl_lt {u : Wall} {p q : UpperHalfSpace} (hp : u.value p < 0) (hq : 0 < u.value q) :
    dist (u.refl p) q < dist p q := by
  rw [← abs_of_nonneg (dist_nonneg : 0 ≤ dist (u.refl p) q),
    ← abs_of_nonneg (dist_nonneg : 0 ≤ dist p q), ← Real.cosh_lt_cosh, cosh_dist_refl]
  linarith [mul_neg_of_neg_of_pos hp hq]

/-- The function of a plane is continuous. -/
theorem continuous_value : Continuous u.value := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  have hne : ∀ p : UpperHalfSpace, p.t ≠ 0 := fun p => p.t_pos.ne'
  unfold value coordN coordW coordD
  fun_prop (disch := first | exact hne | exact fun p => ofReal_ne_zero.2 (hne p))

end Wall

end Hyperbolic
