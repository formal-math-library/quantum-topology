/-
The hyperbolic distance of a half-space of a real inner product space is a distance.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelDist
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The hyperbolic distance of a half-space is a distance

Let `E` be a real inner product space and `e` a unit vector of `E`. On the half-space of the
points `x` with `⟨x, e⟩ > 0` the closed formula
`rawDist e x y = 2 arsinh (|x - y| / (2 √(⟨x, e⟩ ⟨y, e⟩)))` of
`Canon.Lemmas.Hyperbolic.HalfSpaceModelDist` is a distance, and it defines the topology of the
half-space as a subset of `E`. The triangle inequality is Ptolemy's inequality for the points
`a`, `b`, `c` and the mirror image of `b` in the boundary hyperplane, as for the upper half-plane
in Mathlib.

## Main results

* `Hyperbolic.HalfSpaceModelAux.cosh_rawDist`: `cosh d(x, y) = 1 + |x - y|² / (2 ⟨x, e⟩ ⟨y, e⟩)`.
* `Hyperbolic.HalfSpaceModelAux.rawDist_triangle`: the triangle inequality.
* `Hyperbolic.HalfSpaceModelAux.eq_of_rawDist_eq_zero`: points at distance zero are equal.
* `Hyperbolic.HalfSpaceModelAux.norm_sub_le_mul_exp_rawDist`: the norm of `x - y` is at most
  `⟨x, e⟩ (exp d(x, y) - 1)`.
* `Hyperbolic.HalfSpaceModelAux.continuous_rawDist`: the distance is continuous on the
  half-space.
-/

open Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModelAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperbolic sine of half the distance. -/
theorem sinh_half_rawDist (e x y : E) :
    Real.sinh (rawDist e x y / 2) = ‖x - y‖ / (2 * √(inner ℝ x e * inner ℝ y e)) := by
  rw [rawDist, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.sinh_arsinh]

/-- The hyperbolic cosine of the distance: `cosh d(x, y) = 1 + |x - y|² / (2 ⟨x, e⟩ ⟨y, e⟩)`. -/
theorem cosh_rawDist (e : E) {x y : E} (hx : 0 < inner ℝ x e) (hy : 0 < inner ℝ y e) :
    Real.cosh (rawDist e x y) = 1 + ‖x - y‖ ^ 2 / (2 * inner ℝ x e * inner ℝ y e) := by
  have h := sinh_half_rawDist e x y
  have h2 : rawDist e x y = 2 * (rawDist e x y / 2) := by ring
  rw [h2, Real.cosh_two_mul, Real.cosh_sq', h, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos hx hy).le]
  field_simp
  ring

/-- Two points of the half-space at hyperbolic distance zero are equal. -/
theorem eq_of_rawDist_eq_zero (e : E) {x y : E} (hx : 0 < inner ℝ x e) (hy : 0 < inner ℝ y e)
    (h : rawDist e x y = 0) : x = y := by
  have h1 := cosh_rawDist e hx hy
  rw [h, Real.cosh_zero] at h1
  have h2 : ‖x - y‖ ^ 2 / (2 * inner ℝ x e * inner ℝ y e) = 0 := by linarith
  have h3 : (2 * inner ℝ x e * inner ℝ y e : ℝ) ≠ 0 := by positivity
  rcases div_eq_zero_iff.1 h2 with h4 | h4
  · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  · exact absurd h4 h3

/-- The square of the distance from `x` to the mirror image `y - 2 ⟨y, e⟩ e` of `y` in the
hyperplane orthogonal to the unit vector `e`. -/
theorem norm_sub_mirror_sq {e : E} (he : ‖e‖ = 1) (x y : E) :
    ‖x - (y - (2 * inner ℝ y e) • e)‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * (inner ℝ x e * inner ℝ y e) := by
  have h1 : x - (y - (2 * inner ℝ y e) • e) = (x - y) + (2 * inner ℝ y e) • e := by abel
  rw [h1, norm_add_sq_real, norm_smul, he, mul_one, inner_smul_right, inner_sub_left,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The distance from `x` to the mirror image of `y` is the distance from `y` to the mirror image
of `x`. -/
theorem norm_sub_mirror_comm {e : E} (he : ‖e‖ = 1) (x y : E) :
    ‖x - (y - (2 * inner ℝ y e) • e)‖ = ‖y - (x - (2 * inner ℝ x e) • e)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_mirror_sq he, norm_sub_mirror_sq he,
    norm_sub_rev, mul_comm (inner ℝ x e)]

/-- The distance from a point of the half-space to its mirror image is twice its height. -/
theorem norm_sub_mirror_self {e : E} (he : ‖e‖ = 1) {x : E} (hx : 0 < inner ℝ x e) :
    ‖x - (x - (2 * inner ℝ x e) • e)‖ = 2 * inner ℝ x e := by
  rw [sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The hyperbolic cosine of half the distance, by the distance to the mirror image. -/
theorem cosh_half_rawDist {e : E} (he : ‖e‖ = 1) {x y : E} (hx : 0 < inner ℝ x e)
    (hy : 0 < inner ℝ y e) :
    Real.cosh (rawDist e x y / 2) =
      ‖x - (y - (2 * inner ℝ y e) • e)‖ / (2 * √(inner ℝ x e * inner ℝ y e)) := by
  have hp : 0 < inner ℝ x e * inner ℝ y e := mul_pos hx hy
  rw [← sq_eq_sq₀ (Real.cosh_pos _).le (by positivity), Real.cosh_sq', sinh_half_rawDist,
    div_pow, div_pow, norm_sub_mirror_sq he, mul_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

/-- The triangle inequality for the hyperbolic distance of the half-space `⟨x, e⟩ > 0`, for a
unit vector `e`. -/
theorem rawDist_triangle {e : E} (he : ‖e‖ = 1) {a b c : E} (ha : 0 < inner ℝ a e)
    (hb : 0 < inner ℝ b e) (hc : 0 < inner ℝ c e) :
    rawDist e a c ≤ rawDist e a b + rawDist e b c := by
  set b' : E := b - (2 * inner ℝ b e) • e with hb'
  have key : ‖a - c‖ * (2 * inner ℝ b e) ≤ ‖a - b‖ * ‖c - b'‖ + ‖b - c‖ * ‖a - b'‖ := by
    have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist a b c b'
    simp only [dist_eq_norm] at h
    rwa [norm_sub_mirror_self he hb] at h
  have hA : 0 < √(inner ℝ a e) := Real.sqrt_pos.2 ha
  have hB : 0 < √(inner ℝ b e) := Real.sqrt_pos.2 hb
  have hC : 0 < √(inner ℝ c e) := Real.sqrt_pos.2 hc
  have hBB : inner ℝ b e = √(inner ℝ b e) ^ 2 := (Real.sq_sqrt hb.le).symm
  rw [← div_le_div_iff_of_pos_right (zero_lt_two' ℝ), ← Real.sinh_le_sinh, add_div,
    Real.sinh_add, sinh_half_rawDist, sinh_half_rawDist, sinh_half_rawDist,
    cosh_half_rawDist he ha hb, cosh_half_rawDist he hb hc, norm_sub_mirror_comm he b c,
    Real.sqrt_mul ha.le, Real.sqrt_mul ha.le, Real.sqrt_mul hb.le]
  rw [hBB] at key
  calc ‖a - c‖ / (2 * (√(inner ℝ a e) * √(inner ℝ c e)))
      = ‖a - c‖ * (2 * √(inner ℝ b e) ^ 2) /
          (4 * √(inner ℝ a e) * √(inner ℝ b e) ^ 2 * √(inner ℝ c e)) := by
        field_simp
        ring
    _ ≤ (‖a - b‖ * ‖c - b'‖ + ‖b - c‖ * ‖a - b'‖) /
          (4 * √(inner ℝ a e) * √(inner ℝ b e) ^ 2 * √(inner ℝ c e)) :=
        div_le_div_of_nonneg_right key (by positivity)
    _ = ‖a - b‖ / (2 * (√(inner ℝ a e) * √(inner ℝ b e))) *
          (‖c - b'‖ / (2 * (√(inner ℝ b e) * √(inner ℝ c e)))) +
        ‖a - b'‖ / (2 * (√(inner ℝ a e) * √(inner ℝ b e))) *
          (‖b - c‖ / (2 * (√(inner ℝ b e) * √(inner ℝ c e)))) := by
        field_simp
        ring

/-- The norm of the difference of two points of the half-space is bounded by their hyperbolic
distance `d` and the height of the first: `|x - y| ≤ ⟨x, e⟩ (exp d - 1)`. -/
theorem norm_sub_le_mul_exp_rawDist {e : E} (he : ‖e‖ = 1) {x y : E} (hx : 0 < inner ℝ x e)
    (hy : 0 < inner ℝ y e) :
    ‖x - y‖ ≤ inner ℝ x e * (Real.exp (rawDist e x y) - 1) := by
  set p := inner ℝ x e with hp
  set q := inner ℝ y e with hq
  set s := ‖x - y‖ with hs
  set s' := ‖x - (y - (2 * q) • e)‖ with hs'
  have hs0 : 0 ≤ s := norm_nonneg _
  have hs'0 : 0 ≤ s' := norm_nonneg _
  have hpq : 0 < p * q := mul_pos hx hy
  have hR : 0 < √(p * q) := Real.sqrt_pos.2 hpq
  have hsq : s' ^ 2 = s ^ 2 + 4 * (p * q) := norm_sub_mirror_sq he x y
  have hqp : q - p ≤ s := by
    have h1 : q - p = inner ℝ (y - x) e := by rw [inner_sub_left]
    have h2 : inner ℝ (y - x) e ≤ ‖y - x‖ * ‖e‖ := real_inner_le_norm _ _
    rw [he, mul_one, norm_sub_rev] at h2
    rw [h1]
    exact h2
  have h2q : 2 * q ≤ s + s' := by
    by_contra hcon
    rw [not_le] at hcon
    have h3 : s' < 2 * q - s := by linarith
    have h4 : s' ^ 2 < (2 * q - s) ^ 2 := by
      have := mul_self_lt_mul_self hs'0 h3
      nlinarith [this]
    nlinarith [hsq, h4, hy, hx]
  have hexp : Real.exp (rawDist e x y) - 1 = s * (s + s') / (2 * (p * q)) := by
    have h5 : Real.exp (rawDist e x y / 2) = (s + s') / (2 * √(p * q)) := by
      rw [← Real.sinh_add_cosh, sinh_half_rawDist, cosh_half_rawDist he hx hy, add_div]
    have h6 : Real.exp (rawDist e x y) = Real.exp (rawDist e x y / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h7 : √(p * q) ^ 2 = p * q := Real.sq_sqrt hpq.le
    rw [h6, h5, div_pow, mul_pow, h7]
    field_simp
    nlinarith [hsq]
  rw [hexp]
  have h8 : p * (s * (s + s') / (2 * (p * q))) = s * (s + s') / (2 * q) := by
    field_simp
  rw [h8, le_div_iff₀ (by positivity)]
  nlinarith [hs0, h2q]

/-- The hyperbolic distance is continuous on the half-space: for continuous maps `f` and `g` into
the half-space, the distance from `f t` to `g t` depends continuously on `t`. -/
theorem continuous_rawDist (e : E) {T : Type*} [TopologicalSpace T] {f g : T → E}
    (hf : Continuous f) (hg : Continuous g) (hfe : ∀ t, 0 < inner ℝ (f t) e)
    (hge : ∀ t, 0 < inner ℝ (g t) e) : Continuous fun t => rawDist e (f t) (g t) := by
  have h2 : Continuous fun t => 2 * √(inner ℝ (f t) e * inner ℝ (g t) e) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      ((hf.inner continuous_const).mul (hg.inner continuous_const)))
  have h3 : ∀ t, 2 * √(inner ℝ (f t) e * inner ℝ (g t) e) ≠ 0 := fun t =>
    (mul_pos zero_lt_two (Real.sqrt_pos.2 (mul_pos (hfe t) (hge t)))).ne'
  exact continuous_const.mul (Real.continuous_arsinh.comp ((hf.sub hg).norm.div h2 h3))

end Hyperbolic.HalfSpaceModelAux

end
