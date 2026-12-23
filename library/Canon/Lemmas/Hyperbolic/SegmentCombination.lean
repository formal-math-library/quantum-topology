import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Points of a geodesic segment as combinations of its ends

A point `(z, t)` of the upper half-space has the coordinates `1 / t`, `z / t` and `(|z|² + t²) / t`
in the hyperboloid model.  There a point of a geodesic segment is a linear combination of the ends,
whose coefficients are the hyperbolic sines of the distances to the other end, divided by that of
the length.

## Main results

* `Hyperbolic.UpperHalfSpace.sinh_dist_mul_re_div_t`: this combination for the coordinate `Re z / t`,
  the hyperbolic sine of the signed distance to the plane `Re z = 0`.
* `Hyperbolic.UpperHalfSpace.neg_t_le_re_of_dist_add_eq`: the side `-t ≤ Re z` of a surface
  equidistant from that plane contains the geodesic segments of its points.
-/

namespace Hyperbolic.UpperHalfSpace

/-- A null vector `(U, R, I, V)` of the Lorentz form orthogonal to the timelike vector `(u, r, i, v)`
has no space components. -/
private theorem eq_zero_of_null {u v r i U V R I : ℝ} (h : u * v = 1 + r ^ 2 + i ^ 2)
    (h₁ : u * V + U * v = 2 * (r * R + i * I)) (h₂ : U * V = R ^ 2 + I ^ 2) : R = 0 := by
  have hCS : (r * R + i * I) ^ 2 ≤ (r ^ 2 + i ^ 2) * (R ^ 2 + I ^ 2) := by
    nlinarith [sq_nonneg (r * I - i * R)]
  have hAG : 4 * ((u * v) * (U * V)) ≤ (u * V + U * v) ^ 2 := by
    nlinarith [sq_nonneg (u * V - U * v)]
  rw [h₁, h, h₂] at hAG
  have : R ^ 2 + I ^ 2 ≤ 0 := by nlinarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg R, sq_nonneg I])

/-- For a point `x` of the geodesic segment from `p` to `q` the coordinate `Re z / t` is the
combination of those of the ends with the hyperbolic sines of the distances as coefficients. -/
theorem sinh_dist_mul_re_div_t {p q x : UpperHalfSpace} (h : dist p x + dist x q = dist p q) :
    Real.sinh (dist p q) * (x.z.re / x.t) =
      Real.sinh (dist x q) * (p.z.re / p.t) + Real.sinh (dist p x) * (q.z.re / q.t) := by
  have key : ∀ y w : UpperHalfSpace, Real.cosh (dist y w) =
      (1 / y.t * ((w.z.re ^ 2 + w.z.im ^ 2 + w.t ^ 2) / w.t) +
        1 / w.t * ((y.z.re ^ 2 + y.z.im ^ 2 + y.t ^ 2) / y.t)) / 2 -
      y.z.re / y.t * (w.z.re / w.t) - y.z.im / y.t * (w.z.im / w.t) := fun y w => by
    have hy := y.t_pos.ne'
    have hw := w.t_pos.ne'
    rw [cosh_dist, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp
    ring
  have norm : ∀ y : UpperHalfSpace, 1 / y.t * ((y.z.re ^ 2 + y.z.im ^ 2 + y.t ^ 2) / y.t) =
      1 + (y.z.re / y.t) ^ 2 + (y.z.im / y.t) ^ 2 := fun y => by
    have hy := y.t_pos.ne'
    field_simp
    ring
  have np := norm p
  have nq := norm q
  have nx := norm x
  have kpx := key p x
  have kxq := key x q
  have kpq := key p q
  have hs := Real.sinh_add (dist p x) (dist x q)
  have hc := Real.cosh_add (dist p x) (dist x q)
  rw [h] at hs hc
  have ha := Real.cosh_sq (dist p x)
  have hb := Real.cosh_sq (dist x q)
  generalize Real.sinh (dist p q) = s at *
  generalize Real.cosh (dist p q) = c at *
  generalize Real.sinh (dist p x) = sa at *
  generalize Real.cosh (dist p x) = ca at *
  generalize Real.sinh (dist x q) = sb at *
  generalize Real.cosh (dist x q) = cb at *
  generalize p.z.re / p.t = pr at *
  generalize p.z.im / p.t = pi at *
  generalize (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2) / p.t = pv at *
  generalize 1 / p.t = pu at *
  generalize q.z.re / q.t = qr at *
  generalize q.z.im / q.t = qi at *
  generalize (q.z.re ^ 2 + q.z.im ^ 2 + q.t ^ 2) / q.t = qv at *
  generalize 1 / q.t = qu at *
  generalize x.z.re / x.t = xr at *
  generalize x.z.im / x.t = xi at *
  generalize (x.z.re ^ 2 + x.z.im ^ 2 + x.t ^ 2) / x.t = xv at *
  generalize 1 / x.t = xu at *
  refine sub_eq_zero.1 (eq_zero_of_null (I := s * xi - (sb * pi + sa * qi))
    (U := s * xu - (sb * pu + sa * qu)) (V := s * xv - (sb * pv + sa * qv)) nx ?_ ?_)
  · linear_combination (2 * s) * nx + (2 * sb) * kpx + (2 * sa) * kxq + 2 * hs
  · linear_combination s ^ 2 * nx + sb ^ 2 * np + sa ^ 2 * nq + (2 * s * sb) * kpx +
      (2 * s * sa) * kxq - (2 * sa * sb) * kpq + (s - (sa * cb + ca * sb)) * hs +
      (2 * sa * sb) * hc - sa ^ 2 * hb - sb ^ 2 * ha

/-- The side `-t ≤ Re z` of a surface equidistant from the plane `Re z = 0` contains the geodesic
segments of its points. -/
theorem neg_t_le_re_of_dist_add_eq {p q x : UpperHalfSpace} (hp : -p.t ≤ p.z.re)
    (hq : -q.t ≤ q.z.re) (h : dist p x + dist x q = dist p q) : -x.t ≤ x.z.re := by
  have e : ∀ y : UpperHalfSpace, -y.t ≤ y.z.re ↔ -1 ≤ y.z.re / y.t := fun y => by
    rw [le_div_iff₀ y.t_pos, neg_one_mul]
  rw [e] at hp hq ⊢
  have hk := sinh_dist_mul_re_div_t h
  have ha : 0 ≤ Real.sinh (dist p x) := Real.sinh_nonneg_iff.2 dist_nonneg
  have hb : 0 ≤ Real.sinh (dist x q) := Real.sinh_nonneg_iff.2 dist_nonneg
  have hs := Real.sinh_add (dist p x) (dist x q)
  rw [h] at hs
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with h0 | h0
  · have h1 : dist p x = 0 := by
      linarith [dist_nonneg (x := p) (y := x), dist_nonneg (x := x) (y := q)]
    rwa [← dist_eq_zero.1 h1]
  · have hpos := Real.sinh_pos_iff.2 h0
    have h1 := Real.one_le_cosh (dist p x)
    have h2 := Real.one_le_cosh (dist x q)
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hpos, mul_le_mul_of_nonneg_left hp hb,
      mul_le_mul_of_nonneg_left hq ha, mul_le_mul_of_nonneg_left h1 hb,
      mul_le_mul_of_nonneg_left h2 ha]

end Hyperbolic.UpperHalfSpace
