/-
The Lorentzian product of two oriented planes of hyperbolic 3-space, and how the planes meet.
-/
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# How two planes of hyperbolic space meet

Planes with orthogonal normal vectors have commuting reflections. If the closed half-spaces on the
negative sides of two planes are disjoint, the product of their normal vectors is at most `-1`; the
converse holds for planes with a common point on their positive sides. Two pairs of such planes,
those of the one orthogonal to those of the other, have products `-1`: they are tangent at infinity.

## Main results

* `Published3.Hyperbolic.OrientedPlane.reflection_comm`.
* `Published3.Hyperbolic.OrientedPlane.lorentzProduct_le_neg_one`.
* `Published3.Hyperbolic.OrientedPlane.side_pos_or_side_pos`.
* `Published3.Hyperbolic.OrientedPlane.lorentzProduct_eq_neg_one`.
-/

namespace Published3.Hyperbolic.OrientedPlane

open ComplexConjugate
open _root_.Hyperbolic (Wall UpperHalfSpace)

variable {u v : OrientedPlane}

/-- An oriented plane as a wall of a reflection group. -/
def wall (u : OrientedPlane) : Wall := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩

/-- The linear function of a wall is twice the side function. -/
theorem value_wall (u : OrientedPlane) (p : UpperHalfSpace) : u.wall.value p = 2 * u.side p := by
  have hp := p.t_pos.ne'
  simp only [Wall.value, side, Wall.coordN, Wall.coordW, Wall.coordD, wall, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp

/-- The product is symmetric. -/
theorem lorentzProduct_comm (u v : OrientedPlane) : u.lorentzProduct v = v.lorentzProduct u :=
  Wall.inner_comm u.wall v.wall

/-- The reflections in orthogonal planes commute. -/
theorem reflection_comm (h : u.lorentzProduct v = 0) :
    u.reflection * v.reflection = v.reflection * u.reflection :=
  Wall.refl_comm (u := u.wall) (v := v.wall) h

/-- The side function of a plane at the nearest point of another plane. -/
theorem exists_side_eq_zero (u : OrientedPlane) (p : UpperHalfSpace) :
    ∃ q, u.side q = 0 ∧ ∃ k > 0,
      ∀ v : OrientedPlane, v.side q = k * (v.side p - u.lorentzProduct v * u.side p) := by
  obtain ⟨q, hq, k, hk, h⟩ := u.wall.exists_value_eq_zero p
  refine ⟨q, ?_, k, hk, fun v => ?_⟩
  · rw [value_wall] at hq
    linarith
  · have h' := h v.wall
    rw [value_wall, value_wall, value_wall, show u.wall.inner v.wall = u.lorentzProduct v from rfl]
      at h'
    linear_combination h' / 2

/-- Two planes whose closed negative sides are disjoint have product at most `-1`. -/
theorem lorentzProduct_le_neg_one (h : ∀ p, 0 < u.side p ∨ 0 < v.side p) :
    u.lorentzProduct v ≤ -1 := by
  by_contra! hlt
  rcases lt_or_ge (u.lorentzProduct v) 1 with h1 | h1
  · obtain ⟨q, hu, hv⟩ := Wall.exists_value_eq_zero_pair (u := u.wall) (v := v.wall)
      (abs_lt.2 ⟨hlt, h1⟩)
    rw [value_wall] at hu hv
    rcases h q with h | h <;> linarith
  · -- one half-space contains the other
    have key : ∀ {u v : OrientedPlane}, (∀ p, 0 < u.side p ∨ 0 < v.side p) →
        1 ≤ u.lorentzProduct v → ∀ p, 0 < u.side p → u.side p < v.side p := by
      intro u v h h1 p hp
      obtain ⟨q, hq, k, hk, hv⟩ := u.exists_side_eq_zero p
      have := (h q).resolve_left hq.not_gt
      rw [hv v] at this
      have := pos_of_mul_pos_right this hk.le
      nlinarith
    have h' : ∀ p, 0 < v.side p ∨ 0 < u.side p := fun p => (h p).symm
    have h1' : 1 ≤ v.lorentzProduct u := lorentzProduct_comm u v ▸ h1
    have p : UpperHalfSpace := .mk 0 1 one_pos
    rcases h p with hp | hp
    · have h2 := key h h1 p hp
      exact (key h' h1' p (hp.trans h2)).not_gt h2
    · have h2 := key h' h1' p hp
      exact (key h h1 p (hp.trans h2)).not_gt h2

/-- Two planes of product at most `-1`, with a common point on their positive sides, have disjoint
closed negative sides. -/
theorem side_pos_or_side_pos (h : u.lorentzProduct v ≤ -1) {o : UpperHalfSpace} (hu : 0 < u.side o)
    (hv : 0 < v.side o) (p : UpperHalfSpace) : 0 < u.side p ∨ 0 < v.side p := by
  have h' := Wall.value_add_pos (u := u.wall) (v := v.wall) p h (o := o)
    (by rw [value_wall, value_wall]; linarith)
  rw [value_wall, value_wall] at h'
  by_contra! hc
  linarith [hc.1, hc.2]

/-- **Tangent planes.** Let the planes `u`, `u'` be orthogonal to the planes `v`, `v'`. If the
closed negative sides of `u` and `u'` are disjoint and so are those of `v` and `v'`, both pairs are
tangent at infinity. -/
theorem lorentzProduct_eq_neg_one {u u' v v' : OrientedPlane} (huv : u.lorentzProduct v = 0)
    (huv' : u.lorentzProduct v' = 0) (hu'v : u'.lorentzProduct v = 0)
    (hu'v' : u'.lorentzProduct v' = 0) (hu : ∀ p, 0 < u.side p ∨ 0 < u'.side p)
    (hv : ∀ p, 0 < v.side p ∨ 0 < v'.side p) : u.lorentzProduct u' = -1 := by
  have hx := lorentzProduct_le_neg_one hu
  have hy := lorentzProduct_le_neg_one hv
  -- the two planes of a pair are different
  have hne : ∀ {s t : OrientedPlane}, (∀ p, 0 < s.side p ∨ 0 < t.side p) →
      ¬ (s.a + t.a = 0 ∧ s.b + t.b = 0 ∧ s.d + t.d = 0) := by
    rintro s t h ⟨ha, hb, hd⟩
    obtain ⟨q, hq, -⟩ := s.exists_side_eq_zero (.mk 0 1 one_pos)
    have hsum : s.side q + t.side q = 0 := by
      rw [side, side, ← add_div, div_eq_zero_iff]
      refine Or.inl ?_
      rw [eq_neg_of_add_eq_zero_right ha, eq_neg_of_add_eq_zero_right hb,
        eq_neg_of_add_eq_zero_right hd, map_neg, neg_mul, neg_mul, Complex.neg_re]
      ring
    rcases h q with h | h <;> linarith
  -- the sums of the two pairs are orthogonal vectors, none of them spacelike
  have hsum : ∀ s t : OrientedPlane, Complex.normSq (s.b + t.b) =
      (s.a + t.a) * (s.d + t.d) + 2 * (1 + s.lorentzProduct t) := by
    intro s t
    have hs := s.normSq_sub_mul
    have ht := t.normSq_sub_mul
    simp only [lorentzProduct, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at hs ht ⊢
    linear_combination hs + ht
  have hB := hsum u u'
  have hB' := hsum v v'
  have horth : 2 * (conj (u.b + u'.b) * (v.b + v'.b)).re =
      (u.a + u'.a) * (v.d + v'.d) + (v.a + v'.a) * (u.d + u'.d) := by
    simp only [lorentzProduct, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im, map_add] at huv huv' hu'v hu'v' ⊢
    linear_combination 2 * huv + 2 * huv' + 2 * hu'v + 2 * hu'v'
  have hnv := hne hv
  generalize u.a + u'.a = A, u.b + u'.b = B, u.d + u'.d = D, v.a + v'.a = A', v.b + v'.b = B',
    v.d + v'.d = D' at *
  by_contra hc
  have hlt : Complex.normSq B < A * D := by
    have := lt_of_le_of_ne hx hc
    linarith
  have hAD : 0 < A * D := (Complex.normSq_nonneg B).trans_lt hlt
  have hle' : Complex.normSq B' ≤ A' * D' := by linarith
  -- the inequality of Cauchy and Schwarz
  have hcs : (A * D' + A' * D) ^ 2 ≤ 4 * (Complex.normSq B * Complex.normSq B') := by
    rw [← horth]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (B.re * B'.im - B.im * B'.re)]
  have h0 : A' * D' = 0 := by
    have h1 := (Complex.normSq_nonneg B').trans hle'
    by_contra h2
    have h3 : 0 < A' * D' := lt_of_le_of_ne h1 (Ne.symm h2)
    nlinarith [mul_lt_mul_of_pos_right hlt h3, sq_nonneg (A * D' - A' * D),
      mul_le_mul_of_nonneg_left hle' (Complex.normSq_nonneg B)]
  have hB0 : B' = 0 := Complex.normSq_eq_zero.1 (le_antisymm (hle'.trans h0.le)
    (Complex.normSq_nonneg B'))
  rw [hB0, map_zero, mul_zero, mul_zero] at hcs
  have h1 : A * D' + A' * D = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hcs (sq_nonneg _))
  rcases mul_eq_zero.1 h0 with h | h
  · rw [h, zero_mul, add_zero] at h1
    exact hnv ⟨h, hB0, (mul_eq_zero.1 h1).resolve_left (left_ne_zero_of_mul hAD.ne')⟩
  · rw [h, mul_zero, zero_add] at h1
    exact hnv ⟨(mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul hAD.ne'), hB0, h⟩

/-- The hemisphere with centre `c` and radius `r > 0`, its positive side outside. -/
noncomputable def hemispherePlane (c : ℂ) (r : {r : ℝ // 0 < r}) : OrientedPlane where
  a := 1 / r
  b := (-1 / r.1 : ℝ) * c
  d := (Complex.normSq c - r ^ 2) / r
  normSq_sub_mul := by
    have hr := r.2.ne'
    rw [map_mul, Complex.normSq_ofReal]
    field_simp
    ring

/-- The side function of a hemisphere. -/
theorem side_hemispherePlane (c : ℂ) (r : {r : ℝ // 0 < r}) (p : UpperHalfSpace) :
    (hemispherePlane c r).side p =
      (Complex.normSq (p.z - c) + p.t ^ 2 - r ^ 2) / (2 * r * p.t) := by
  have hr := r.2.ne'
  have hp := p.t_pos.ne'
  simp only [side, hemispherePlane, Complex.normSq_apply, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- The product of two hemispheres. -/
theorem lorentzProduct_hemispherePlane (c c' : ℂ) (r r' : {r : ℝ // 0 < r}) :
    (hemispherePlane c r).lorentzProduct (hemispherePlane c' r') =
      (r ^ 2 + r' ^ 2 - Complex.normSq (c - c')) / (2 * r * r') := by
  have hr := r.2.ne'
  have hr' := r'.2.ne'
  simp only [lorentzProduct, hemispherePlane, Complex.normSq_apply, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  field_simp
  ring

end Published3.Hyperbolic.OrientedPlane
