/-
Segments given by linear interpolation of hyperboloid coordinates, and hyperbolic 3-space.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Global
import Canon.Lemmas.Hyperbolic.ConeModel

/-!
# Segments from hyperboloid coordinates

If the hyperbolic cosine of the distance is a bilinear form of some coordinates, the curves along
which the coordinates are interpolated by `sinh` are segments, and the distance to a point is
hyperbolically linear along them.

## Main results

* `HypConvex.isSegment_of_interp`, `HypConvex.isHypBall_of_segments`.
* `Hyperbolic.UpperHalfSpace.isHypBall`: balls of hyperbolic 3-space are hyperbolically convex.
-/

open Real Set Metric ComplexConjugate

noncomputable section

namespace HypConvex

/-- The weight of the first end in the interpolation by `sinh`. -/
def weight (L t : ℝ) : ℝ :=
  sinh ((1 - t) * L) / sinh L

theorem weight_nonneg {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ weight L t :=
  div_nonneg (sinh_nonneg_iff.2 (mul_nonneg (sub_nonneg.2 ht.2) hL)) (sinh_nonneg_iff.2 hL)

theorem weight_zero {L : ℝ} (hL : 0 < L) : weight L 0 = 1 := by
  rw [weight, sub_zero, one_mul, div_self (sinh_pos_iff.2 hL).ne']

theorem weight_one (L : ℝ) : weight L 1 = 0 := by simp [weight]

/-- The bilinear form of two interpolation points. -/
theorem weight_inner {L : ℝ} (hL : 0 < L) (s t : ℝ) :
    weight L s * weight L t + weight L (1 - s) * weight L (1 - t) +
      (weight L s * weight L (1 - t) + weight L (1 - s) * weight L t) * cosh L =
        cosh ((s - t) * L) := by
  have hs := (sinh_pos_iff.2 hL).ne'
  simp only [weight, sub_sub_cancel]
  rw [show (1 - s) * L = L - s * L by ring, show (1 - t) * L = L - t * L by ring,
    show (s - t) * L = s * L - t * L by ring, sinh_sub, sinh_sub, cosh_sub]
  generalize s * L = x, t * L = y
  field_simp
  linear_combination (-(sinh x * sinh y)) * cosh_sq_sub_sinh_sq L

/-- The weights of symmetric parameters add up to the multiple of the middle one. -/
theorem weight_midpoint (L t h : ℝ) :
    weight L (t - h) + weight L (t + h) = 2 * cosh (h * L) * weight L t := by
  simp only [weight]
  rw [show (1 - (t - h)) * L = (1 - t) * L + h * L by ring,
    show (1 - (t + h)) * L = (1 - t) * L - h * L by ring, sinh_add, sinh_sub]
  ring

/-- The linear interpolation of two values. -/
def interp (L : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) : E :=
  weight L t • a + weight L (1 - t) • b

theorem interp_midpoint (L : ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t h : ℝ) :
    interp L a b (t - h) + interp L a b (t + h) = (2 * cosh (h * L)) • interp L a b t := by
  have e1 := weight_midpoint L t h
  have e2 := weight_midpoint L (1 - t) h
  rw [show 1 - t - h = 1 - (t + h) by ring, show 1 - t + h = 1 - (t - h) by ring] at e2
  simp only [interp, smul_add, smul_smul]
  rw [← e1, ← e2, add_smul, add_smul]
  abel

theorem interp_zero {L : ℝ} (hL : 0 < L) {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    interp L a b 0 = a := by
  simp [interp, weight_zero hL, weight_one]

theorem interp_one {L : ℝ} (hL : 0 < L) {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    interp L a b 1 = b := by
  simp [interp, weight_zero hL, weight_one]

variable {X : Type*} [MetricSpace X] {p q : X} {γ : ℝ → X}

/-- A curve of interpolated coordinates is a segment. -/
theorem isSegment_of_interp (hpq : 0 < dist p q) (h0 : γ 0 = p) (h1 : γ 1 = q)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      cosh (dist (γ s) (γ t)) = cosh ((s - t) * dist p q)) : IsSegment γ p q := by
  refine ⟨h0, h1, fun s hs t ht => ?_⟩
  have e := h s hs t ht
  rw [← arcosh_cosh (dist_nonneg (x := γ s) (y := γ t)), e, ← cosh_abs, abs_mul,
    abs_of_pos hpq, arcosh_cosh (mul_nonneg (abs_nonneg _) hpq.le)]

/-- Segments along which every distance is hyperbolically convex make all balls convex. -/
theorem isHypBall_of_segments
    (h : ∀ p q : X, ∃ c, IsSegment c p q ∧ ∀ z, Below z c (dist p q)) (x : X) {r : ℝ}
    (hr : 0 < r) : IsHypBall x r where
  pos := hr
  segment p hp q hq := by
    obtain ⟨c, hc, hb⟩ := h p q
    refine ⟨c, hc, fun t ht => ?_⟩
    rw [mem_ball, dist_comm]
    exact ((hb x).dist_le_max hc ht).trans_lt (max_lt (by rwa [dist_comm]) (by rwa [dist_comm]))
  below {c p q z} hc _ _ := by
    obtain ⟨c₀, hc₀, hb⟩ := h p q
    have e : EqOn c c₀ (Icc 0 1) := fun t ht => by
      rcases eq_or_ne (dist p q) 0 with h0 | h0
      · rw [← dist_eq_zero.1 (by rw [hc.dist_left ht, h0, mul_zero] : dist p (c t) = 0),
          ← dist_eq_zero.1 (by rw [hc₀.dist_left ht, h0, mul_zero] : dist p (c₀ t) = 0)]
      have hL : 0 < sinh (dist p q) :=
        sinh_pos_iff.2 (lt_of_le_of_ne dist_nonneg (Ne.symm h0))
      have h' := hb (c t) t ht
      rw [hc₀.zero, hc₀.one, dist_comm _ p, hc.dist_left ht, hc.dist_right ht] at h'
      have es : sinh ((1 - t) * dist p q) * cosh (t * dist p q) +
          sinh (t * dist p q) * cosh ((1 - t) * dist p q) = sinh (dist p q) := by
        rw [show dist p q = (1 - t) * dist p q + t * dist p q by ring, sinh_add]
        ring_nf
      rw [es] at h'
      by_contra hne
      exact (one_lt_cosh.2 (dist_ne_zero.2 hne)).not_ge
        (le_of_mul_le_mul_right (by linarith) hL)
    intro t ht
    rw [e ht, e (left_mem_Icc.2 zero_le_one), e (right_mem_Icc.2 zero_le_one)]
    exact hb z t ht

/-- A function interpolated by `sinh` is hyperbolically linear. -/
theorem below_of_interp {z : X} {L a b : ℝ} (hL : 0 < L)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, cosh (dist z (γ t)) = interp L a b t) : Below z γ L := fun t ht => by
  rw [h t ht, h 0 (left_mem_Icc.2 zero_le_one), h 1 (right_mem_Icc.2 zero_le_one), interp_zero hL,
    interp_one hL]
  simp only [interp, smul_eq_mul, weight, sub_sub_cancel, add_mul]
  field_simp [(sinh_pos_iff.2 hL).ne']
  exact le_rfl

end HypConvex

namespace Hyperbolic.UpperHalfSpace

open HypConvex

/-- The time coordinate on the hyperboloid. -/
def coordA (p : UpperHalfSpace) : ℝ :=
  (Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t)

/-- The vertical coordinate on the hyperboloid. -/
def coordB (p : UpperHalfSpace) : ℝ :=
  (Complex.normSq p.z + p.t ^ 2 - 1) / (2 * p.t)

/-- The horizontal coordinates on the hyperboloid. -/
def coordU (p : UpperHalfSpace) : ℂ :=
  p.t⁻¹ • p.z

theorem cosh_dist_coord (p q : UpperHalfSpace) :
    cosh (dist p q) = coordA p * coordA q - coordB p * coordB q -
      (coordU p * conj (coordU q)).re := by
  have hp := p.t_pos
  have hq := q.t_pos
  rw [cosh_dist, coordA, coordA, coordB, coordB, coordU, coordU]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.smul_re, Complex.smul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul]
  field_simp
  ring

theorem coord_sub_pos (p : UpperHalfSpace) : 0 < coordA p - coordB p := by
  have hp := p.t_pos
  rw [coordA, coordB, ← sub_div]
  exact div_pos (by linarith) (by linarith)

theorem coord_sq (p : UpperHalfSpace) :
    coordA p ^ 2 - coordB p ^ 2 - Complex.normSq (coordU p) = 1 := by
  have h := cosh_dist_coord p p
  rw [dist_self, cosh_zero, Complex.mul_conj, Complex.ofReal_re] at h
  linarith

/-- The point with given hyperboloid coordinates. -/
def ofCoord (a b : ℝ) (u : ℂ) : UpperHalfSpace :=
  if h : 0 < a - b then mk ((a - b)⁻¹ • u) (a - b)⁻¹ (inv_pos.2 h) else mk 0 1 one_pos

theorem coord_ofCoord {a b : ℝ} {u : ℂ} (h : 0 < a - b)
    (hq : a ^ 2 - b ^ 2 - Complex.normSq u = 1) :
    coordA (ofCoord a b u) = a ∧ coordB (ofCoord a b u) = b ∧ coordU (ofCoord a b u) = u := by
  have hu : (u.re * u.re + u.im * u.im) = a ^ 2 - b ^ 2 - 1 := by
    rw [← Complex.normSq_apply]; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordA, ofCoord, dif_pos h, mk_z, mk_t, Complex.normSq_apply, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    field_simp
    nlinarith
  · simp only [coordB, ofCoord, dif_pos h, mk_z, mk_t, Complex.normSq_apply, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    field_simp
    nlinarith
  · simp only [coordU, ofCoord, dif_pos h, mk_z, mk_t, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ h.ne', one_smul]

theorem ofCoord_coord (p : UpperHalfSpace) : ofCoord (coordA p) (coordB p) (coordU p) = p := by
  obtain ⟨hA, hB, hU⟩ := coord_ofCoord (coord_sub_pos p) (coord_sq p)
  set o := ofCoord (coordA p) (coordB p) (coordU p)
  have h : cosh (dist o p) = 1 := by
    rw [cosh_dist_coord, hA, hB, hU, ← cosh_dist_coord, dist_self, cosh_zero]
  exact dist_eq_zero.1 (ConeModel.eq_zero_of_cosh_eq_one h)

/-- Two points of hyperbolic space are joined by a segment along which all distances are
hyperbolically convex. -/
theorem exists_below_segment (p q : UpperHalfSpace) :
    ∃ c, IsSegment c p q ∧ ∀ z, Below z c (dist p q) := by
  rcases eq_or_ne p q with rfl | hne
  · exact ⟨fun _ => p, ⟨rfl, rfl, fun s _ t _ => by simp⟩, fun z t _ => by simp⟩
  have hL : 0 < dist p q := dist_pos.2 hne
  set L := dist p q with hLdef
  set γ : ℝ → UpperHalfSpace := fun t => ofCoord (interp L (coordA p) (coordA q) t)
    (interp L (coordB p) (coordB q) t) (interp L (coordU p) (coordU q) t) with hγ
  have hcosh : ∀ s t : ℝ, interp L (coordA p) (coordA q) s * interp L (coordA p) (coordA q) t -
      interp L (coordB p) (coordB q) s * interp L (coordB p) (coordB q) t -
      (interp L (coordU p) (coordU q) s * conj (interp L (coordU p) (coordU q) t)).re =
        cosh ((s - t) * L) := fun s t => by
    have hpp := coord_sq p
    have hqq := coord_sq q
    have hpq := cosh_dist_coord p q
    rw [← hLdef] at hpq
    rw [← weight_inner hL s t]
    simp only [interp, smul_eq_mul, Complex.normSq_apply, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.conj_re, Complex.conj_im] at *
    linear_combination (weight L s * weight L t) * hpp +
      (weight L (1 - s) * weight L (1 - t)) * hqq -
      (weight L s * weight L (1 - t) + weight L (1 - s) * weight L t) * hpq
  have hcoord : ∀ t ∈ Icc (0 : ℝ) 1, coordA (γ t) = interp L (coordA p) (coordA q) t ∧
      coordB (γ t) = interp L (coordB p) (coordB q) t ∧
      coordU (γ t) = interp L (coordU p) (coordU q) t := fun t ht => by
    refine coord_ofCoord ?_ ?_
    · have h1 := weight_nonneg hL.le ht
      have h2 := weight_nonneg hL.le (t := 1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      simp only [interp, smul_eq_mul]
      have hp := coord_sub_pos p
      have hq := coord_sub_pos q
      rcases h1.eq_or_lt with h | h
      · have : 0 < weight L (1 - t) := by
          rcases h2.eq_or_lt with h' | h'
          · have := weight_inner hL t t
            rw [← h, ← h'] at this
            simp at this
          · exact h'
        nlinarith
      · nlinarith
    · have := hcosh t t
      rw [sub_self, zero_mul, cosh_zero, Complex.mul_conj, Complex.ofReal_re] at this
      linarith
  refine ⟨γ, isSegment_of_interp hL ?_ ?_ fun s hs t ht => ?_, fun z => ?_⟩
  · simp only [hγ, interp_zero hL, ofCoord_coord]
  · simp only [hγ, interp_one hL, ofCoord_coord]
  · rw [cosh_dist_coord, (hcoord s hs).1, (hcoord s hs).2.1, (hcoord s hs).2.2, (hcoord t ht).1,
      (hcoord t ht).2.1, (hcoord t ht).2.2, ← hLdef]
    exact hcosh s t
  · refine below_of_interp (a := cosh (dist z p)) (b := cosh (dist z q)) hL fun t ht => ?_
    rw [cosh_dist_coord, cosh_dist_coord, cosh_dist_coord, (hcoord t ht).1, (hcoord t ht).2.1,
      (hcoord t ht).2.2]
    simp only [interp, smul_eq_mul, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- All balls of hyperbolic 3-space are hyperbolically convex. -/
theorem isHypBall (x : UpperHalfSpace) {r : ℝ} (hr : 0 < r) : IsHypBall x r :=
  isHypBall_of_segments exists_below_segment x hr

end Hyperbolic.UpperHalfSpace
