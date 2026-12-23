/-
Comparisons for displacements in spaces of curvature at most `-1`.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thin triangles and the growth of displacements

In a space all whose balls are hyperbolically convex, two points on segments from a common point
are no further apart than in the comparison triangle.  So the sides of triangles are thin, and
the displacement of an isometry grows exponentially away from a point that it nearly fixes.

## Main results

* `HypConvex.cosh_dist_le_triangle`: the comparison of two sides.
* `HypConvex.dist_le_one_of_le_product`: thin triangles.
* `HypConvex.height_le`: a point of small displacement is at bounded height over a point moved
  by a definite amount.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- In a space of convex balls every segment gives the comparison with every point. -/
theorem below_of_forall (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {c : ℝ → X} {p q : X}
    (hc : IsSegment c p q) (z : X) : Below z c (dist p q) := by
  set R := dist z p + dist p q + 1 with hR
  refine (hX z R (by positivity)).below hc (fun t ht => ?_) (mem_ball_self (by positivity))
  have h := dist_triangle z p (c t)
  rw [hc.dist_left ht] at h
  rw [mem_ball, dist_comm, hR]
  linarith [mul_le_of_le_one_left (dist_nonneg (x := p) (y := q)) ht.2]

/-- In a space of convex balls two points are joined by a segment. -/
theorem exists_segment_of_forall (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) (p q : X) :
    ∃ c, IsSegment c p q := by
  obtain ⟨c, hc, -⟩ := (hX p (dist p q + 1) (by positivity)).segment p
    (mem_ball_self (by positivity)) q (by rw [mem_ball, dist_comm]; linarith)
  exact ⟨c, hc⟩

/-- In a space of convex balls the distance of two segments is convex. -/
theorem dist_le_interp_of_forall (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
    {c c' : ℝ → X} {p q p' q' : X} (hc : IsSegment c p q) (hc' : IsSegment c' p' q') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (c t) (c' t) ≤ (1 - t) * dist p p' + t * dist q q' := by
  set R := dist p q + dist p p' + dist p' q' + 1 with hR
  have hm : ∀ {d : ℝ → X} {a b : X}, IsSegment d a b → dist p a + dist a b < R →
      MapsTo d (Icc 0 1) (ball p R) := fun {d a b} hd h s hs => by
    have h' := dist_triangle p a (d s)
    rw [hd.dist_left hs] at h'
    rw [mem_ball, dist_comm]
    linarith [mul_le_of_le_one_left (dist_nonneg (x := a) (y := b)) hs.2]
  refine (hX p R (by positivity)).dist_le_interp hc hc' (hm hc ?_) (hm hc' ?_) ht
  · rw [dist_self, hR]
    linarith [dist_nonneg (x := p) (y := p'), dist_nonneg (x := p') (y := q')]
  · rw [hR]; linarith [dist_nonneg (x := p) (y := q)]

/-- The image of a segment under an isometry is a segment. -/
theorem IsSegment.map {c : ℝ → X} {p q : X} (h : IsSegment c p q) (m : X ≃ᵢ X) :
    IsSegment (fun t => m (c t)) (m p) (m q) where
  zero := congrArg m h.zero
  one := congrArg m h.one
  dist_eq s hs t ht := by rw [m.dist_eq, m.dist_eq, h.dist_eq s hs t ht]

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {c c' : ℝ → X} {u p q : X}
include hX

/-- **Comparison of two sides**: the points at distance `s` from the common end. -/
theorem cosh_dist_le_triangle (hc : IsSegment c u p) (hc' : IsSegment c' u q) {s : ℝ}
    (hs : 0 ≤ s) (hsp : s ≤ dist u p) (hsq : s ≤ dist u q) (hp : 0 < dist u p)
    (hq : 0 < dist u q) :
    (cosh (dist (c (s / dist u p)) (c' (s / dist u q))) - 1) *
        (sinh (dist u p) * sinh (dist u q)) ≤
      sinh s ^ 2 * (cosh (dist p q) - cosh (dist u p - dist u q)) := by
  set a := dist u p with ha
  set b := dist u q with hb
  have ht : s / a ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hp).2 hsp⟩
  have ht' : s / b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hq).2 hsq⟩
  have h1 := below_of_forall hX hc (c' (s / b)) (s / a) ht
  have h2 := below_of_forall hX hc' p (s / b) ht'
  rw [hc.zero, hc.one, dist_comm (c' (s / b)) (c (s / a)), dist_comm (c' (s / b)) u,
    hc'.dist_left ht', dist_comm (c' (s / b)) p, ← ha, ← hb, sub_mul, one_mul,
    div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne'] at h1
  rw [hc'.zero, hc'.one, dist_comm p u, ← ha, ← hb, sub_mul, one_mul,
    div_mul_cancel₀ _ hq.ne'] at h2
  have hsa : 0 ≤ sinh s := sinh_nonneg_iff.2 hs
  have h3 := mul_le_mul_of_nonneg_right h1 (sinh_nonneg_iff.2 hq.le)
  have h4 := mul_le_mul_of_nonneg_left h2 hsa
  rw [sinh_sub] at h3 h4
  have e : cosh s ^ 2 = sinh s ^ 2 + 1 := cosh_sq s
  rw [cosh_sub]
  have e' : (sinh a * cosh s - cosh a * sinh s) * cosh s * sinh b +
      ((sinh b * cosh s - cosh b * sinh s) * cosh a + sinh s * cosh (dist p q)) * sinh s =
      sinh a * sinh b + sinh s ^ 2 * (cosh (dist p q) - (cosh a * cosh b - sinh a * sinh b)) := by
    linear_combination (sinh a * sinh b) * e
  linarith [e']

/-- The displacement form of the comparison. -/
theorem sinh_sq_dist_le_triangle (hc : IsSegment c u p) (hc' : IsSegment c' u q) {s : ℝ}
    (hs : 0 ≤ s) (hsp : s ≤ dist u p) (hsq : s ≤ dist u q) (hp : 0 < dist u p)
    (hq : 0 < dist u q) :
    sinh (dist (c (s / dist u p)) (c' (s / dist u q)) / 2) ^ 2 *
        (sinh (dist u p) * sinh (dist u q)) ≤ sinh s ^ 2 * sinh (dist p q / 2) ^ 2 := by
  have h := cosh_dist_le_triangle hX hc hc' hs hsp hsq hp hq
  have e : ∀ x : ℝ, cosh x - 1 = 2 * sinh (x / 2) ^ 2 := fun x => by
    have := cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, cosh_sq] at this
    linarith
  have h1 := mul_le_mul_of_nonneg_left (one_le_cosh (dist u p - dist u q)) (sq_nonneg (sinh s))
  rw [e] at h
  have h2 : sinh s ^ 2 * (cosh (dist p q) - 1) = 2 * (sinh s ^ 2 * sinh (dist p q / 2) ^ 2) := by
    rw [e]; ring
  linarith

/-- **Thin triangles**: up to the Gromov product two sides stay within distance `1`. -/
theorem dist_le_one_of_le_product (hc : IsSegment c u p) (hc' : IsSegment c' u q) {s : ℝ}
    (hs : 0 ≤ s) (hsk : s ≤ (dist u p + dist u q - dist p q) / 2) :
    dist (c (s / dist u p)) (c' (s / dist u q)) ≤ 1 := by
  set a := dist u p with ha
  set b := dist u q with hb
  set k := (a + b - dist p q) / 2 with hk
  have hka : k ≤ a := by linarith [dist_triangle u p q]
  have hkb : k ≤ b := by linarith [dist_triangle u q p, dist_comm p q]
  rcases hs.eq_or_lt with rfl | hs'
  · simp [hc.zero, hc'.zero]
  have hpa : 0 < a := hs'.trans_le (hsk.trans hka)
  have hqb : 0 < b := hs'.trans_le (hsk.trans hkb)
  have h := cosh_dist_le_triangle hX hc hc' hs (hsk.trans hka) (hsk.trans hkb) hpa hqb
  have e : cosh (dist p q) - cosh (a - b) = 2 * (sinh (a - k) * sinh (b - k)) := by
    have e1 : dist p q = (a - k) + (b - k) := by rw [hk]; ring
    have e2 : a - b = (a - k) - (b - k) := by ring
    rw [e1, e2, cosh_add, cosh_sub (a - k)]
    ring
  have half : ∀ x : ℝ, k ≤ x → 2 * (sinh s * sinh (x - k)) ≤ sinh x := fun x hx => by
    have h1 : sinh s * sinh (x - k) ≤ sinh k * sinh (x - k) :=
      mul_le_mul_of_nonneg_right (sinh_le_sinh.2 hsk) (sinh_nonneg_iff.2 (sub_nonneg.2 hx))
    have h2 : 2 * (sinh k * sinh (x - k)) = cosh x - cosh (x - 2 * k) := by
      rw [show x = k + (x - k) by ring, cosh_add,
        show k + (x - k) - 2 * k = (x - k) - k by ring, cosh_sub (x - k)]
      ring_nf
    have h3 : cosh x - 1 ≤ sinh x := by
      have := cosh_sub_sinh x
      have h4 : exp (-x) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (hs.trans (hsk.trans hx)))
      linarith
    linarith [one_le_cosh (x - 2 * k)]
  rw [e] at h
  have hsa : 0 < sinh a := sinh_pos_iff.2 hpa
  have hsb : 0 < sinh b := sinh_pos_iff.2 hqb
  have h5 := mul_le_mul (half a hka) (half b hkb)
    (mul_nonneg zero_le_two (mul_nonneg (sinh_nonneg_iff.2 hs)
      (sinh_nonneg_iff.2 (sub_nonneg.2 hkb)))) hsa.le
  have h6 : cosh (dist (c (s / a)) (c' (s / b))) - 1 ≤ 1 / 2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hsa hsb)
    linarith
  have h7 : (3 : ℝ) / 2 ≤ cosh 1 := by
    rw [cosh_eq]
    nlinarith [quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1), add_one_le_exp (-1 : ℝ),
      exp_one_gt_d9, exp_pos (-1 : ℝ), exp_neg (1 : ℝ), exp_one_lt_d9,
      mul_inv_cancel₀ (exp_pos (1 : ℝ)).ne']
  have h8 := (cosh_le_cosh (x := dist (c (s / a)) (c' (s / b))) (y := 1)).1 (by linarith)
  rwa [abs_of_nonneg dist_nonneg, abs_one] at h8

/-- **Height over a moved point**: on a segment from a point moved at most `ε`, a point moved at
least `τ` lies at most `log (8 sinh (M / 2) / τ)` (or `1`) below an end moved at most `M`. -/
theorem height_le (m : X ≃ᵢ X) (hc : IsSegment c u p) {t τ ε M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hε : dist u (m u) ≤ ε) (hετ : 4 * ε ≤ τ) (hε1 : ε ≤ 1 / 2) (hτ0 : 0 < τ)
    (hτ : τ ≤ dist (c t) (m (c t))) (hM : dist p (m p) ≤ M) :
    (1 - t) * dist u p ≤ max 1 (log (8 * sinh (M / 2) / τ)) := by
  by_contra hlt
  rw [not_le, max_lt_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  set D := dist u p with hD
  set s := t * D with hs
  have hs0 : 0 ≤ s := mul_nonneg ht.1 dist_nonneg
  set D' := dist u (m p) with hD'
  have hDD : |D - D'| ≤ ε := by
    rw [hD, hD', ← m.dist_eq u p]
    exact (abs_dist_sub_le _ _ _).trans (by rwa [dist_comm])
  have hDs : D = s + (1 - t) * D := by rw [hs]; ring
  obtain ⟨hd1, hd2⟩ := abs_le.1 hDD
  have hsD' : s + ((1 - t) * D - 1 / 2) ≤ D' := by linarith
  have hDpos : 0 < D := by linarith
  have hD'pos : 0 < D' := by linarith
  obtain ⟨c', hc'⟩ := exists_segment_of_forall hX u (m p)
  have htr := sinh_sq_dist_le_triangle hX hc hc' hs0 (by linarith) (by linarith) hDpos hD'pos
  rw [show s / D = t by rw [hs, mul_div_assoc, div_self hDpos.ne', mul_one]] at htr
  have htD' : s / D' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hD'pos).2 (by linarith)⟩
  have hconv := dist_le_interp_of_forall hX (hc.map m) hc' ht
  rw [dist_self, mul_zero, add_zero, dist_comm (m u)] at hconv
  have hpar : dist (c' t) (c' (s / D')) ≤ ε := by
    rw [hc'.dist_eq t ht _ htD', ← hD', ← abs_of_pos hD'pos, ← abs_mul, sub_mul, abs_of_pos hD'pos,
      div_mul_cancel₀ _ hD'pos.ne', hs, ← mul_sub, abs_mul, abs_of_nonneg ht.1, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hDD
  set d := dist (c t) (c' (s / D'))
  have hε0 : 0 ≤ ε := dist_nonneg.trans hε
  have hd : τ ≤ d + 2 * ε := by
    have h3 := dist_triangle4 (c t) (c' (s / D')) (c' t) (m (c t))
    rw [dist_comm (c' (s / D')) (c' t), dist_comm (c' t) (m (c t))] at h3
    linarith [(mul_le_of_le_one_left (dist_nonneg (x := u) (y := m u)) (by linarith [ht.1] :
      1 - t ≤ 1))]
  have hsh : τ / 4 ≤ sinh (d / 2) :=
    le_trans (by linarith) (self_le_sinh_iff.2 (by linarith [dist_nonneg (x := c t) (y := c' (s / D'))]))
  have grow : ∀ r : ℝ, 0 ≤ r → exp r * sinh s ≤ sinh (s + r) := fun r hr => by
    rw [sinh_add, ← cosh_add_sinh]
    nlinarith [sinh_nonneg_iff.2 hr, sinh_nonneg_iff.2 hs0, sinh_lt_cosh s, cosh_pos r,
      mul_le_mul_of_nonneg_left (sinh_lt_cosh s).le (sinh_nonneg_iff.2 hr)]
  have g1 : exp ((1 - t) * D) * sinh s ≤ sinh D := (grow _ (by linarith)).trans_eq (by rw [← hDs])
  have g2 : exp ((1 - t) * D - 1 / 2) * sinh s ≤ sinh D' :=
    (grow _ (by linarith)).trans (sinh_le_sinh.2 hsD')
  have hpos : 0 < sinh D * sinh D' := mul_pos (sinh_pos_iff.2 hDpos) (sinh_pos_iff.2 hD'pos)
  have hMs : sinh (dist p (m p) / 2) ≤ sinh (M / 2) := sinh_le_sinh.2 (by linarith)
  have hkey : (τ / 4) ^ 2 * (sinh D * sinh D') ≤ sinh s ^ 2 * sinh (M / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hsh 2) hpos.le).trans
      (htr.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sinh_nonneg_iff.2 (by positivity)) hMs 2) (sq_nonneg _)))
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', sinh_zero, zero_pow two_ne_zero, zero_mul] at hkey
    nlinarith [mul_pos (pow_pos hτ0 2) hpos]
  have hss : 0 < sinh s := sinh_pos_iff.2 hs'
  have g3 : exp ((1 - t) * D) * exp ((1 - t) * D - 1 / 2) * sinh s ^ 2 ≤ sinh D * sinh D' := by
    refine le_trans (le_of_eq ?_) (mul_le_mul g1 g2 (by positivity) (sinh_pos_iff.2 hDpos).le)
    ring
  have g4 : (τ / 4) ^ 2 * (exp ((1 - t) * D) * exp ((1 - t) * D - 1 / 2)) ≤ sinh (M / 2) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hss 2)
    linarith [mul_le_mul_of_nonneg_left g3 (sq_nonneg (τ / 4))]
  have g5 : exp ((1 - t) * D) / 4 ≤ exp ((1 - t) * D - 1 / 2) := by
    rw [exp_sub, div_le_div_iff_of_pos_left (exp_pos _) (by norm_num) (exp_pos _)]
    linarith [exp_one_lt_d9, exp_le_exp.2 (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
  have hsM : 0 ≤ sinh (M / 2) := sinh_nonneg_iff.2 (by linarith [dist_nonneg (x := p) (y := m p)])
  have g6 : (exp ((1 - t) * D) * τ) ^ 2 ≤ (8 * sinh (M / 2)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left g5 (mul_nonneg (sq_nonneg (τ / 4)) (exp_pos ((1 - t) * D)).le)]
  have g7 := (pow_le_pow_iff_left₀ (mul_nonneg (exp_pos _).le hτ0.le)
    (mul_nonneg (by norm_num) hsM) two_ne_zero).1 g6
  rw [← le_div_iff₀ hτ0] at g7
  rcases hsM.eq_or_lt with hz | hz
  · rw [← hz, mul_zero, zero_div] at g7
    linarith [exp_pos ((1 - t) * D)]
  rw [← le_log_iff_exp_le (by positivity)] at g7
  linarith

end HypConvex
