/-
Metric balls of curvature at most `-1`.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Model
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Balls of curvature at most `-1`

A ball is *hyperbolically convex* if any two of its points are joined in it by a segment and the
hyperbolic cosine of the distance to each of its points lies, along each segment, below the
interpolation by `sinh`.  This is the comparison with triangles of the hyperbolic plane.

## Main results

* `HypConvex.IsHypBall.dist_le_interp`: the distance of two segments is convex.
* `HypConvex.IsHypBall.mono`, `HypConvex.exists_uniform_isHypBall`: smaller balls.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- `c` runs from `p` to `q` on `[0, 1]` with constant speed, preserving distances up to it. -/
structure IsSegment (c : ℝ → X) (p q : X) : Prop where
  zero : c 0 = p
  one : c 1 = q
  dist_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (c s) (c t) = |s - t| * dist p q

/-- `cosh` of the distance from `z` lies along `c`, of length `L`, below the interpolation of the
values at the ends by `sinh`. -/
def Below (z : X) (c : ℝ → X) (L : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, cosh (dist z (c t)) * sinh L ≤
    sinh ((1 - t) * L) * cosh (dist z (c 0)) + sinh (t * L) * cosh (dist z (c 1))

/-- A ball with segments along which the distance to its points is hyperbolically convex. -/
structure IsHypBall (x : X) (r : ℝ) : Prop where
  pos : 0 < r
  segment : ∀ p ∈ ball x r, ∀ q ∈ ball x r,
    ∃ c, IsSegment c p q ∧ MapsTo c (Icc 0 1) (ball x r)
  below : ∀ {c : ℝ → X} {p q z : X}, IsSegment c p q → MapsTo c (Icc 0 1) (ball x r) →
    z ∈ ball x r → Below z c (dist p q)

/-- `sinh` is superadditive on nonnegative numbers. -/
theorem sinh_add_sinh_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : sinh a + sinh b ≤ sinh (a + b) := by
  rw [sinh_add]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_cosh b) (sinh_nonneg_iff.2 ha),
    mul_le_mul_of_nonneg_right (one_le_cosh a) (sinh_nonneg_iff.2 hb)]

variable {c c' : ℝ → X} {p q p' q' z x : X} {r : ℝ}

namespace IsSegment

variable (h : IsSegment c p q)
include h

/-- The distance from the first point. -/
theorem dist_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist p (c t) = t * dist p q := by
  rw [← h.zero, h.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1,
    h.zero]

/-- The distance to the last point. -/
theorem dist_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (c t) q = (1 - t) * dist p q := by
  rw [← h.one, h.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 ht.2), h.one]

/-- A segment is continuous. -/
theorem continuousOn : ContinuousOn c (Icc 0 1) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (dist p q).toNNReal) fun s hs t ht => ?_).continuousOn
  rw [h.dist_eq s hs t ht, Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]

/-- The segment run backwards. -/
theorem reverse : IsSegment (fun t => c (1 - t)) q p where
  zero := by simp [h.one]
  one := by simp [h.zero]
  dist_eq s hs t ht := by
    rw [h.dist_eq _ ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ _
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, dist_comm p, sub_sub_sub_cancel_left, abs_sub_comm]

/-- A part of a segment is a segment. -/
theorem part {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsSegment (fun t => c (a + t * (b - a))) (c a) (c b) where
  zero := by simp
  one := by simp
  dist_eq s hs t ht := by
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu => by
      constructor
      · nlinarith [mul_nonneg hu.1 hb.1, mul_nonneg (sub_nonneg.2 hu.2) ha.1]
      · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hb.2),
          mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ha.2)]
    rw [h.dist_eq _ (hm s hs) _ (hm t ht), h.dist_eq a ha b hb,
      show a + s * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring, abs_mul,
      abs_sub_comm a b, mul_assoc]

end IsSegment

/-- The interpolation is at most the larger end value. -/
theorem Below.dist_le_max (h : Below z c (dist p q)) (hc : IsSegment c p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : dist z (c t) ≤ max (dist z p) (dist z q) := by
  rcases eq_or_ne (dist p q) 0 with h0 | h0
  · have e : p = c t := dist_eq_zero.1 (by rw [hc.dist_left ht, h0, mul_zero])
    rw [← e]
    exact le_max_left _ _
  have hL : 0 < sinh (dist p q) := sinh_pos_iff.2 (lt_of_le_of_ne dist_nonneg (Ne.symm h0))
  have h' := h t ht
  rw [hc.zero, hc.one] at h'
  have hsum := sinh_add_sinh_le (mul_nonneg (sub_nonneg.2 ht.2) (dist_nonneg (x := p) (y := q)))
    (mul_nonneg ht.1 (dist_nonneg (x := p) (y := q)))
  rw [← add_mul, sub_add_cancel, one_mul] at hsum
  set M := max (dist z p) (dist z q) with hM
  have hM0 : 0 ≤ M := dist_nonneg.trans (le_max_left _ _)
  have e₁ : cosh (dist z p) ≤ cosh M := cosh_le_cosh.2 <| by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hM0]; exact le_max_left _ _
  have e₂ : cosh (dist z q) ≤ cosh M := cosh_le_cosh.2 <| by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hM0]; exact le_max_right _ _
  have e₃ : cosh (dist z (c t)) * sinh (dist p q) ≤ cosh M * sinh (dist p q) := by
    nlinarith [mul_le_mul_of_nonneg_left e₁ (sinh_nonneg_iff.2
      (mul_nonneg (sub_nonneg.2 ht.2) (dist_nonneg (x := p) (y := q)))),
      mul_le_mul_of_nonneg_left e₂ (sinh_nonneg_iff.2 (mul_nonneg ht.1 (dist_nonneg (x := p) (y := q)))),
      mul_le_mul_of_nonneg_left hsum (cosh_pos M).le]
  have e₄ := cosh_le_cosh.1 (le_of_mul_le_mul_right e₃ hL)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hM0] at e₄

/-- The inequality of the interpolation at the midpoint. -/
theorem Below.half (h : Below z c (dist p q)) (hc : IsSegment c p q) :
    2 * cosh (dist p q / 2) * cosh (dist z (c (1 / 2))) ≤
      cosh (dist z p) + cosh (dist z q) := by
  rcases eq_or_ne (dist p q) 0 with h0 | h0
  · have e : p = c (1 / 2) :=
      dist_eq_zero.1 (by rw [hc.dist_left ⟨by norm_num, by norm_num⟩, h0, mul_zero])
    rw [h0, zero_div, cosh_zero, ← e, ← dist_eq_zero.1 h0]
    linarith
  have hL : 0 < sinh (dist p q / 2) :=
    sinh_pos_iff.2 (half_pos (lt_of_le_of_ne dist_nonneg (Ne.symm h0)))
  have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hc.zero, hc.one, show (1 - 1 / 2 : ℝ) * dist p q = dist p q / 2 by ring,
    show (1 / 2 : ℝ) * dist p q = dist p q / 2 by ring] at h'
  have e : sinh (dist p q) = 2 * sinh (dist p q / 2) * cosh (dist p q / 2) := by
    rw [← sinh_two_mul]; ring_nf
  rw [e] at h'
  exact le_of_mul_le_mul_right (by linarith [h']) hL

/-- A continuous function below its midpoint means lies below its chord. -/
theorem le_chord_of_midpoint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmid : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ h > 0, t - h ∈ Icc (0 : ℝ) 1 ∧ t + h ∈ Icc (0 : ℝ) 1 ∧
      2 * f t ≤ f (t - h) + f (t + h)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ (1 - t) * f 0 + t * f 1 := by
  have h := nonpos_of_midpoint (g := fun s => f s - ((1 - s) * f 0 + s * f 1))
    (hf.sub (Continuous.continuousOn (by fun_prop))) (le_of_eq (by ring)) (le_of_eq (by ring))
    (fun s hs _ => ?_) ht
  · linarith
  obtain ⟨d, hd, hl, hr, hle⟩ := hmid s hs
  exact ⟨d, hd, hl, hr, by linarith⟩

namespace IsHypBall

variable (hB : IsHypBall x r)
include hB

/-- The segment joining the midpoints of two sides of a triangle is at most half the third. -/
theorem dist_half_le (hc : IsSegment c p q) (hc' : IsSegment c' p q')
    (hm : MapsTo c (Icc 0 1) (ball x r)) (hm' : MapsTo c' (Icc 0 1) (ball x r)) :
    dist (c (1 / 2)) (c' (1 / 2)) ≤ dist q q' / 2 := by
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq : q ∈ ball x r := hc.one ▸ hm (right_mem_Icc.2 zero_le_one)
  have h₁ := (hB.below hc hm (hm' hh)).half hc
  have h₂ := (hB.below hc' hm' hq).half hc'
  rw [dist_comm _ p, hc'.dist_left hh, dist_comm (c' (1 / 2)) q,
    show (1 / 2 : ℝ) * dist p q' = dist p q' / 2 by ring] at h₁
  set A := dist p q / 2 with hA
  set B := dist p q' / 2 with hBd
  set l := dist q q' / 2 with hl
  have tri : |A - B| ≤ l ∧ l ≤ A + B := by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · linarith [dist_triangle p q q']
    · linarith [dist_triangle p q' q, dist_comm q' q]
    · linarith [dist_triangle q p q', dist_comm q p]
  have e2 : ∀ u : ℝ, cosh (2 * u) = 2 * cosh u ^ 2 - 1 := fun u => by
    rw [cosh_two_mul]; linarith [cosh_sq_sub_sinh_sq u]
  rw [dist_comm q p, show dist p q = 2 * A by rw [hA]; ring,
    show dist q q' = 2 * l by rw [hl]; ring, e2, e2] at h₂
  have k₁ : cosh l ≤ cosh (A + B) := cosh_le_cosh.2 <| by
    rw [abs_of_nonneg (by positivity : 0 ≤ l), abs_of_nonneg (by positivity : 0 ≤ A + B)]
    exact tri.2
  have k₂ : cosh (A - B) ≤ cosh l :=
    cosh_le_cosh.2 (tri.1.trans_eq (abs_of_nonneg (by positivity)).symm)
  rw [cosh_add] at k₁
  rw [cosh_sub] at k₂
  have key : 2 * (cosh l ^ 2 + cosh A ^ 2 + cosh B ^ 2 - 1) ≤ 4 * cosh A * cosh B * cosh l := by
    nlinarith [mul_nonneg (sub_nonneg.2 k₁) (sub_nonneg.2 k₂), cosh_sq A, cosh_sq B]
  have h3 : 4 * cosh A * cosh B * cosh (dist (c (1 / 2)) (c' (1 / 2))) ≤
      4 * cosh A * cosh B * cosh l := by
    rw [dist_comm (c' _)] at h₁
    nlinarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg zero_le_two (cosh_pos B).le)]
  have h4 := cosh_le_cosh.1 (le_of_mul_le_mul_left h3 (by positivity))
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity : 0 ≤ l)] at h4

/-- The distance of two segments is convex. -/
theorem dist_le_interp (hc : IsSegment c p q) (hc' : IsSegment c' p' q')
    (hm : MapsTo c (Icc 0 1) (ball x r)) (hm' : MapsTo c' (Icc 0 1) (ball x r)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (c t) (c' t) ≤ (1 - t) * dist p p' + t * dist q q' := by
  have key : ∀ {u v : ℝ → X} {a b a' b' : X}, IsSegment u a b → IsSegment v a' b' →
      MapsTo u (Icc 0 1) (ball x r) → MapsTo v (Icc 0 1) (ball x r) →
      dist (u (1 / 2)) (v (1 / 2)) ≤ (dist a a' + dist b b') / 2 := by
    intro u v a b a' b' hu hv hmu hmv
    obtain ⟨w, hw, hmw⟩ := hB.segment a (hu.zero ▸ hmu (left_mem_Icc.2 zero_le_one)) b'
      (hv.one ▸ hmv (right_mem_Icc.2 zero_le_one))
    have h1 := hB.dist_half_le hu hw hmu hmw
    have hrev : ∀ {u : ℝ → X}, MapsTo u (Icc 0 1) (ball x r) →
        MapsTo (fun t => u (1 - t)) (Icc 0 1) (ball x r) :=
      fun hu s hs => hu ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    have h2 := hB.dist_half_le hw.reverse hv.reverse (hrev hmw) (hrev hmv)
    norm_num at h1 h2 ⊢
    linarith [dist_triangle (u (1 / 2)) (w (1 / 2)) (v (1 / 2))]
  have h := le_chord_of_midpoint (f := fun s => dist (c s) (c' s))
    (continuous_dist.comp_continuousOn (hc.continuousOn.prodMk hc'.continuousOn)) (fun s hs => ?_) ht
  · simpa [hc.zero, hc.one, hc'.zero, hc'.one] using h
  refine ⟨min s (1 - s), lt_min hs.1 (sub_pos.2 hs.2), ?_⟩
  have hl : s - min s (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left s (1 - s)], by linarith [hs.1, hs.2, lt_min hs.1 (sub_pos.2 hs.2)]⟩
  have hr : s + min s (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1, lt_min hs.1 (sub_pos.2 hs.2)], by linarith [min_le_right s (1 - s)]⟩
  refine ⟨hl, hr, ?_⟩
  have hin : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      s - min s (1 - s) + u * (s + min s (1 - s) - (s - min s (1 - s))) ∈ Icc (0 : ℝ) 1 :=
    fun u hu => by
      constructor <;> nlinarith [hl.1, hr.2, hu.1, hu.2, lt_min hs.1 (sub_pos.2 hs.2)]
  have := key (hc.part hl hr) (hc'.part hl hr) (fun u hu => hm (hin u hu))
    (fun u hu => hm' (hin u hu))
  rw [show s - min s (1 - s) + 1 / 2 * (s + min s (1 - s) - (s - min s (1 - s))) = s by ring] at this
  linarith

/-- A smaller ball is hyperbolically convex. -/
theorem mono {y : X} {s : ℝ} (hs : 0 < s) (hsub : ball y s ⊆ ball x r) : IsHypBall y s where
  pos := hs
  segment p hp q hq := by
    obtain ⟨c, hc, hm⟩ := hB.segment p (hsub hp) q (hsub hq)
    refine ⟨c, hc, fun t ht => ?_⟩
    rw [mem_ball, dist_comm]
    refine ((hB.below hc hm (hsub (mem_ball_self hs))).dist_le_max hc ht).trans_lt ?_
    exact max_lt (by rwa [dist_comm]) (by rwa [dist_comm])
  below hc hm hz := hB.below hc (hm.mono_right hsub) (hsub hz)

end IsHypBall

/-- A segment between points of the half ball stays in the ball. -/
theorem IsSegment.mapsTo_of_mem_half (hc : IsSegment c p q) (hp : p ∈ ball x (r / 2))
    (hq : q ∈ ball x (r / 2)) : MapsTo c (Icc 0 1) (ball x r) := fun t ht => by
  rw [mem_ball] at hp hq ⊢
  have h1 := dist_triangle (c t) p x
  have h2 := dist_triangle (c t) q x
  have h3 := dist_triangle_right p q x
  rw [dist_comm (c t) p, hc.dist_left ht] at h1
  rw [hc.dist_right ht] at h2
  rcases le_total t (1 / 2) with h | h
  · nlinarith [dist_nonneg (x := p) (y := q)]
  · nlinarith [dist_nonneg (x := p) (y := q)]

/-- About the points of a compact set the balls of one radius are hyperbolically convex. -/
theorem exists_uniform_isHypBall (h : ∀ x : X, ∃ r, IsHypBall x r) {K : Set X} (hK : IsCompact K) :
    ∃ ρ > 0, ∀ x ∈ K, IsHypBall x ρ := by
  choose r hr using h
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric hK (fun y : X => isOpen_ball (x := y) (ε := r y))
    fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hr y).pos⟩
  exact ⟨δ, hδ, fun x hx => let ⟨y, hy⟩ := hsub x hx; (hr y).mono hδ hy⟩

end HypConvex
