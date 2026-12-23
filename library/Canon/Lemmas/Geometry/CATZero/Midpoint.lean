/-
The midpoint form of the CAT(0) inequality.
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The midpoint form of the CAT(0) inequality

A set in a metric space in which midpoints exist and satisfy the inequality of Bruhat and Tits
has unique midpoints, convex distance, and the quadrilateral inequality for midpoints of
opposite sides that is used to pass from balls to the whole space.

## Main definitions

* `Metric.IsMidpoint m y z`: `m` is a midpoint of `y` and `z`.
* `Metric.HasGeodesics X`: any two points are joined by a geodesic of constant speed.
* `Metric.IsCATZeroSet s`: `s` has midpoints and satisfies the midpoint inequality.
* `Metric.IsLocalGeodesicOn γ v I`: `γ` is a local geodesic of constant speed `v` on `I`.

## Main results

* `Metric.IsCATZeroSet.dist_midpoint_midpoint_le`: the distance is convex.
* `Metric.IsCATZeroSet.sq_dist_midpoint_midpoint_le`: the midpoints of `a b` and `a' b'`
  satisfy the Euclidean bound with the difference of the lengths.
-/

open Set

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The point `m` is a midpoint of `y` and `z`. -/
def IsMidpoint (m y z : X) : Prop :=
  dist y m = dist y z / 2 ∧ dist m z = dist y z / 2

/-- The set `s` has midpoints, and for a midpoint `m` of `y` and `z` in it the distance to any
point of it is at most that to the midpoint in a Euclidean comparison triangle. -/
structure IsCATZeroSet (s : Set X) : Prop where
  exists_midpoint : ∀ y ∈ s, ∀ z ∈ s, ∃ m ∈ s, IsMidpoint m y z
  sq_dist_le : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ m ∈ s, IsMidpoint m y z →
    dist x m ^ 2 ≤ (dist x y ^ 2 + dist x z ^ 2) / 2 - dist y z ^ 2 / 4

/-- A metric space is geodesic: any two points are the ends of a curve on the unit interval of
constant speed whose speed is their distance. -/
def HasGeodesics (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (γ u) (γ w) = dist x y * |u - w|

/-- The curve `γ` has locally constant speed `v` and minimises on the set `I`: every time in `I`
has a neighbourhood in which distances are `v` times the differences of the times. -/
def IsLocalGeodesicOn (γ : ℝ → X) (v : ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ δ > 0, ∀ a ∈ I ∩ ball t δ, ∀ b ∈ I ∩ ball t δ, dist (γ a) (γ b) = v * |a - b|

theorem IsMidpoint.symm {m y z : X} (h : IsMidpoint m y z) : IsMidpoint m z y := by
  obtain ⟨h₁, h₂⟩ := h
  constructor
  · rw [dist_comm z m, dist_comm z y, h₂]
  · rw [dist_comm m y, dist_comm z y, h₁]

variable {s : Set X} (hs : IsCATZeroSet s) {a b a' b' m m' : X}
include hs

/-- The distance of two midpoints over a common corner is at most half the opposite side. -/
theorem IsCATZeroSet.dist_midpoint_le (ha : a ∈ s) (hb : b ∈ s) (hb' : b' ∈ s) (hm : m ∈ s)
    (hm' : m' ∈ s) (h : IsMidpoint m a b) (h' : IsMidpoint m' a b') :
    dist m m' ≤ dist b b' / 2 := by
  have h1 := hs.sq_dist_le m hm a ha b' hb' m' hm' h'
  have h2 := hs.sq_dist_le b' hb' a ha b hb m hm h
  rw [dist_comm m a, h.1] at h1
  rw [dist_comm b' a, dist_comm b' m] at h2
  nlinarith [dist_nonneg (x := m) (y := m'), dist_nonneg (x := b) (y := b'),
    dist_comm b' b]

/-- Midpoints are unique up to distance `0`. -/
theorem IsCATZeroSet.dist_eq_zero_of_isMidpoint (ha : a ∈ s) (hb : b ∈ s) (hm : m ∈ s)
    (hm' : m' ∈ s) (h : IsMidpoint m a b) (h' : IsMidpoint m' a b) : dist m m' = 0 := by
  have := hs.dist_midpoint_le ha hb hb hm hm' h h'
  rw [dist_self, zero_div] at this
  exact le_antisymm this dist_nonneg

/-- The distance between midpoints is at most the average of the distances of the ends. -/
theorem IsCATZeroSet.dist_midpoint_midpoint_le (ha : a ∈ s) (hb : b ∈ s) (ha' : a' ∈ s)
    (hb' : b' ∈ s) (hm : m ∈ s) (hm' : m' ∈ s) (h : IsMidpoint m a b)
    (h' : IsMidpoint m' a' b') : dist m m' ≤ (dist a a' + dist b b') / 2 := by
  obtain ⟨p, hp, hpm⟩ := hs.exists_midpoint a ha b' hb'
  have h1 := hs.dist_midpoint_le ha hb hb' hm hp h hpm
  have h2 := hs.dist_midpoint_le hb' ha ha' hp hm' hpm.symm h'.symm
  linarith [dist_triangle m p m', dist_comm a' a, dist_comm a a']

omit hs

/-- A continuous function on the unit interval that near every interior time is at most the
average of its values at equal lags lies below its chord. -/
theorem le_chord_of_locally_midpoint_convex {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ e : ℝ, 0 < e → e ≤ ε →
      f y ≤ (f (y - e) + f (y + e)) / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ (1 - t) * f 0 + t * f 1 := by
  set g : ℝ → ℝ := fun u => f u - ((1 - u) * f 0 + u * f 1)
  have hg : ContinuousOn g (Icc 0 1) := hf.sub (by fun_prop)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hg
  by_contra hlt
  have hpos : 0 < g x := lt_of_lt_of_le (sub_pos.2 (not_le.1 hlt)) (hmax ht)
  set S := Icc (0 : ℝ) 1 ∩ g ⁻¹' {g x}
  have hS : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨y, ⟨hy, hgy⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hS inter_subset_left).exists_isMinOn ⟨x, hx, rfl⟩
      continuousOn_id
  have hy0 : 0 < y ∧ y < 1 := by
    constructor <;> by_contra hc
    · have : y = 0 := le_antisymm (not_lt.1 hc) hy.1
      simp [g, this] at hgy
      linarith
    · have : y = 1 := le_antisymm hy.2 (not_lt.1 hc)
      simp [g, this] at hgy
      linarith
  obtain ⟨ε, hε, hmid'⟩ := h y hy0
  set e := min ε (min y (1 - y))
  have he : 0 < e := lt_min hε (lt_min hy0.1 (by linarith))
  have he' := (min_le_right ε (min y (1 - y))).trans (min_le_left _ _)
  have he'' := (min_le_right ε (min y (1 - y))).trans (min_le_right _ _)
  have hu : y - e ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw : y + e ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid := hmid' e he (min_le_left _ _)
  have hgu : g (y - e) < g x := lt_of_le_of_ne (hmax hu) fun he' => by
    have := hmin (a := y - e) ⟨hu, he'⟩
    simp only [id_eq] at this
    exact absurd this (by simp [he])
  have hgw : g (y + e) ≤ g x := hmax hw
  have : g y = g x := hgy
  simp only [g] at this hgu hgw ⊢
  linarith

/-- A continuous function on the unit interval that is convex at midpoints lies below its
chord. -/
theorem le_chord_of_midpoint_convex {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, f ((u + w) / 2) ≤ (f u + f w) / 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ (1 - t) * f 0 + t * f 1 :=
  le_chord_of_locally_midpoint_convex hf (fun y hy => ⟨min y (1 - y),
    lt_min hy.1 (sub_pos.2 hy.2), fun e he hle => by
      have h1 := hle.trans (min_le_left _ _)
      have h2 := hle.trans (min_le_right _ _)
      have := h (y - e) ⟨by linarith, by linarith [hy.2]⟩ (y + e)
        ⟨by linarith [hy.1], by linarith⟩
      rwa [show (y - e + (y + e)) / 2 = y by ring] at this⟩) ht

/-- The midpoint inequality along a geodesic of constant speed in the set. -/
theorem IsCATZeroSet.sq_dist_geodesic_le (hs : IsCATZeroSet s) {x : X} (hx : x ∈ s) {γ : ℝ → X}
    {L : ℝ} (hL : 0 ≤ L) (hγs : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ s)
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (γ u) (γ w) = L * |u - w|)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) ^ 2 ≤
      (1 - t) * dist x (γ 0) ^ 2 + t * dist x (γ 1) ^ 2 - t * (1 - t) * L ^ 2 := by
  have hc : ContinuousOn γ (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u hu w hw => ?_).continuousOn
    rw [hγ u hu w hw, Real.dist_eq]
    rfl
  have := le_chord_of_midpoint_convex (f := fun u => dist x (γ u) ^ 2 - L ^ 2 * u ^ 2)
    (by fun_prop) ?_ ht
  · linear_combination this
  · intro u hu w hw
    have hm : (u + w) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩
    have hmid : IsMidpoint (γ ((u + w) / 2)) (γ u) (γ w) := by
      constructor
      · rw [hγ _ hu _ hm, hγ _ hu _ hw, show u - (u + w) / 2 = (u - w) / 2 by ring, abs_div,
          abs_two]
        ring
      · rw [hγ _ hm _ hw, hγ _ hu _ hw, show (u + w) / 2 - w = (u - w) / 2 by ring, abs_div,
          abs_two]
        ring
    have := hs.sq_dist_le x hx _ (hγs u hu) _ (hγs w hw) _ (hγs _ hm) hmid
    rw [hγ u hu w hw, mul_pow, sq_abs] at this
    linear_combination this

/-- In a quadrilateral with a geodesic diagonal the squares of the diagonals are at most the
squares of one pair of opposite sides and twice the product of the other pair. -/
theorem IsCATZeroSet.sq_dist_add_sq_dist_le (hs : IsCATZeroSet s) (hb : b ∈ s) (ha' : a' ∈ s)
    {γ : ℝ → X} (hγs : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ s) (hγ0 : γ 0 = a)
    (hγ1 : γ 1 = b')
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      dist (γ u) (γ w) = dist a b' * |u - w|) :
    dist a b' ^ 2 + dist b a' ^ 2 ≤
      dist a a' ^ 2 + dist b b' ^ 2 + 2 * dist a b * dist a' b' := by
  set P := dist a b
  set Q := dist a' b'
  have key : ∀ t : ℝ, 0 < t → t < 1 → dist a b' ^ 2 + dist b a' ^ 2 ≤
      dist a a' ^ 2 + dist b b' ^ 2 + (1 - t) / t * P ^ 2 + t / (1 - t) * Q ^ 2 := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
    have e1 := hs.sq_dist_geodesic_le hb dist_nonneg hγs hγ ht
    have e2 := hs.sq_dist_geodesic_le ha' dist_nonneg hγs hγ ht
    rw [hγ0, hγ1, dist_comm b a] at e1
    rw [hγ0, hγ1, dist_comm a' a] at e2
    have e3 := pow_le_pow_left₀ dist_nonneg (dist_triangle_right b a' (γ t)) 2
    have h1' : 0 < 1 - t := sub_pos.2 h1
    have e4 : (dist b (γ t) + dist a' (γ t)) ^ 2 ≤
        dist b (γ t) ^ 2 / t + dist a' (γ t) ^ 2 / (1 - t) := by
      rw [div_add_div _ _ h0.ne' h1'.ne', le_div_iff₀ (mul_pos h0 h1')]
      nlinarith [sq_nonneg ((1 - t) * dist b (γ t) - t * dist a' (γ t))]
    have e5 := div_le_div_of_nonneg_right e1 h0.le
    have e6 := div_le_div_of_nonneg_right e2 h1'.le
    have e7 := (e3.trans e4).trans (add_le_add e5 e6)
    refine le_of_le_of_eq (add_le_add_right e7 _) ?_
    field_simp
    ring
  have hlim : Filter.Tendsto (fun ε : ℝ => dist a a' ^ 2 + dist b b' ^ 2 +
      2 * (P + ε) * (Q + ε)) (nhdsWithin 0 (Ioi 0))
      (nhds (dist a a' ^ 2 + dist b b' ^ 2 + 2 * P * Q)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    simp
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  have hP : 0 < P + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  have hQ : 0 < Q + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  have hk := key ((P + ε) / (P + ε + (Q + ε))) (div_pos hP (add_pos hP hQ))
    ((div_lt_one (add_pos hP hQ)).2 (by linarith))
  have hS : P + ε + (Q + ε) ≠ 0 := (add_pos hP hQ).ne'
  rw [one_sub_div hS, add_sub_cancel_left, div_div_div_cancel_right₀ hS,
    div_div_div_cancel_right₀ hS] at hk
  have p1 : (Q + ε) / (P + ε) * P ^ 2 ≤ (Q + ε) / (P + ε) * (P + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (by linarith) 2) (div_pos hQ hP).le
  have p2 : (P + ε) / (Q + ε) * Q ^ 2 ≤ (P + ε) / (Q + ε) * (Q + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (by linarith) 2) (div_pos hP hQ).le
  have q1 : (Q + ε) / (P + ε) * (P + ε) ^ 2 = (P + ε) * (Q + ε) := by field_simp
  have q2 : (P + ε) / (Q + ε) * (Q + ε) ^ 2 = (P + ε) * (Q + ε) := by field_simp
  linarith

/-- The midpoints of `a b` and `a' b'` are at most as far apart as in the plane, when the
sides `a a'` and `b b'` are given and those two segments differ in length. -/
theorem IsCATZeroSet.sq_dist_midpoint_midpoint_le (hs : IsCATZeroSet s) (ha : a ∈ s) (hb : b ∈ s)
    (ha' : a' ∈ s) (hm : m ∈ s) (hm' : m' ∈ s) (h : IsMidpoint m a b)
    (h' : IsMidpoint m' a' b') {γ : ℝ → X} (hγs : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ s)
    (hγ0 : γ 0 = a) (hγ1 : γ 1 = b')
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      dist (γ u) (γ w) = dist a b' * |u - w|) :
    dist m m' ^ 2 ≤ (dist a a' ^ 2 + dist b b' ^ 2) / 2 - (dist a b - dist a' b') ^ 2 / 4 := by
  have hb' : b' ∈ s := hγ1 ▸ hγs 1 ⟨zero_le_one, le_rfl⟩
  have h1 := hs.sq_dist_le m hm a' ha' b' hb' m' hm' h'
  have h2 := hs.sq_dist_le a' ha' a ha b hb m hm h
  have h3 := hs.sq_dist_le b' hb' a ha b hb m hm h
  have h4 := hs.sq_dist_add_sq_dist_le hb ha' hγs hγ0 hγ1 hγ
  rw [dist_comm a' m, dist_comm a' a, dist_comm a' b] at h2
  rw [dist_comm b' m, dist_comm b' a, dist_comm b' b] at h3
  nlinarith

end Metric
