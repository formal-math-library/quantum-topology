import Canon.Lemmas.GarsideBaxter.CATZero.Local

/-!
# Balls with the midpoint inequality

If the points of an open ball are joined by geodesics and satisfy the midpoint inequality, the
concentric ball of a third of the radius is convex. As a space of its own it is geodesic with the
midpoint inequality, and midpoints of its points are unique in the whole space.

* `GarsideBaxter.CATZero.IsCNBall`: the hypothesis on the ball.
* `GarsideBaxter.CATZero.IsCNBall.isMidpointCN`: the small ball as a space.
* `GarsideBaxter.CATZero.IsCNBall.map`: transport along a local isometry.
-/

open Set EMetric Metric

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] {γ γ' : ℝ → X} {L ρ : ℝ} {c x y z m n a b a' b' : X}

/-- The points of `ball c ρ` are joined by geodesics and satisfy the midpoint inequality. -/
structure IsCNBall (c : X) (ρ : ℝ) : Prop where
  /-- Points of the ball are joined by geodesics. -/
  exists_geodesic : ∀ x ∈ Metric.ball c ρ, ∀ y ∈ Metric.ball c ρ,
    ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y
  /-- The midpoint inequality for points of the ball. -/
  sq_dist_geodesic_mid_le : ∀ z ∈ Metric.ball c ρ, ∀ x ∈ Metric.ball c ρ,
    ∀ y ∈ Metric.ball c ρ, ∀ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y →
      dist z (γ (L / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - L ^ 2 / 4

namespace IsCNBall

variable (h : IsCNBall c ρ)
include h

/-- Geodesics between points of the small ball stay in it. -/
theorem geodesic_mem (hγ : IsGeodesic γ L x y) (hx : x ∈ Metric.ball c (ρ / 3))
    (hy : y ∈ Metric.ball c (ρ / 3)) {s : ℝ} (hs : s ∈ Icc 0 L) :
    γ s ∈ Metric.ball c (ρ / 3) := by
  rw [Metric.mem_ball'] at hx hy ⊢
  have hL : L < 2 * ρ / 3 := by
    linarith [length_eq_dist hγ, dist_triangle_left x y c]
  have hcx := dist_nonneg (x := c) (y := x)
  have hin : ∀ u ∈ Icc 0 L, γ u ∈ Metric.ball c ρ := fun u hu => by
    rw [Metric.mem_ball']
    linarith [dist_triangle c x (γ u), dist_left_geodesic hγ hu, hu.2]
  have key := le_chord_sub_of_local_midpoint (g := fun u => dist c (γ u) ^ 2)
    ((continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_geodesic hγ))).pow 2)
    (fun u _ => ⟨1, one_pos, fun k hk hku huk => ?_⟩) hs
  · simp only [hγ.2.1, hγ.2.2.1] at key
    have ht : 0 ≤ s / L ∧ s / L ≤ 1 := ⟨div_nonneg hs.1 hγ.1, div_le_one_of_le₀ hs.2 hγ.1⟩
    have hx2 : dist c x ^ 2 < (ρ / 3) ^ 2 := pow_lt_pow_left₀ hx hcx two_ne_zero
    have hy2 : dist c y ^ 2 < (ρ / 3) ^ 2 := pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    have hq : 0 ≤ s / L * (1 - s / L) * L ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg L)
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1] at key
      linarith
    · linarith [mul_lt_mul_of_pos_left hx2 (sub_pos.2 h1),
        mul_le_mul_of_nonneg_left hy2.le ht.1]
  have := h.sq_dist_geodesic_mid_le c (Metric.mem_ball_self (by linarith)) _
    (hin _ ⟨sub_nonneg.2 hku, by linarith [hk.1]⟩) _ (hin _ ⟨by linarith [hk.1], huk⟩) _ _
    (isGeodesic_shift hγ (sub_nonneg.2 hku) (by linarith [hk.1] : u - k ≤ u + k) huk)
  rw [show u - k + (u + k - (u - k)) / 2 = u by ring] at this
  linear_combination this

/-- A midpoint of two points of the small ball lies in it. -/
theorem mid_mem (hm : IsMid a b m) (ha : a ∈ Metric.ball c (ρ / 3))
    (hb : b ∈ Metric.ball c (ρ / 3)) : m ∈ Metric.ball c (ρ / 3) := by
  have hρ : 0 < ρ / 3 := Metric.pos_of_mem_ball ha
  have hsub : Metric.ball c (ρ / 3) ⊆ Metric.ball c ρ := Metric.ball_subset_ball (by linarith)
  have hmρ : m ∈ Metric.ball c ρ := by
    rw [Metric.mem_ball'] at ha hb ⊢
    linarith [hm.1, dist_triangle c a m, dist_triangle_left a b c]
  obtain ⟨γ, L, hγ⟩ := h.exists_geodesic a (hsub ha) m hmρ
  obtain ⟨γ', L', hγ'⟩ := h.exists_geodesic m hmρ b (hsub hb)
  have hL := length_eq_dist hγ
  have hL' := length_eq_dist hγ'
  have hc := isGeodesic_concat hγ hγ' (by linarith [hm.1, hm.2])
  have := h.geodesic_mem hc ha hb (s := L) ⟨hγ.1, le_add_of_nonneg_right hγ'.1⟩
  rwa [concat_of_le le_rfl, hγ.2.2.1] at this

/-- The small ball is a geodesic space. -/
theorem exists_geodesic_subtype (p q : Metric.ball c (ρ / 3)) :
    ∃ (γ : ℝ → Metric.ball c (ρ / 3)) (L : ℝ), IsGeodesic γ L p q := by
  classical
  have hρ : 0 < ρ / 3 := Metric.pos_of_mem_ball p.2
  have hsub : Metric.ball c (ρ / 3) ⊆ Metric.ball c ρ := Metric.ball_subset_ball (by linarith)
  obtain ⟨γ, L, hγ⟩ := h.exists_geodesic _ (hsub p.2) _ (hsub q.2)
  let η : ℝ → Metric.ball c (ρ / 3) := fun u => if hu : γ u ∈ Metric.ball c (ρ / 3) then
    ⟨γ u, hu⟩ else p
  have hη : ∀ u ∈ Icc 0 L, (η u : X) = γ u := fun u hu => by
    simp only [η, dif_pos (h.geodesic_mem hγ p.2 q.2 hu)]
  refine ⟨η, L, hγ.1, Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht => ?_⟩
  · rw [hη 0 (left_mem_Icc.2 hγ.1), hγ.2.1]
  · rw [hη L (right_mem_Icc.2 hγ.1), hγ.2.2.1]
  · rw [Subtype.edist_eq, hη s hs, hη t ht, hγ.2.2.2 s hs t ht]

/-- **The small ball has the midpoint inequality.** -/
theorem isMidpointCN : IsMidpointCN (Metric.ball c (ρ / 3)) := by
  intro z p q γ L hγ
  have hρ : 0 < ρ / 3 := Metric.pos_of_mem_ball p.2
  have hsub : Metric.ball c (ρ / 3) ⊆ Metric.ball c ρ := Metric.ball_subset_ball (by linarith)
  simp only [← dist_edist]
  exact h.sq_dist_geodesic_mid_le z (hsub z.2) p (hsub p.2) q (hsub q.2) (fun u => γ u) L
    ⟨hγ.1, congrArg Subtype.val hγ.2.1, congrArg Subtype.val hγ.2.2.1, hγ.2.2.2⟩

/-- The small ball is locally of the midpoint inequality at every scale. -/
theorem isLocallyCN (r : ℝ) : IsLocallyCN (Metric.ball c (ρ / 3)) r :=
  h.isMidpointCN.isLocallyCN h.exists_geodesic_subtype r

/-- Two points of the small ball have a midpoint. -/
theorem exists_mid (ha : a ∈ Metric.ball c (ρ / 3)) (hb : b ∈ Metric.ball c (ρ / 3)) :
    ∃ m, IsMid a b m :=
  let ⟨m, hm⟩ := (h.isLocallyCN (dist a b + 1)).exists_mid (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (lt_add_one (dist a b))
  ⟨m, hm⟩

/-- Two points of the small ball have only one midpoint in the whole space. -/
theorem mid_unique (hm : IsMid a b m) (hn : IsMid a b n) (ha : a ∈ Metric.ball c (ρ / 3))
    (hb : b ∈ Metric.ball c (ρ / 3)) : m = n := by
  let p : Metric.ball c (ρ / 3) := ⟨m, h.mid_mem hm ha hb⟩
  let q : Metric.ball c (ρ / 3) := ⟨n, h.mid_mem hn ha hb⟩
  exact congrArg Subtype.val ((h.isLocallyCN (dist a b + 1)).mid_unique (a := ⟨a, ha⟩)
    (b := ⟨b, hb⟩) (m := p) (m' := q) hm hn (lt_add_one (dist a b)))

/-- The quadrilateral inequality in the small ball. -/
theorem sq_dist_mid_mid_le (hm : IsMid a a' m) (hn : IsMid b b' n)
    (ha : a ∈ Metric.ball c (ρ / 3)) (ha' : a' ∈ Metric.ball c (ρ / 3))
    (hb : b ∈ Metric.ball c (ρ / 3)) (hb' : b' ∈ Metric.ball c (ρ / 3)) :
    dist m n ^ 2 ≤ (dist a b ^ 2 + dist a' b' ^ 2) / 2 - (dist a a' - dist b b') ^ 2 / 4 := by
  have small : ∀ {p q : X}, p ∈ Metric.ball c (ρ / 3) → q ∈ Metric.ball c (ρ / 3) →
      dist p q ≤ ρ := fun {p q} hp hq => by
    rw [Metric.mem_ball'] at hp hq
    linarith [dist_triangle_left p q c, dist_nonneg (x := c) (y := p)]
  exact (h.isLocallyCN (2 * ρ + 1)).sq_dist_mid_mid_le (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (a' := ⟨a', ha'⟩) (b' := ⟨b', hb'⟩) (m := ⟨m, h.mid_mem hm ha ha'⟩)
    (n := ⟨n, h.mid_mem hn hb hb'⟩) (lt_add_one (2 * ρ)) hm hn (small ha ha') (small hb hb')
    (small ha hb) (small ha hb') (small ha' hb) (small ha' hb')

end IsCNBall

/-- A map keeping distances on a ball of twice the radius, and reaching every point of the
corresponding ball, carries the midpoint inequality. -/
theorem IsCNBall.map {Y : Type*} [MetricSpace Y] {d : Y} (h : IsCNBall d ρ) (f : Y → X)
    (hd : f d = c)
    (hf : ∀ p ∈ Metric.ball d (2 * ρ), ∀ q ∈ Metric.ball d (2 * ρ), dist (f p) (f q) = dist p q)
    (hsurj : Metric.ball c (2 * ρ) ⊆ f '' Metric.ball d (2 * ρ)) : IsCNBall c ρ := by
  classical
  subst hd
  have lift : ∀ p ∈ Metric.ball (f d) ρ, ∃ p' ∈ Metric.ball d ρ, f p' = p := fun p hp => by
    have hρ := Metric.pos_of_mem_ball hp
    obtain ⟨p', hp', rfl⟩ := hsurj (Metric.ball_subset_ball (by linarith) hp)
    refine ⟨p', ?_, rfl⟩
    rwa [Metric.mem_ball, ← hf p' hp' d (Metric.mem_ball_self (by linarith))]
  constructor
  · intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := lift x hx
    obtain ⟨y, hy', rfl⟩ := lift y hy
    obtain ⟨γ, L, hγ⟩ := h.exists_geodesic x hx' y hy'
    have hin : ∀ u ∈ Icc 0 L, γ u ∈ Metric.ball d (2 * ρ) := fun u hu => by
      have h1 := dist_left_geodesic hγ hu
      have h2 : dist y (γ u) = L - u := by rw [dist_comm, dist_geodesic_right hγ hu]
      rw [Metric.mem_ball'] at hx' hy' ⊢
      linarith [dist_triangle d x (γ u), dist_triangle d y (γ u), length_eq_dist hγ,
        dist_triangle_left x y d]
    refine ⟨f ∘ γ, L, hγ.1, by simp [hγ.2.1], by simp [hγ.2.2.1], fun s hs t ht => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, edist_dist, hf _ (hin s hs) _ (hin t ht),
      ← edist_dist, hγ.2.2.2 s hs t ht]
  · intro z hz x hx y hy γ L hγ
    have hρ := Metric.pos_of_mem_ball hz
    obtain ⟨z, hz', rfl⟩ := lift z hz
    obtain ⟨x, hx', rfl⟩ := lift x hx
    obtain ⟨y, hy', rfl⟩ := lift y hy
    have hbig : ∀ p ∈ Metric.ball d ρ, p ∈ Metric.ball d (2 * ρ) := fun p hp =>
      Metric.ball_subset_ball (by linarith) hp
    have hin : ∀ u ∈ Icc 0 L, ∃ p ∈ Metric.ball d (2 * ρ), f p = γ u := fun u hu => by
      refine hsurj ?_
      have h1 := dist_left_geodesic hγ hu
      have h2 : dist (f y) (γ u) = L - u := by rw [dist_comm, dist_geodesic_right hγ hu]
      rw [Metric.mem_ball'] at hx hy ⊢
      linarith [dist_triangle (f d) (f x) (γ u), dist_triangle (f d) (f y) (γ u),
        length_eq_dist hγ, dist_triangle_left (f x) (f y) (f d)]
    let η : ℝ → Y := fun u => if hu : u ∈ Icc 0 L then (hin u hu).choose else x
    have hη : ∀ u ∈ Icc 0 L, η u ∈ Metric.ball d (2 * ρ) ∧ f (η u) = γ u := fun u hu => by
      simp only [η, dif_pos hu]
      exact (hin u hu).choose_spec
    have inj : ∀ p ∈ Metric.ball d (2 * ρ), ∀ q ∈ Metric.ball d (2 * ρ), f p = f q → p = q :=
      fun p hp q hq e => dist_eq_zero.1 (by rw [← hf p hp q hq, e, dist_self])
    have h0 := left_mem_Icc.2 hγ.1
    have hL := right_mem_Icc.2 hγ.1
    have hη' : IsGeodesic η L x y := by
      refine ⟨hγ.1, inj _ (hη 0 h0).1 _ (hbig x hx') ((hη 0 h0).2.trans hγ.2.1),
        inj _ (hη L hL).1 _ (hbig y hy') ((hη L hL).2.trans hγ.2.2.1), fun s hs t ht => ?_⟩
      rw [edist_dist, ← hf _ (hη s hs).1 _ (hη t ht).1, (hη s hs).2, (hη t ht).2, ← edist_dist,
        hγ.2.2.2 s hs t ht]
    have hm : L / 2 ∈ Icc 0 L := ⟨by linarith [hγ.1], by linarith [hγ.1]⟩
    rw [← (hη _ hm).2, hf _ (hbig z hz') _ (hη _ hm).1, hf _ (hbig z hz') _ (hbig x hx'),
      hf _ (hbig z hz') _ (hbig y hy')]
    exact h.sq_dist_geodesic_mid_le z hz' x hx' y hy' η L hη'

end GarsideBaxter.CATZero
