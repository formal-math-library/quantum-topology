import Canon.Lemmas.GarsideBaxter.CATZero.Comparison

/-!
# The midpoint inequality in small balls

Consequences of the midpoint inequality of Bruhat and Tits when it is only assumed for points
that are close to each other: midpoints are unique and depend convexly on their ends, and the
quadrilateral inequality of Berg and Nikolaev holds.

* `GarsideBaxter.CATZero.IsLocallyCN`: small balls are geodesic with the midpoint inequality.
* `GarsideBaxter.CATZero.IsLocallyCN.dist_mid_mid_le`: convexity of midpoints.
* `GarsideBaxter.CATZero.IsLocallyCN.sq_dist_mid_mid_le`: the quadrilateral inequality.
-/

open Set EMetric

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] {γ γ' : ℝ → X} {L L' r D : ℝ} {x y z m m' a b a' b' : X}

/-- The distance of two points of a geodesic. -/
theorem dist_geodesic (h : IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ s) (γ t) = |s - t| := by
  rw [dist_edist]
  exact toReal_edist_geodesic h hs ht

/-- The length of a geodesic is the distance of its ends. -/
theorem length_eq_dist (h : IsGeodesic γ L x y) : L = dist x y := by
  conv_rhs => rw [← h.2.1, ← h.2.2.1,
    dist_geodesic h (left_mem_Icc.2 h.1) (right_mem_Icc.2 h.1)]
  rw [zero_sub, abs_neg, abs_of_nonneg h.1]

/-- The distance from the start of a geodesic is the parameter. -/
theorem dist_left_geodesic (h : IsGeodesic γ L x y) {s : ℝ} (hs : s ∈ Icc 0 L) :
    dist x (γ s) = s := by
  rw [← h.2.1, dist_geodesic h (left_mem_Icc.2 h.1) hs, zero_sub, abs_neg, abs_of_nonneg hs.1]

/-- The distance to the end of a geodesic. -/
theorem dist_geodesic_right (h : IsGeodesic γ L x y) {s : ℝ} (hs : s ∈ Icc 0 L) :
    dist (γ s) y = L - s := by
  rw [← h.2.2.1, dist_geodesic h hs (right_mem_Icc.2 h.1), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hs.2)]

/-- A geodesic is continuous on its interval. -/
theorem continuousOn_geodesic (h : IsGeodesic γ L x y) : ContinuousOn γ (Icc 0 L) :=
  Metric.continuousOn_iff.2 fun u hu ε hε => ⟨ε, hε, fun v hv hvu => by
    rwa [dist_geodesic h hv hu, ← Real.dist_eq]⟩

/-- A curve of speed at most one whose ends are as far apart as it is long is a geodesic. -/
theorem isGeodesic_of_dist_le (hL : 0 ≤ L) (hx : γ 0 = x) (hy : γ L = y)
    (hle : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) ≤ t - s) (hdist : L ≤ dist x y) :
    IsGeodesic γ L x y := by
  refine ⟨hL, hx, hy, fun s hs t ht => ?_⟩
  rw [edist_dist]
  congr 1
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, this t ht s hs (le_of_not_ge hst), abs_sub_comm]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have h1 := hle 0 s le_rfl hs.1 hs.2
  have h2 := hle t L ht.1 ht.2 le_rfl
  have h3 := dist_triangle4 x (γ s) (γ t) y
  rw [hx] at h1
  rw [hy] at h2
  linarith [hle s t hs.1 hst ht.2]

/-- The curve running first along `γ`, for time `L`, and then along `γ'`. -/
noncomputable def concat (γ : ℝ → X) (L : ℝ) (γ' : ℝ → X) (u : ℝ) : X :=
  if u ≤ L then γ u else γ' (u - L)

omit [MetricSpace X] in
/-- The first piece of a concatenation. -/
theorem concat_of_le {u : ℝ} (h : u ≤ L) : concat γ L γ' u = γ u :=
  if_pos h

omit [MetricSpace X] in
/-- The second piece of a concatenation. -/
theorem concat_of_ge (hj : γ L = γ' 0) {u : ℝ} (h : L ≤ u) : concat γ L γ' u = γ' (u - L) := by
  rcases h.eq_or_lt with rfl | h
  · rw [concat_of_le le_rfl, sub_self, hj]
  · exact if_neg h.not_ge

/-- Two geodesics that add up to the distance of their outer ends form a geodesic. -/
theorem isGeodesic_concat (h : IsGeodesic γ L x y) (h' : IsGeodesic γ' L' y z)
    (hd : L + L' ≤ dist x z) : IsGeodesic (concat γ L γ') (L + L') x z := by
  have hj : γ L = γ' 0 := h.2.2.1.trans h'.2.1.symm
  refine isGeodesic_of_dist_le (add_nonneg h.1 h'.1) (by rw [concat_of_le h.1, h.2.1]) ?_ ?_ hd
  · rw [concat_of_ge hj (le_add_of_nonneg_right h'.1), add_sub_cancel_left, h'.2.2.1]
  intro s t hs hst ht
  rcases le_total t L with htL | htL
  · rw [concat_of_le (hst.trans htL), concat_of_le htL,
      dist_geodesic h ⟨hs, hst.trans htL⟩ ⟨hs.trans hst, htL⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hst)]
  rcases le_total s L with hsL | hsL
  · rw [concat_of_le hsL, concat_of_ge hj htL]
    refine (dist_triangle _ (γ L) _).trans ?_
    rw [dist_geodesic h ⟨hs, hsL⟩ (right_mem_Icc.2 h.1), hj,
      dist_geodesic h' (left_mem_Icc.2 h'.1) ⟨by linarith, by linarith⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hsL), zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 htL)]
    linarith
  · rw [concat_of_ge hj hsL, concat_of_ge hj htL,
      dist_geodesic h' ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith

/-- The point `m` is a midpoint of `a` and `b`. -/
def IsMid (a b m : X) : Prop :=
  2 * dist a m = dist a b ∧ 2 * dist m b = dist a b

/-- A midpoint of `a` and `b` is one of `b` and `a`. -/
theorem IsMid.symm (h : IsMid a b m) : IsMid b a m :=
  ⟨by rw [dist_comm b m, dist_comm b a]; exact h.2,
    by rw [dist_comm m a, dist_comm b a]; exact h.1⟩

/-- The middle of a geodesic is a midpoint of its ends. -/
theorem isMid_geodesic_half (h : IsGeodesic γ L x y) : IsMid x y (γ (L / 2)) := by
  have hm : L / 2 ∈ Icc 0 L := ⟨by linarith [h.1], by linarith [h.1]⟩
  rw [IsMid, dist_left_geodesic h hm, dist_geodesic_right h hm, ← length_eq_dist h]
  constructor <;> ring

/-- Any two points closer than `r` are joined by a geodesic, and the midpoint inequality holds
for the geodesics and points of such small triangles. -/
structure IsLocallyCN (X : Type*) [MetricSpace X] (r : ℝ) : Prop where
  /-- Close points are joined by geodesics. -/
  exists_geodesic : ∀ x y : X, dist x y < r → ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y
  /-- The midpoint inequality for small triangles. -/
  sq_dist_geodesic_mid_le : ∀ (z x y : X) (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y →
    dist x y < r → dist z x < r → dist z y < r →
      dist z (γ (L / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - L ^ 2 / 4

/-- In a geodesic space the midpoint inequality holds in balls of any radius. -/
theorem IsMidpointCN.isLocallyCN (hcn : IsMidpointCN X)
    (hgeo : ∀ p q : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L p q) (r : ℝ) : IsLocallyCN X r where
  exists_geodesic x y _ := hgeo x y
  sq_dist_geodesic_mid_le z x y γ L h _ _ _ := by
    simpa only [dist_edist] using hcn z x y γ L h

namespace IsLocallyCN

variable (hX : IsLocallyCN X r)
include hX

/-- Close points have a midpoint. -/
theorem exists_mid (h : dist a b < r) : ∃ m, IsMid a b m := by
  obtain ⟨γ, L, hγ⟩ := hX.exists_geodesic a b h
  exact ⟨_, isMid_geodesic_half hγ⟩

/-- The midpoint inequality at any midpoint. -/
theorem sq_dist_mid_le (hm : IsMid a b m) (hab : dist a b < r) (hza : dist z a < r)
    (hzb : dist z b < r) :
    dist z m ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 := by
  have hd := dist_nonneg (x := a) (y := b)
  obtain ⟨γ, L, hγ⟩ := hX.exists_geodesic a m (by linarith [hm.1])
  obtain ⟨γ', L', hγ'⟩ := hX.exists_geodesic m b (by linarith [hm.2])
  have hL := length_eq_dist hγ
  have hL' := length_eq_dist hγ'
  have hc := isGeodesic_concat hγ hγ' (by linarith [hm.1, hm.2])
  have := hX.sq_dist_geodesic_mid_le z a b _ _ hc hab hza hzb
  rwa [show (L + L') / 2 = L by linarith [hm.1, hm.2], concat_of_le le_rfl, hγ.2.2.1,
    length_eq_dist hc] at this

/-- Close points have only one midpoint. -/
theorem mid_unique (hm : IsMid a b m) (hm' : IsMid a b m') (hab : dist a b < r) : m = m' := by
  have hd := dist_nonneg (x := a) (y := b)
  have h := hX.sq_dist_mid_le hm hab (z := m')
    (by rw [dist_comm]; linarith [hm'.1]) (by linarith [hm'.2])
  rw [dist_comm m' a] at h
  have e1 : dist a m' = dist a b / 2 := by linarith [hm'.1]
  have e2 : dist m' b = dist a b / 2 := by linarith [hm'.2]
  rw [e1, e2] at h
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := m') (y := m)])).symm

/-- The midpoints of two segments with a common end. -/
theorem dist_mid_mid_of_common (hD : 2 * D < r) (hm : IsMid a b m) (hm' : IsMid a b' m')
    (h : dist a b ≤ D) (h' : dist a b' ≤ D) : dist m m' ≤ dist b b' / 2 := by
  have hab := dist_nonneg (x := a) (y := b)
  have hab' := dist_nonneg (x := a) (y := b')
  have hm'a : dist m' a = dist a b' / 2 := by rw [dist_comm]; linarith [hm'.1]
  have hm'b : dist m' b ≤ dist a b' / 2 + dist a b := hm'a ▸ dist_triangle m' a b
  have hbb' : dist b b' ≤ dist a b + dist a b' := dist_triangle_left b b' a
  have h1 := hX.sq_dist_mid_le hm (by linarith) (z := m') (by linarith) (by linarith)
  have h2 := hX.sq_dist_mid_le hm' (by linarith) (z := b) (by rw [dist_comm]; linarith)
    (by linarith)
  rw [dist_comm m m']
  rw [dist_comm b a, dist_comm b m'] at h2
  rw [hm'a] at h1
  nlinarith [dist_nonneg (x := m') (y := m), dist_nonneg (x := b) (y := b')]

/-- Midpoints depend convexly on the ends. -/
theorem dist_mid_mid_le (hD : 2 * D < r) (hm : IsMid a b m) (hm' : IsMid a' b' m')
    (h : dist a b ≤ D) (h₂ : dist a b' ≤ D) (h' : dist a' b' ≤ D) :
    dist m m' ≤ (dist a a' + dist b b') / 2 := by
  have hab := dist_nonneg (x := a) (y := b)
  obtain ⟨n, hn⟩ := hX.exists_mid (a := a) (b := b') (by linarith)
  have h1 := hX.dist_mid_mid_of_common hD hm hn h h₂
  have h2 := hX.dist_mid_mid_of_common hD hn.symm hm'.symm
    (dist_comm a b' ▸ h₂) (dist_comm a' b' ▸ h')
  linarith [dist_triangle m n m']

/-- The midpoint inequality at every point of a short geodesic. -/
theorem sq_dist_geodesic_le (hγ : IsGeodesic γ L x y) (h : dist z x + L < r) {s : ℝ}
    (hs : s ∈ Icc 0 L) :
    dist z (γ s) ^ 2 ≤ (1 - s / L) * dist z x ^ 2 + s / L * dist z y ^ 2 -
      s / L * (1 - s / L) * L ^ 2 := by
  have hzu : ∀ u ∈ Icc 0 L, dist z (γ u) ≤ dist z x + u := fun u hu =>
    (dist_triangle z x _).trans_eq (by rw [dist_left_geodesic hγ hu])
  have key := le_chord_sub_of_local_midpoint (g := fun u => dist z (γ u) ^ 2)
    ((continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_geodesic hγ))).pow 2)
    (fun c _ => ⟨1, one_pos, fun k hk hkc hck => ?_⟩) hs
  · simpa only [hγ.2.1, hγ.2.2.1] using key
  have hg := isGeodesic_shift hγ (sub_nonneg.2 hkc) (by linarith [hk.1] : c - k ≤ c + k) hck
  have hlen := length_eq_dist hg
  have hz := dist_nonneg (x := z) (y := x)
  have := hX.sq_dist_geodesic_mid_le z _ _ _ _ hg (by linarith)
    (by linarith [hzu (c - k) ⟨sub_nonneg.2 hkc, by linarith [hk.1]⟩, hk.1])
    (by linarith [hzu (c + k) ⟨by linarith [hk.1], hck⟩])
  rw [show c - k + (c + k - (c - k)) / 2 = c by ring] at this
  linear_combination this

/-- The inequality of Berg and Nikolaev for a small quadrilateral. -/
theorem sq_diag_add_sq_diag_le (hD : 2 * D < r) (haa' : dist a a' ≤ D) (hab : dist a b ≤ D)
    (hab' : dist a b' ≤ D) :
    dist a b' ^ 2 + dist a' b ^ 2 ≤
      dist a b ^ 2 + dist a' b' ^ 2 + 2 * (dist a a' * dist b b') := by
  set A := dist a a'
  set B := dist b b'
  have hA : 0 ≤ A := dist_nonneg
  have hB : 0 ≤ B := dist_nonneg
  rcases hA.eq_or_lt with hA0 | hA0
  · obtain rfl : a = a' := dist_eq_zero.1 hA0.symm
    rw [← hA0]
    linarith
  rcases hB.eq_or_lt with hB0 | hB0
  · obtain rfl : b = b' := dist_eq_zero.1 hB0.symm
    rw [← hB0]
    linarith
  obtain ⟨γ, L, hγ⟩ := hX.exists_geodesic a b' (by linarith)
  have hL := length_eq_dist hγ
  set t := A / (A + B)
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hs : t * L ∈ Icc 0 L :=
    ⟨mul_nonneg ht.1 hγ.1, by simpa using mul_le_mul_of_nonneg_right ht.2 hγ.1⟩
  have key : ∀ w, dist w a ≤ D → dist w (γ (t * L)) ^ 2 ≤
      (1 - t) * dist w a ^ 2 + t * dist w b' ^ 2 - t * (1 - t) * L ^ 2 := fun w hw => by
    have h := hX.sq_dist_geodesic_le hγ (z := w) (by linarith) hs
    rcases hγ.1.eq_or_lt with h0 | h0
    · obtain rfl : a = b' := dist_eq_zero.1 (hL.symm.trans h0.symm)
      rw [← h0, mul_zero, hγ.2.1]
      linarith
    · rwa [mul_div_assoc, div_self h0.ne', mul_one] at h
  have k1 := key a' (dist_comm a a' ▸ haa')
  have k2 := key b (dist_comm a b ▸ hab)
  have tri := dist_triangle_right a' b (γ (t * L))
  rw [dist_comm a' a, dist_comm a' b'] at k1
  rw [dist_comm b a] at k2
  have ha'b := dist_nonneg (x := a') (y := b)
  have hu := dist_nonneg (x := a') (y := γ (t * L))
  have hv := dist_nonneg (x := b) (y := γ (t * L))
  have young : dist a' b ^ 2 ≤
      (A + B) / A * dist a' (γ (t * L)) ^ 2 + (A + B) / B * dist b (γ (t * L)) ^ 2 := by
    refine (pow_le_pow_left₀ ha'b tri 2).trans ?_
    have : 0 ≤ (B * dist a' (γ (t * L)) - A * dist b (γ (t * L))) ^ 2 / (A * B) := by positivity
    refine le_of_sub_nonneg (this.trans_eq ?_)
    field_simp
    ring
  have e1 : (A + B) / A * ((1 - t) * A ^ 2 + t * dist b' a' ^ 2 - t * (1 - t) * L ^ 2) +
      (A + B) / B * ((1 - t) * dist a b ^ 2 + t * B ^ 2 - t * (1 - t) * L ^ 2) =
      dist a b ^ 2 + dist b' a' ^ 2 + 2 * (A * B) - L ^ 2 := by
    simp only [t]
    field_simp
    ring
  have m1 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ (A + B) / A)
  have m2 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ (A + B) / B)
  rw [dist_comm a' b', ← hL]
  linarith

/-- The quadrilateral inequality for the middles of two opposite sides. -/
theorem sq_dist_mid_mid_le (hD : 2 * D < r) {n : X} (hm : IsMid a a' m) (hn : IsMid b b' n)
    (haa' : dist a a' ≤ D) (hbb' : dist b b' ≤ D) (hab : dist a b ≤ D) (hab' : dist a b' ≤ D)
    (ha'b : dist a' b ≤ D) (ha'b' : dist a' b' ≤ D) :
    dist m n ^ 2 ≤ (dist a b ^ 2 + dist a' b' ^ 2) / 2 - (dist a a' - dist b b') ^ 2 / 4 := by
  have hD0 : 0 ≤ D := dist_nonneg.trans haa'
  have hbn : dist b n ≤ D := by linarith [hn.1, dist_nonneg (x := b) (y := b')]
  have han : dist a n ≤ 2 * D := (dist_triangle a b n).trans (by linarith)
  have ha'n : dist a' n ≤ 2 * D := (dist_triangle a' b n).trans (by linarith)
  have h1 := hX.sq_dist_mid_le hm (by linarith) (z := n) (by rw [dist_comm]; linarith)
    (by rw [dist_comm]; linarith)
  have h2 := hX.sq_dist_mid_le hn (by linarith) (z := a) (by linarith) (by linarith)
  have h3 := hX.sq_dist_mid_le hn (by linarith) (z := a') (by linarith) (by linarith)
  have h4 := hX.sq_diag_add_sq_diag_le hD haa' hab hab'
  rw [dist_comm n a, dist_comm n a', dist_comm n m] at h1
  linarith

end IsLocallyCN

end GarsideBaxter.CATZero
