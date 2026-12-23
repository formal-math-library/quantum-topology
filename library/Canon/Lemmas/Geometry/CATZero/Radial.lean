/-
Spaces that are flat along the radii from a point.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint

/-!
# Spaces with radial scalings

A space with scalings from an origin in which the cone over a short segment is flat behaves like
a Euclidean cone: the squared distance to the origin is a quadratic function along every local
geodesic. The products `inner x y` are defined by the law of cosines at the origin.

## Main definitions

* `Metric.RadialStructure X`: scalings from an origin, flat near each point.
* `Metric.RadialStructure.inner`: the products.

## Main results

* `Metric.RadialStructure.sq_norm_localGeodesic`: the distance to the origin along a local
  geodesic.
-/

open Set Filter Topology

namespace Metric

/-- A continuous function on the unit interval that eventually is at most the average of its
values at equal small lags about each interior time lies below its chord. -/
theorem le_chord_of_eventually_midpoint_convex {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * f c ≤ f (c - e) + f (c + e))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ (1 - t) * f 0 + t * f 1 := by
  refine le_chord_of_locally_midpoint_convex hf (fun c hc => ?_) ht
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h c hc)
  refine ⟨ε, hε, fun e he hle => ?_⟩
  have he' : 2 * f c ≤ f (c - e) + f (c + e) := hsub ⟨he, hle⟩
  linarith

variable {X : Type*} [PseudoMetricSpace X]

/-- Scalings of a space from an origin for which, near each point, the cone over a segment to
that point is flat. -/
structure RadialStructure (X : Type*) [PseudoMetricSpace X] where
  /-- The origin. -/
  origin : X
  /-- The scaling by a factor. -/
  scale : ℝ → X → X
  scale_one : ∀ x, scale 1 x = x
  scale_zero : ∀ x, scale 0 x = origin
  scale_mul : ∀ {c c' : ℝ}, 0 ≤ c → 0 ≤ c' → ∀ x, scale c (scale c' x) = scale (c * c') x
  dist_scale : ∀ {c : ℝ}, 0 ≤ c → ∀ x y, dist (scale c x) (scale c y) = c * dist x y
  flat : ∀ y, ∃ δ > 0, ∀ p, dist p y < δ → ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β →
    dist (scale α p) (scale β y) ^ 2 = α ^ 2 * dist origin p ^ 2 + β ^ 2 * dist origin y ^ 2 -
      α * β * (dist origin p ^ 2 + dist origin y ^ 2 - dist p y ^ 2)

namespace RadialStructure

variable (R : RadialStructure X)

/-- The product of two points by the law of cosines at the origin. -/
noncomputable def inner (x y : X) : ℝ :=
  (dist R.origin x ^ 2 + dist R.origin y ^ 2 - dist x y ^ 2) / 2

theorem inner_comm (x y : X) : R.inner x y = R.inner y x := by
  rw [inner, inner, dist_comm x y]
  ring

theorem sq_dist_eq (x y : X) :
    dist x y ^ 2 = dist R.origin x ^ 2 + dist R.origin y ^ 2 - 2 * R.inner x y := by
  rw [inner]
  ring

theorem dist_origin_scale {c : ℝ} (hc : 0 ≤ c) (x : X) :
    dist R.origin (R.scale c x) = c * dist R.origin x := by
  have h : R.scale c R.origin = R.origin := by
    rw [← R.scale_zero x, R.scale_mul hc le_rfl, mul_zero]
  conv_lhs => rw [← h]
  exact R.dist_scale hc _ _

/-- If `√(L² - 2 s k + s² m)` on two sides stays at least `2 L` in sum, the two `k` have
non-positive sum. -/
theorem add_nonpos_of_forall_le_add {a b k₁ k₂ m₁ m₂ : ℝ} (ha : 0 < a) (hb : 0 < b) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (d₁ d₂ : ℝ → ℝ) (h₁ : ∀ s, 0 < s → s < s₀ → d₁ s ^ 2 = a ^ 2 - 2 * s * k₁ + s ^ 2 * m₁)
    (h₂ : ∀ s, 0 < s → s < s₀ → d₂ s ^ 2 = b ^ 2 - 2 * s * k₂ + s ^ 2 * m₂)
    (h : ∀ s, 0 < s → s < s₀ → a + b ≤ d₁ s + d₂ s) : k₁ / a + k₂ / b ≤ 0 := by
  have key : ∀ s, 0 < s → s < s₀ →
      k₁ / a + k₂ / b ≤ s * (m₁ / (2 * a) + m₂ / (2 * b)) := fun s hs hs' => by
    have e₁ : d₁ s ≤ (a ^ 2 + d₁ s ^ 2) / (2 * a) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (d₁ s - a)]
    have e₂ : d₂ s ≤ (b ^ 2 + d₂ s ^ 2) / (2 * b) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (d₂ s - b)]
    have h3 := (h s hs hs').trans (add_le_add e₁ e₂)
    rw [h₁ s hs hs', h₂ s hs hs'] at h3
    have e : (a ^ 2 + (a ^ 2 - 2 * s * k₁ + s ^ 2 * m₁)) / (2 * a) +
        (b ^ 2 + (b ^ 2 - 2 * s * k₂ + s ^ 2 * m₂)) / (2 * b) =
        a + b + s * (s * (m₁ / (2 * a) + m₂ / (2 * b)) - (k₁ / a + k₂ / b)) := by
      field_simp
      ring
    rw [e] at h3
    have : 0 ≤ s * (s * (m₁ / (2 * a) + m₂ / (2 * b)) - (k₁ / a + k₂ / b)) := by linarith
    linarith [(mul_nonneg_iff_of_pos_left hs).1 this]
  have hlim : Tendsto (fun s => s * (m₁ / (2 * a) + m₂ / (2 * b))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (zero_mul _))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs₀)]
    with s hs hs' using key s hs hs'

/-- Along a local geodesic the squared distance to the origin has the second differences of a
Euclidean segment. -/
theorem eventually_sq_norm_add {γ : ℝ → X} {L : ℝ} {I : Set ℝ} (hL : 0 ≤ L)
    (hγ : IsLocalGeodesicOn γ L I) {t : ℝ} (ht : I ∈ 𝓝 t) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), dist R.origin (γ (t - h)) ^ 2 + dist R.origin (γ (t + h)) ^ 2 =
      2 * dist R.origin (γ t) ^ 2 + 2 * (L * h) ^ 2 := by
  obtain ⟨δ, hδ, hloc⟩ := hγ t (mem_of_mem_nhds ht)
  obtain ⟨η, hη, hflat⟩ := R.flat (γ t)
  obtain ⟨ρ, hρ, hρI⟩ := Metric.mem_nhds_iff.1 ht
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < δ ∧ h < ρ ∧ L * h < η := by
    have h₁ : ∀ᶠ h in 𝓝 (0 : ℝ), h < δ := Iio_mem_nhds hδ
    have h₂ : ∀ᶠ h in 𝓝 (0 : ℝ), h < ρ := Iio_mem_nhds hρ
    refine Eventually.filter_mono nhdsWithin_le_nhds (h₁.and (h₂.and ?_))
    have : Tendsto (fun h : ℝ => L * h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul L).tendsto (0 : ℝ)
    exact this.eventually (Iio_mem_nhds hη)
  filter_upwards [hsmall, self_mem_nhdsWithin] with h ⟨hhδ, hhρ, hhη⟩ (hh : 0 < h)
  have hmem : ∀ x, |x - t| ≤ h → x ∈ I ∩ ball t δ := fun x hx => by
    refine ⟨hρI ?_, ?_⟩ <;> rw [mem_ball, Real.dist_eq] <;> linarith
  have hd : ∀ x, |x - t| ≤ h → dist (γ x) (γ t) = L * |x - t| := fun x hx =>
    hloc x (hmem x hx) t (hmem t (by simpa using hh.le))
  have e₁ : |t - h - t| = h := by rw [show t - h - t = -h by ring, abs_neg, abs_of_pos hh]
  have e₂ : |t + h - t| = h := by rw [show t + h - t = h by ring, abs_of_pos hh]
  have hlu : dist (γ (t - h)) (γ (t + h)) = L * h + L * h := by
    rw [hloc _ (hmem _ e₁.le) _ (hmem _ e₂.le), show t - h - (t + h) = -(2 * h) by ring,
      abs_neg, abs_of_pos (by linarith)]
    ring
  have hd₁ := (hd _ e₁.le).trans (by rw [e₁])
  have hd₂ := (hd _ e₂.le).trans (by rw [e₂])
  rcases hL.eq_or_lt with rfl | hL'
  · rw [zero_mul] at hd₁ hd₂
    have a₁ := abs_dist_sub_le (γ (t - h)) (γ t) R.origin
    have a₂ := abs_dist_sub_le (γ (t + h)) (γ t) R.origin
    rw [hd₁, dist_comm _ R.origin, dist_comm _ R.origin, abs_nonpos_iff, sub_eq_zero] at a₁
    rw [hd₂, dist_comm _ R.origin, dist_comm _ R.origin, abs_nonpos_iff, sub_eq_zero] at a₂
    rw [a₁, a₂]
    ring
  set N := dist R.origin (γ t)
  have key : ∀ {σ : ℝ} (x : X), dist x (γ t) = L * h → |σ| < 1 →
      dist x (R.scale (1 + σ) (γ t)) ^ 2 = (L * h) ^ 2 -
        2 * σ * ((dist R.origin x ^ 2 + N ^ 2 - (L * h) ^ 2) / 2 - N ^ 2) + σ ^ 2 * N ^ 2 :=
    fun {σ} x hx hσ => by
      have := hflat x (by rw [hx]; exact hhη) zero_le_one
        (show 0 ≤ 1 + σ by linarith [(abs_lt.1 hσ).1])
      rw [R.scale_one, hx] at this
      linear_combination this
  have hside : ∀ (sign : ℝ), |sign| = 1 →
      sign * ((dist R.origin (γ (t - h)) ^ 2 + N ^ 2 - (L * h) ^ 2) / 2 - N ^ 2) / (L * h) +
        sign * ((dist R.origin (γ (t + h)) ^ 2 + N ^ 2 - (L * h) ^ 2) / 2 - N ^ 2) / (L * h) ≤ 0 :=
    fun sign hsign => by
      have hLh : 0 < L * h := mul_pos hL' hh
      refine add_nonpos_of_forall_le_add (m₁ := N ^ 2) (m₂ := N ^ 2) hLh hLh one_pos
        (fun s => dist (γ (t - h)) (R.scale (1 + sign * s) (γ t)))
        (fun s => dist (γ (t + h)) (R.scale (1 + sign * s) (γ t))) ?_ ?_ ?_
      · intro s hs hs'
        have hs2 : sign ^ 2 = 1 := by rw [← sq_abs, hsign, one_pow]
        rw [key _ hd₁ (by rwa [abs_mul, hsign, one_mul, abs_of_pos hs])]
        linear_combination s ^ 2 * N ^ 2 * hs2
      · intro s hs hs'
        have hs2 : sign ^ 2 = 1 := by rw [← sq_abs, hsign, one_pow]
        rw [key _ hd₂ (by rwa [abs_mul, hsign, one_mul, abs_of_pos hs])]
        linear_combination s ^ 2 * N ^ 2 * hs2
      · intro s _ _
        rw [← hlu]
        exact dist_triangle_right _ _ _
  have p₁ := hside 1 abs_one
  have p₂ := hside (-1) (by rw [abs_neg, abs_one])
  rw [← add_div, div_le_iff₀ (mul_pos hL' hh), zero_mul] at p₁ p₂
  linarith

/-- **The distance to the origin along a local geodesic.** -/
theorem sq_norm_localGeodesic {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hγ : IsLocalGeodesicOn γ L (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist R.origin (γ t) ^ 2 = (1 - t) * dist R.origin (γ 0) ^ 2 +
      t * dist R.origin (γ 1) ^ 2 - t * (1 - t) * L ^ 2 := by
  have hc : ContinuousOn γ (Icc 0 1) := fun x hx => by
    obtain ⟨δ, hδ, hloc⟩ := hγ x hx
    refine Metric.continuousWithinAt_iff.2 fun ε hε =>
      ⟨min δ (ε / (L + 1)), lt_min hδ (div_pos hε (by linarith)), fun {y} hy hd => ?_⟩
    rw [hloc y ⟨hy, mem_ball.2 (hd.trans_le (min_le_left _ _))⟩ x ⟨hx, mem_ball_self hδ⟩,
      ← Real.dist_eq]
    have := (hd.trans_le (min_le_right _ _))
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith [dist_nonneg (x := y) (y := x)]
  set f : ℝ → ℝ := fun x => dist R.origin (γ x) ^ 2 - L ^ 2 * x ^ 2
  have hf : ContinuousOn f (Icc 0 1) := by fun_prop
  have haff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ e in 𝓝[>] (0 : ℝ), f (x - e) + f (x + e) = 2 * f x :=
    fun x hx => by
      filter_upwards [R.eventually_sq_norm_add hL hγ (Icc_mem_nhds hx.1 hx.2)] with e he
      simp only [f]
      linear_combination he
  have h₁ := le_chord_of_eventually_midpoint_convex hf
    (fun x hx => (haff x hx).mono fun e he => he.ge) ht
  have h₂ := le_chord_of_eventually_midpoint_convex hf.neg
    (fun x hx => (haff x hx).mono fun e he => by simp only [Pi.neg_apply]; linarith) ht
  simp only [Pi.neg_apply, f] at h₁ h₂
  linarith

end RadialStructure

end Metric
