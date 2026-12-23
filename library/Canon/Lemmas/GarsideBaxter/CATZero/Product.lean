import Canon.Lemmas.GarsideBaxter.CATZero.Local

/-!
# Products of spaces with the midpoint inequality

A space whose squared distance is the sum of the squared distances of two coordinates is a
Euclidean product. Geodesics of such a space are geodesics in each coordinate, so it inherits
the midpoint inequality from the factors.

* `GarsideBaxter.CATZero.dist_proj_geodesic`: the coordinates of a geodesic have constant speed.
* `GarsideBaxter.CATZero.isMidpointCN_prod`: the midpoint inequality of a product.
* `GarsideBaxter.CATZero.IsMidpointCN.of_isometryEquiv`: isometric spaces.
-/

open Set EMetric

namespace GarsideBaxter.CATZero

variable {W X Y : Type*} [MetricSpace W] [MetricSpace X] [MetricSpace Y] {π : W → X} {π' : W → Y}
  (hd : ∀ f g, dist f g ^ 2 = dist (π f) (π g) ^ 2 + dist (π' f) (π' g) ^ 2)
include hd

/-- The coordinates of three points in line are in line, in proportion. -/
theorem proj_of_dist_add_eq {f g h : W} (he : dist f h = dist f g + dist g h) :
    dist (π f) (π g) * dist f h = dist f g * dist (π f) (π h) ∧
      dist (π g) (π h) * dist f h = dist g h * dist (π f) (π h) := by
  have hc := hd f h
  have ha := hd f g
  have hb := hd g h
  have h1 := dist_triangle (π f) (π g) (π h)
  have h2 := dist_triangle (π' f) (π' g) (π' h)
  set a₁ := dist (π f) (π g)
  set a₂ := dist (π' f) (π' g)
  set b₁ := dist (π g) (π h)
  set b₂ := dist (π' g) (π' h)
  set c₁ := dist (π f) (π h)
  set c₂ := dist (π' f) (π' h)
  set p := dist f g
  set q := dist g h
  rw [he] at hc ⊢
  have hp : 0 ≤ p := dist_nonneg
  have hq : 0 ≤ q := dist_nonneg
  have hc₁ : c₁ ^ 2 ≤ (a₁ + b₁) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have hc₂ : c₂ ^ 2 ≤ (a₂ + b₂) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have hdot : p * q ≤ a₁ * b₁ + a₂ * b₂ := by nlinarith
  -- equality in the inequality of Cauchy and Schwarz
  have hzero : (a₁ * q - b₁ * p) ^ 2 + (a₂ * q - b₂ * p) ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hdot (mul_nonneg hp hq)
    have e1 : q ^ 2 * p ^ 2 = q ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by rw [ha]
    have e2 : p ^ 2 * q ^ 2 = p ^ 2 * (b₁ ^ 2 + b₂ ^ 2) := by rw [hb]
    linear_combination 2 * this - e1 - e2
  have e₁ : a₁ * q = b₁ * p := by nlinarith [sq_nonneg (a₂ * q - b₂ * p)]
  have hdot' : a₁ * b₁ + a₂ * b₂ ≤ p * q := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), mul_nonneg hp hq]
  have hsum : (a₁ + b₁) ^ 2 = c₁ ^ 2 := by nlinarith
  have hs : a₁ + b₁ = c₁ := (sq_eq_sq₀ (add_nonneg dist_nonneg dist_nonneg) dist_nonneg).1 hsum
  exact ⟨by linear_combination e₁ + p * hs, by linear_combination q * hs - e₁⟩

variable {γ : ℝ → W} {L : ℝ} {x y : W}

/-- The first coordinate of a geodesic moves at constant speed. -/
theorem dist_proj_geodesic (h : IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L) :
    dist (π (γ s)) (π (γ t)) * L = |s - t| * dist (π x) (π y) := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm, this ht hs (le_of_not_ge hst)]
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 h.1
  have key : ∀ {a b c : ℝ}, a ∈ Icc 0 L → b ∈ Icc 0 L → c ∈ Icc 0 L → a ≤ b → b ≤ c →
      dist (π (γ a)) (π (γ b)) * (c - a) = (b - a) * dist (π (γ a)) (π (γ c)) ∧
        dist (π (γ b)) (π (γ c)) * (c - a) = (c - b) * dist (π (γ a)) (π (γ c)) := by
    intro a b c ha hb hc hab hbc
    have e : ∀ {u v : ℝ}, u ∈ Icc 0 L → v ∈ Icc 0 L → u ≤ v → dist (γ u) (γ v) = v - u :=
      fun hu hv huv => by
        rw [dist_geodesic h hu hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
    have := proj_of_dist_add_eq hd (f := γ a) (g := γ b) (h := γ c)
      (by rw [e ha hc (hab.trans hbc), e ha hb hab, e hb hc hbc]; ring)
    rwa [e ha hc (hab.trans hbc), e ha hb hab, e hb hc hbc] at this
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have k1 := (key h0 hs ht hs.1 hst).2
  have k2 := (key h0 ht (right_mem_Icc.2 h.1) ht.1 ht.2).1
  rw [h.2.1, sub_zero] at k1 k2
  rw [h.2.2.1, sub_zero] at k2
  rcases ht.1.eq_or_lt with ht0 | ht0
  · obtain rfl : s = t := le_antisymm hst (ht0 ▸ hs.1)
    simp
  refine mul_right_cancel₀ ht0.ne' ?_
  linear_combination L * k1 + (t - s) * k2

/-- A geodesic gives a geodesic in the first coordinate. -/
theorem isGeodesic_proj (h : IsGeodesic γ L x y) :
    IsGeodesic (fun u => π (γ (u * (L / dist (π x) (π y))))) (dist (π x) (π y)) (π x) (π y) := by
  have hL := h.1
  refine ⟨dist_nonneg, by simp [h.2.1], ?_, fun s hs t ht => ?_⟩
  · beta_reduce
    rcases (dist_nonneg (x := π x) (y := π y)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, h.2.1]
      exact dist_eq_zero.1 h0.symm
    · rw [mul_div_cancel₀ _ h0.ne', h.2.2.1]
  rw [edist_dist]
  congr 1
  rcases (dist_nonneg (x := π x) (y := π y)).eq_or_lt with h0 | h0
  · rw [← h0] at hs ht
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  have hLpos : 0 < L := hL.lt_of_ne fun e => by
    obtain rfl : x = y := dist_eq_zero.1 ((length_eq_dist h).symm.trans e.symm)
    simp at h0
  have hI : ∀ u ∈ Icc 0 (dist (π x) (π y)), u * (L / dist (π x) (π y)) ∈ Icc 0 L := fun u hu =>
    ⟨mul_nonneg hu.1 (div_nonneg hL h0.le), by
      rw [mul_div, div_le_iff₀ h0, mul_comm L]
      exact mul_le_mul_of_nonneg_right hu.2 hL⟩
  have := dist_proj_geodesic hd h (hI s hs) (hI t ht)
  rw [← sub_mul, abs_mul, abs_of_nonneg (div_nonneg hL h0.le)] at this
  refine mul_right_cancel₀ hLpos.ne' (this.trans ?_)
  field_simp

/-- The middle of a geodesic in a coordinate is the coordinate of the middle. -/
theorem proj_mid (h : IsGeodesic γ L x y) :
    π (γ (dist (π x) (π y) / 2 * (L / dist (π x) (π y)))) = π (γ (L / 2)) := by
  rcases (dist_nonneg (x := π x) (y := π y)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [zero_div, zero_mul, h.2.1]
    rcases h.1.eq_or_lt with hL | hL
    · rw [← hL, zero_div, h.2.1]
    have := dist_proj_geodesic hd h (left_mem_Icc.2 h.1) (show L / 2 ∈ Icc 0 L from
      ⟨by linarith, by linarith⟩)
    rw [h.2.1, ← h0, mul_zero, mul_eq_zero] at this
    exact dist_eq_zero.1 (this.resolve_right hL.ne')
  · congr 2
    field_simp

/-- **The midpoint inequality of a product.** -/
theorem isMidpointCN_prod (hX : IsMidpointCN X) (hY : IsMidpointCN Y) : IsMidpointCN W := by
  intro z x y γ L h
  have hd' : ∀ f g, dist f g ^ 2 = dist (π' f) (π' g) ^ 2 + dist (π f) (π g) ^ 2 :=
    fun f g => (hd f g).trans (add_comm _ _)
  have h1 := hX (π z) _ _ _ _ (isGeodesic_proj hd h)
  have h2 := hY (π' z) _ _ _ _ (isGeodesic_proj hd' h)
  simp only [← dist_edist] at h1 h2
  rw [proj_mid hd h] at h1
  rw [proj_mid hd' h] at h2
  simp only [← dist_edist, length_eq_dist h, hd]
  rw [length_eq_dist h] at h1 h2
  linarith

omit hd in
/-- The midpoint inequality is kept by isometries. -/
theorem IsMidpointCN.of_isometryEquiv (h : IsMidpointCN X) (e : X ≃ᵢ Y) : IsMidpointCN Y := by
  intro z x y γ L hγ
  have := h (e.symm z) (e.symm x) (e.symm y) (fun t => e.symm (γ t)) L
    ⟨hγ.1, congrArg e.symm hγ.2.1, congrArg e.symm hγ.2.2.1,
      fun s hs t ht => (e.symm.edist_eq _ _).trans (hγ.2.2.2 s hs t ht)⟩
  simpa only [e.symm.edist_eq] using this

end GarsideBaxter.CATZero
