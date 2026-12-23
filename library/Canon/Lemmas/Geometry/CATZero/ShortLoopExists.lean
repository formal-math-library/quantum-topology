/-
Bigons give short loops at the origin.
-/
import Canon.Lemmas.Geometry.CATZero.BigonCorner
import Canon.Lemmas.Geometry.CATZero.ShortLoop
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Bigons give short loops

In a proper geodesic space with a radial structure that is locally CAT(0) away from the origin,
two different local geodesics with the same ends and missing the origin give a short loop at the
origin: the directions along a shortest bigon.

## Main results

* `Metric.RadialStructure.exists_isShortLoop`: the short loop.
-/

open Set Filter Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

namespace RadialStructure

variable {R : RadialStructure X}

/-- Two curves of directions from one point at straight angle form one curve. -/
theorem inner_ite_eq_cos {F G : ℝ → X} {δ : ℝ} (h0 : F 0 = G 0)
    (hF : ∀ a ∈ Ico 0 δ, ∀ b ∈ Ico 0 δ, R.inner (F a) (F b) = Real.cos (a - b))
    (hG : ∀ a ∈ Ico 0 δ, ∀ b ∈ Ico 0 δ, R.inner (G a) (G b) = Real.cos (a - b))
    (hFG : ∀ a ∈ Ioo 0 δ, ∀ b ∈ Ioo 0 δ, R.inner (F a) (G b) = Real.cos (a + b)) :
    ∀ u ∈ ball 0 δ, ∀ w ∈ ball 0 δ,
      R.inner (if 0 ≤ u then F u else G (-u)) (if 0 ≤ w then F w else G (-w)) =
        Real.cos (u - w) := by
  intro u hu w hw
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu hw
  have mixed : ∀ {a b : ℝ}, 0 ≤ a → a < δ → b < 0 → -δ < b →
      R.inner (F a) (G (-b)) = Real.cos (a - b) := fun {a b} ha ha' hb hb' => by
    rcases ha.eq_or_lt with rfl | ha0
    · rw [h0, hG 0 ⟨le_rfl, ha'⟩ (-b) ⟨by linarith, by linarith⟩, zero_sub, zero_sub, Real.cos_neg]
    · rw [hFG a ⟨ha0, ha'⟩ (-b) ⟨by linarith, by linarith⟩, ← sub_eq_add_neg]
  split_ifs with hu0 hw0 hw0
  · exact hF u ⟨hu0, hu.2⟩ w ⟨hw0, hw.2⟩
  · exact mixed hu0 hu.2 (not_le.1 hw0) hw.1
  · rw [R.inner_comm, mixed hw0 hw.2 (not_le.1 hu0) hu.1, ← Real.cos_neg, neg_sub]
  · rw [hG _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩, ← Real.cos_neg]
    ring_nf

variable [ProperSpace X]

/-- **The directions along a shortest bigon form a short loop.** -/
theorem exists_isShortLoop_of_min_bigon (hG : HasGeodesics X) {c c' : ℝ → X} {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
    (hb : R.IsBigon c c' √(2 - 2 * Real.cos θ) √(2 - 2 * Real.cos θ))
    (hmin : ∀ d d' u u', R.IsBigon d d' u u' → √(2 - 2 * Real.cos θ) ≤ max u u') :
    ∃ ζ, R.IsShortLoop θ ζ := by
  obtain ⟨t₀, ht₀, hne⟩ := hb.ne
  have hrev : R.IsBigon (fun s => c (1 - s)) (fun s => c' (1 - s))
      √(2 - 2 * Real.cos θ) √(2 - 2 * Real.cos θ) :=
    ⟨hb.geodesic.reverse, hb.geodesic'.reverse, by simpa using hb.end_eq,
      by simpa using hb.start_eq, by simpa using hb.end_norm, by simpa using hb.start_norm,
      1 - t₀, ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩, by simpa using hne⟩
  obtain ⟨ε₁, hε₁, hε₁θ, hend⟩ := exists_inner_direction_end hG hθ hθ' hloc hb hmin
  obtain ⟨ε₀, hε₀, hε₀θ, hstart⟩ := exists_inner_direction_end hG hθ hθ' hloc hrev hmin
  obtain ⟨hn, hl⟩ := R.inner_direction hG hθ hθ' hb.geodesic hb.start_norm hb.end_norm
  obtain ⟨hn', hl'⟩ :=
    R.inner_direction hG hθ hθ' hb.geodesic' hb.symm.start_norm hb.symm.end_norm
  set D := R.direction c θ with hD
  set D' := R.direction c' θ with hD'
  have hD0 : D 0 = D' 0 := by
    rw [hD, hD', (R.direction_zero_self c hθ hθ').1, (R.direction_zero_self c' hθ hθ').1,
      hb.start_eq]
  have hDθ : D θ = D' θ := by
    rw [hD, hD', (R.direction_zero_self c hθ hθ').2, (R.direction_zero_self c' hθ hθ').2,
      hb.end_eq]
  have h2 : 0 < 2 * θ := by linarith
  set f : ℝ → X := fun x => if 0 ≤ x then D x else D' (-x) with hf
  set r : ℝ → ℝ := toIocMod h2 (-θ) with hr
  have hrI : ∀ s, r s ∈ Ioc (-θ) θ := fun s => by
    have := toIocMod_mem_Ioc h2 (-θ) s
    rwa [show -θ + 2 * θ = θ by ring] at this
  have hself : ∀ s ∈ Ioc (-θ) θ, r s = s := fun s hs =>
    (toIocMod_eq_self h2).2 (by rwa [show -θ + 2 * θ = θ by ring])
  refine ⟨fun s => f (r s), hθ, hθ',
    fun s => by simp only [hr, toIocMod_add_right], fun s => ?_, fun t => ?_⟩
  · have := hrI s
    simp only [hf]
    split_ifs with h
    exacts [hn _ ⟨h, this.2⟩, hn' _ ⟨by linarith, by linarith [this.1]⟩]
  -- it suffices to look at the parameters in one period
  suffices key : ∀ t ∈ Ioc (-θ) θ, ∃ δ > 0, ∀ u ∈ ball t δ, ∀ w ∈ ball t δ,
      R.inner (f (r u)) (f (r w)) = Real.cos (u - w) by
    obtain ⟨δ, hδ, h⟩ := key (r t) (hrI t)
    set n := toIocDiv h2 (-θ) t
    have ht : r t = t - n • (2 * θ) := by rw [hr, toIocMod]
    refine ⟨δ, hδ, fun u hu w hw => ?_⟩
    have := h (u - n • (2 * θ)) (by rw [mem_ball, Real.dist_eq, ht, sub_sub_sub_cancel_right]
                                    exact hu) (w - n • (2 * θ))
      (by rw [mem_ball, Real.dist_eq, ht, sub_sub_sub_cancel_right]; exact hw)
    simpa only [hr, toIocMod_sub_zsmul, sub_sub_sub_cancel_right] using this
  intro t ht
  rcases ht.2.eq_or_lt with htθ | htθ
  · -- the second end of the bigon
    subst t
    obtain ⟨δ, hδ, hd⟩ := hl θ (right_mem_Icc.2 hθ.le)
    obtain ⟨δ', hδ', hd'⟩ := hl' θ (right_mem_Icc.2 hθ.le)
    set η := min ε₁ (min δ δ') with hη
    have hη0 : 0 < η := lt_min hε₁ (lt_min hδ hδ')
    have hηθ : η ≤ θ := (min_le_left _ _).trans hε₁θ
    have mem : ∀ a ∈ Ico 0 η, θ - a ∈ Icc 0 θ ∩ ball θ δ ∧ θ - a ∈ Icc 0 θ ∩ ball θ δ' :=
      fun a ha => by
        have hI : θ - a ∈ Icc 0 θ := ⟨by linarith [ha.2], by linarith [ha.1]⟩
        have hlt := ha.2
        simp only [hη, lt_min_iff] at hlt
        refine ⟨⟨hI, ?_⟩, hI, ?_⟩ <;>
          rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ha.1]
        exacts [hlt.2.1, hlt.2.2]
    have hF : ∀ a ∈ Ico 0 η, ∀ b ∈ Ico 0 η,
        R.inner (D' (θ - a)) (D' (θ - b)) = Real.cos (a - b) := fun a ha b hb₂ => by
      rw [hd' _ (mem a ha).2 _ (mem b hb₂).2, ← Real.cos_neg]
      ring_nf
    have hG' : ∀ a ∈ Ico 0 η, ∀ b ∈ Ico 0 η,
        R.inner (D (θ - a)) (D (θ - b)) = Real.cos (a - b) := fun a ha b hb₂ => by
      rw [hd _ (mem a ha).1 _ (mem b hb₂).1, ← Real.cos_neg]
      ring_nf
    have hH : ∀ u ∈ ball θ η, f (r u) =
        if 0 ≤ u - θ then D' (θ - (u - θ)) else D (θ - -(u - θ)) := fun u hu => by
      rw [mem_ball, Real.dist_eq, abs_lt] at hu
      rcases le_or_gt u θ with hle | hlt
      · rw [hself u ⟨by linarith, hle⟩]
        simp only [hf]
        rw [if_pos (by linarith : 0 ≤ u)]
        rcases hle.eq_or_lt with rfl | hlt
        · simp [hDθ]
        · rw [if_neg (by linarith), neg_sub, sub_sub_cancel]
      · have : r u = u - 2 * θ := by
          rw [← hself (u - 2 * θ) ⟨by linarith, by linarith⟩, hr, toIocMod_sub]
        rw [this]
        simp only [hf]
        rw [if_neg (by linarith), if_pos (by linarith)]
        congr 1
        ring
    refine ⟨η, hη0, fun u hu w hw => ?_⟩
    have hs : ∀ x ∈ ball θ η, x - θ ∈ ball 0 η := fun x hx => by
      rwa [mem_ball, Real.dist_eq, sub_zero, ← Real.dist_eq]
    have h := R.inner_ite_eq_cos (F := fun a => D' (θ - a)) (G := fun a => D (θ - a))
      (by simp [hDθ]) hF hG' (fun a ha b hb₂ => by
        rw [R.inner_comm, hend b ⟨hb₂.1, hb₂.2.trans_le (min_le_left _ _)⟩ a
          ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩, add_comm]) _ (hs u hu) _ (hs w hw)
    rw [sub_sub_sub_cancel_right] at h
    rw [hH u hu, hH w hw]
    exact h
  rcases lt_trichotomy 0 t with ht0 | rfl | ht0
  · obtain ⟨δ, hδ, hd⟩ := hl t ⟨ht0.le, htθ.le⟩
    refine ⟨min δ (min t (θ - t)), lt_min hδ (lt_min ht0 (by linarith)), fun u hu w hw => ?_⟩
    have hx : ∀ x ∈ ball t (min δ (min t (θ - t))),
        f (r x) = D x ∧ x ∈ Icc 0 θ ∩ ball t δ := fun x hx => by
      simp only [mem_ball, Real.dist_eq, lt_min_iff, abs_lt] at hx
      rw [hself x ⟨by linarith, by linarith⟩]
      simp only [hf]
      exact ⟨if_pos (by linarith), ⟨by linarith, by linarith⟩,
        by rw [mem_ball, Real.dist_eq, abs_lt]; exact hx.1⟩
    rw [(hx u hu).1, (hx w hw).1]
    exact hd u (hx u hu).2 w (hx w hw).2
  · -- the first end of the bigon
    obtain ⟨δ, hδ, hd⟩ := hl 0 (left_mem_Icc.2 hθ.le)
    obtain ⟨δ', hδ', hd'⟩ := hl' 0 (left_mem_Icc.2 hθ.le)
    set η := min ε₀ (min δ δ') with hη
    have hη0 : 0 < η := lt_min hε₀ (lt_min hδ hδ')
    have hηθ : η ≤ θ := (min_le_left _ _).trans hε₀θ
    have mem : ∀ a ∈ Ico 0 η, a ∈ Icc 0 θ ∩ ball 0 δ ∧ a ∈ Icc 0 θ ∩ ball 0 δ' := fun a ha => by
      have hI : a ∈ Icc 0 θ := ⟨ha.1, by linarith [ha.2]⟩
      have hlt := ha.2
      simp only [hη, lt_min_iff] at hlt
      refine ⟨⟨hI, ?_⟩, hI, ?_⟩ <;> rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
      exacts [hlt.2.1, hlt.2.2]
    refine ⟨η, hη0, fun u hu w hw => ?_⟩
    have h := R.inner_ite_eq_cos hD0 (fun a ha b hb₂ => hd a (mem a ha).1 b (mem b hb₂).1)
      (fun a ha b hb₂ => hd' a (mem a ha).2 b (mem b hb₂).2) (fun a ha b hb₂ => by
        have := hstart a ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩ b
          ⟨hb₂.1, hb₂.2.trans_le (min_le_left _ _)⟩
        rwa [R.direction_reverse c hθ hθ' ⟨by linarith [ha.2], by linarith [ha.1]⟩,
          R.direction_reverse c' hθ hθ' ⟨by linarith [hb₂.2], by linarith [hb₂.1]⟩,
          sub_sub_cancel, sub_sub_cancel] at this) u hu w hw
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu hw
    rw [hself u ⟨by linarith, by linarith⟩, hself w ⟨by linarith, by linarith⟩]
    exact h
  · obtain ⟨δ, hδ, hd⟩ := hl' (-t) ⟨by linarith, by linarith [ht.1]⟩
    refine ⟨min δ (min (-t) (t + θ)), lt_min hδ (lt_min (by linarith) (by linarith [ht.1])),
      fun u hu w hw => ?_⟩
    have hx : ∀ x ∈ ball t (min δ (min (-t) (t + θ))),
        f (r x) = D' (-x) ∧ -x ∈ Icc 0 θ ∩ ball (-t) δ := fun x hx => by
      simp only [mem_ball, Real.dist_eq, lt_min_iff, abs_lt] at hx
      rw [hself x ⟨by linarith, by linarith⟩]
      simp only [hf]
      exact ⟨if_neg (by linarith), ⟨by linarith, by linarith⟩,
        by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    rw [(hx u hu).1, (hx w hw).1, hd _ (hx u hu).2 _ (hx w hw).2, ← Real.cos_neg]
    ring_nf

/-- **Two local geodesics that miss the origin and differ give a short loop.** -/
theorem exists_isShortLoop (hG : HasGeodesics X) (hdist : ∀ x y : X, dist x y = 0 → x = y)
    (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r)) {γ γ' : ℝ → X}
    {L L' : ℝ} (hγ : IsLocalGeodesicOn γ L (Icc 0 1)) (hγ' : IsLocalGeodesicOn γ' L' (Icc 0 1))
    (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1) (hL : L < dist R.origin (γ 0) + dist R.origin (γ 1))
    (hL' : L' < dist R.origin (γ 0) + dist R.origin (γ 1)) (hne : ¬ EqOn γ γ' (Icc 0 1)) :
    ∃ θ ζ, R.IsShortLoop θ ζ := by
  set a := dist R.origin (γ 0)
  set b := dist R.origin (γ 1)
  have hd := hγ.dist_le (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [zero_sub, abs_neg, abs_one, mul_one] at hd
  have ha : 0 < a := by
    by_contra h
    linarith [dist_triangle R.origin (γ 0) (γ 1), dist_nonneg (x := R.origin) (y := γ 0)]
  have hb : 0 < b := by
    by_contra h
    linarith [dist_triangle_right R.origin (γ 0) (γ 1), dist_nonneg (x := R.origin) (y := γ 1)]
  obtain ⟨hg, hg0, hg1⟩ := isLocalGeodesicOn_rescale (R := R) hG hγ (inv_pos.2 ha) (inv_pos.2 hb)
  obtain ⟨hg', hg0', hg1'⟩ :=
    isLocalGeodesicOn_rescale (R := R) hG hγ' (inv_pos.2 ha) (inv_pos.2 hb)
  have hspeed : ∀ {g : ℝ → X} {M : ℝ}, g 0 = γ 0 → g 1 = γ 1 → 0 ≤ M → M < a + b →
      R.rescaleSpeed g M a⁻¹ b⁻¹ < 2 := fun {g M} e0 e1 hM hM' => by
    rw [rescaleSpeed, Real.sqrt_lt' two_pos, e0, e1]
    change a⁻¹ ^ 2 * a ^ 2 + b⁻¹ ^ 2 * b ^ 2 - a⁻¹ * b⁻¹ * (a ^ 2 + b ^ 2 - M ^ 2) < 2 ^ 2
    have : a⁻¹ ^ 2 * a ^ 2 + b⁻¹ ^ 2 * b ^ 2 - a⁻¹ * b⁻¹ * (a ^ 2 + b ^ 2 - M ^ 2) =
        4 - ((a + b) ^ 2 - M ^ 2) / (a * b) := by
      field_simp
      ring
    rw [this]
    have := div_pos (sub_pos.2 (pow_lt_pow_left₀ hM' hM two_ne_zero)) (mul_pos ha hb)
    linarith
  have hbig : R.IsBigon (R.rescale γ a⁻¹ b⁻¹) (R.rescale γ' a⁻¹ b⁻¹)
      (R.rescaleSpeed γ L a⁻¹ b⁻¹) (R.rescaleSpeed γ' L' a⁻¹ b⁻¹) := by
    refine ⟨hg, hg', by rw [hg0, hg0', h0], by rw [hg1, hg1', h1], ?_, ?_, ?_⟩
    · rw [hg0, R.dist_origin_scale (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne']
    · rw [hg1, R.dist_origin_scale (inv_nonneg.2 hb.le), inv_mul_cancel₀ hb.ne']
    · by_contra hall
      push Not at hall
      exact hne (eqOn_of_rescale_eqOn (inv_pos.2 ha) (inv_pos.2 hb) fun t ht =>
        hdist _ _ (le_antisymm (hall t ht) dist_nonneg))
  obtain ⟨c, c', w, w', hc, hw, hw', hmin⟩ := exists_min_bigon hdist hloc hbig
    (hspeed rfl rfl (hγ.speed_nonneg zero_lt_one) hL)
    (hspeed h0.symm h1.symm (hγ'.speed_nonneg zero_lt_one) hL')
  obtain rfl := eq_of_min_bigon hG hloc hc hw hw' hmin
  have hw0 : 0 < w := by
    by_contra h
    obtain ⟨t, ht, hne'⟩ := hc.ne
    have := le_antisymm (not_lt.1 h) (hc.geodesic.speed_nonneg zero_lt_one)
    subst this
    have e₁ := hc.geodesic.dist_le ht (left_mem_Icc.2 zero_le_one)
    have e₂ := hc.geodesic'.dist_le ht (left_mem_Icc.2 zero_le_one)
    rw [zero_mul] at e₁ e₂
    rw [← hc.start_eq] at e₂
    linarith [dist_triangle_right (c t) (c' t) (c 0)]
  obtain ⟨θ, hθ, hθ', rfl⟩ := exists_angle hw0 hw
  obtain ⟨ζ, hζ⟩ := exists_isShortLoop_of_min_bigon hG hθ hθ' hloc hc
    (fun d d' u u' h => max_self √(2 - 2 * Real.cos θ) ▸ hmin d d' u u' h)
  exact ⟨θ, ζ, hζ⟩

end RadialStructure

end Metric
