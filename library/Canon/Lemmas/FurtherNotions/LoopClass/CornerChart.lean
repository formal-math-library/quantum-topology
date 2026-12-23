/-
A chart at a double point of a generic closed curve.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Charts
import Canon.Lemmas.FurtherNotions.LoopClass.GenericLoop

/-!
# A chart at a double point

Let the generic closed curve `c` pass through the point `p` at the parameters `s < t`.  There is
a chart at `p` in which the image of `c` is the cross, the first passage runs along the real axis
in the positive direction and the second passage runs along the imaginary axis in the negative
direction; the closed square `|re z| + |im z| ≤ 1` lies in the target of the chart.

* `FurtherNotions.LoopClass.IsCornerChart c T s t e η`: the properties of the chart `e`, where `η` is
  a bound for the distance of the parameters of points in the domain of the chart from `s`, `t`.
* `FurtherNotions.LoopClass.IsGenericLoop.exists_isCornerChart`: existence, in a given open set.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S]

/-- An injective continuous function on an interval around `0` that vanishes at `0` changes its
sign there and takes all small values. -/
theorem exists_sign {f : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hf : ContinuousOn f (Icc (-η) η))
    (hi : InjOn f (Icc (-η) η)) (h0 : f 0 = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ u ∈ Ioc 0 η, 0 < σ * f u) ∧ (∀ u ∈ Ico (-η) 0, σ * f u < 0) ∧
      ∃ r > 0, ∀ y, |y| < r → ∃ u ∈ Icc (-η) η, f u = y := by
  have hl : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith⟩
  have hr : η ∈ Icc (-η) η := ⟨by linarith, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hi with h | h
  · have h1 : f (-η) < 0 := h0 ▸ h hl hz (by linarith)
    have h2 : 0 < f η := h0 ▸ h hz hr hη
    refine ⟨1, Or.inl rfl, fun u hu => ?_, fun u hu => ?_, min (-f (-η)) (f η),
      lt_min (by linarith) h2, fun y hy => ?_⟩
    · rw [one_mul, ← h0]
      exact h hz ⟨by linarith [hu.1], hu.2⟩ hu.1
    · rw [one_mul, ← h0]
      exact h ⟨hu.1, by linarith [hu.2]⟩ hz hu.2
    · have h3 := abs_lt.1 hy
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by linarith : -η ≤ η) hf
        (show y ∈ Icc (f (-η)) (f η) from ⟨by linarith [min_le_left (-f (-η)) (f η)],
          by linarith [min_le_right (-f (-η)) (f η)]⟩)
      exact ⟨u, hu, rfl⟩
  · have h1 : 0 < f (-η) := h0 ▸ h hl hz (by linarith)
    have h2 : f η < 0 := h0 ▸ h hz hr hη
    refine ⟨-1, Or.inr rfl, fun u hu => ?_, fun u hu => ?_, min (f (-η)) (-f η),
      lt_min h1 (by linarith), fun y hy => ?_⟩
    · have h3 : f u < f 0 := h hz ⟨by linarith [hu.1], hu.2⟩ hu.1
      linarith
    · have h3 : f 0 < f u := h ⟨hu.1, by linarith [hu.2]⟩ hz hu.2
      linarith
    · have h3 := abs_lt.1 hy
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (by linarith : -η ≤ η) hf
        (show y ∈ Icc (f η) (f (-η)) from ⟨by linarith [min_le_right (f (-η)) (-f η)],
          by linarith [min_le_left (f (-η)) (-f η)]⟩)
      exact ⟨u, hu, rfl⟩

/-- The linear homeomorphism of the plane that multiplies the real part by `a` and the imaginary
part by `b`. -/
noncomputable def scaleAxes (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : ℂ ≃ₜ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.mulLeft₀ a ha).prodCongr (Homeomorph.mulLeft₀ b hb))).trans
      Complex.equivRealProdCLM.symm.toHomeomorph

/-- The map that scales the axes multiplies the real part by `a`. -/
theorem scaleAxes_re {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (scaleAxes a b ha hb z).re = a * z.re := rfl

/-- The map that scales the axes multiplies the imaginary part by `b`. -/
theorem scaleAxes_im {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    (scaleAxes a b ha hb z).im = b * z.im := rfl

/-- The chart `e` is a *corner chart* of the closed curve `c` of period `T` at the point `p`
through which `c` passes at the parameters `s < t`: it sends `p` to `0`, its target contains the
closed square `|re z| + |im z| ≤ 1`, the image of `c` is the cross, the first passage runs along
the real axis from left to right and the second one along the imaginary axis from above to below;
the points of the curve in the domain of `e` have parameters within `η` of `s` or of `t`, and `p`
is the only double point among them. -/
structure IsCornerChart (c : ℝ → S) (T s t : ℝ) (e : OpenPartialHomeomorph S ℂ) (η : ℝ) :
    Prop where
  pos : 0 < η
  double : c s = c t
  lt_left : s + η < t - η
  lt_right : t + η < s + T - η
  mem : c s ∈ e.source
  apply_eq : e (c s) = 0
  square : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target
  mem_range_iff : ∀ x ∈ e.source, x ∈ range c ↔ e x ∈ cross
  right : ∀ u ∈ Ioo 0 η, c (s + u) ∈ e.source → 0 < (e (c (s + u))).re ∧ (e (c (s + u))).im = 0
  left : ∀ u ∈ Ioo 0 η, c (s - u) ∈ e.source → (e (c (s - u))).re < 0 ∧ (e (c (s - u))).im = 0
  up : ∀ u ∈ Ioo 0 η, c (t - u) ∈ e.source → (e (c (t - u))).re = 0 ∧ 0 < (e (c (t - u))).im
  down : ∀ u ∈ Ioo 0 η, c (t + u) ∈ e.source → (e (c (t + u))).re = 0 ∧ (e (c (t + u))).im < 0
  near : ∀ u, c u ∈ e.source → ∃ v, |v| < η ∧ (Congruent T u (s + v) ∨ Congruent T u (t + v))
  inj : ∀ u v, c u ∈ e.source → c u ≠ c s → c u = c v → Congruent T u v

/-- **A chart at a double point.** A generic closed curve has a corner chart at each double
point, with domain in a given open set. -/
theorem IsGenericLoop.exists_isCornerChart [T2Space S] {c : ℝ → S} {T s t : ℝ}
    (h : IsGenericLoop c T) (hst : s < t) (htT : t < s + T) (hc : c s = c t) {W : Set S}
    (hW : IsOpen W) (hsW : c s ∈ W) : ∃ e η, IsCornerChart c T s t e η ∧ e.source ⊆ W := by
  have hT := h.pos
  have hn : ¬ Congruent T s t := fun hcon => hst.ne (hcon.eq_of_abs_sub_lt hT
    (abs_lt.2 ⟨by linarith, by linarith⟩))
  obtain ⟨hpre, e₀, he₀, he₀0, him, hre⟩ := h.double s t hc hn
  -- a common size for the intervals around `s` and `t`
  obtain ⟨δ₁, hδ₁, -, hi₁⟩ := h.exists_injOn s
  obtain ⟨δ₂, hδ₂, -, hi₂⟩ := h.exists_injOn t
  have hcs : ∀ᶠ u in 𝓝 s, c u ∈ e₀.source :=
    h.continuous.continuousAt (e₀.open_source.mem_nhds he₀)
  have hct : ∀ᶠ u in 𝓝 t, c u ∈ e₀.source :=
    h.continuous.continuousAt (e₀.open_source.mem_nhds (hc ▸ he₀))
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.eventually_nhds_iff.1 (him.and hcs)
  obtain ⟨δ₄, hδ₄, h₄⟩ := Metric.eventually_nhds_iff.1 (hre.and hct)
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η > 0, η < δ₁ ∧ η < δ₂ ∧ η < δ₃ ∧ η < δ₄ ∧
      s + η < t - η ∧ t + η < s + T - η := by
    obtain ⟨a, ha, hab⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ₃ hδ₄)
      (lt_min (show 0 < (t - s) / 2 by linarith) (show 0 < (s + T - t) / 2 by linarith))))
    simp only [lt_min_iff] at hab
    exact ⟨a, ha, hab.1.1, hab.1.2, hab.2.1.1, hab.2.1.2, by linarith [hab.2.2.1],
      by linarith [hab.2.2.2]⟩
  have hs' : ∀ u ∈ Icc (-η) η, (e₀ (c (s + u))).im = 0 ∧ c (s + u) ∈ e₀.source := fun u hu =>
    h₃ (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 hu).trans_lt hη3)
  have ht' : ∀ u ∈ Icc (-η) η, (e₀ (c (t + u))).re = 0 ∧ c (t + u) ∈ e₀.source := fun u hu =>
    h₄ (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 hu).trans_lt hη4)
  -- the two passages run along the axes
  obtain ⟨σ, hσ, hσ1, hσ2, r₁, hr₁, hr₁'⟩ := exists_sign (f := fun u => (e₀ (c (s + u))).re) hη
    (Complex.continuous_re.comp_continuousOn (e₀.continuousOn.comp
      (h.continuous.comp (continuous_const.add continuous_id)).continuousOn
        fun u hu => (hs' u hu).2)) (fun u hu v hv huv => by
      have h1 : e₀ (c (s + u)) = e₀ (c (s + v)) :=
        Complex.ext huv ((hs' u hu).1.trans (hs' v hv).1.symm)
      have h2 := e₀.injOn (hs' u hu).2 (hs' v hv).2 h1
      exact add_left_cancel (hi₁ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hv.1], by linarith [hv.2]⟩ h2)) (by simp [he₀0])
  obtain ⟨τ, hτ, hτ1, hτ2, r₂, hr₂, hr₂'⟩ := exists_sign (f := fun u => (e₀ (c (t + u))).im) hη
    (Complex.continuous_im.comp_continuousOn (e₀.continuousOn.comp
      (h.continuous.comp (continuous_const.add continuous_id)).continuousOn
        fun u hu => (ht' u hu).2)) (fun u hu v hv huv => by
      have h1 : e₀ (c (t + u)) = e₀ (c (t + v)) :=
        Complex.ext ((ht' u hu).1.trans (ht' v hv).1.symm) huv
      have h2 := e₀.injOn (ht' u hu).2 (ht' v hv).2 h1
      exact add_left_cancel (hi₂ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith [hv.1], by linarith [hv.2]⟩ h2)) (by simp [← hc, he₀0])
  -- an open neighbourhood in which the curve has only the two short passages
  have hnear := eventually_exists_near_of_periodic_of_t2 h.continuous hT h.periodic {s, t}
    (p := c s) (fun u hu => (hpre u hu).elim
      (fun ⟨n, hn⟩ => ⟨s, by simp, n, by rw [hn]; ring⟩)
      fun ⟨n, hn⟩ => ⟨t, by simp, n, by rw [hn]; ring⟩) hη
  have hdouble : ∀ᶠ x in 𝓝 (c s),
      x ∉ {p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t} \ {c s} :=
    (h.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx => hx.2 rfl
  have hsmall : ∀ᶠ x in 𝓝 (c s), |(e₀ x).re| < r₁ ∧ |(e₀ x).im| < r₂ := by
    have h1 : ContinuousAt e₀ (c s) := e₀.continuousAt he₀
    have h2 : Filter.Tendsto (fun x => |(e₀ x).re|) (𝓝 (c s)) (𝓝 0) := by
      have := (continuous_abs.comp Complex.continuous_re).continuousAt.comp h1
      simpa [ContinuousAt, he₀0, Function.comp_def] using this
    have h3 : Filter.Tendsto (fun x => |(e₀ x).im|) (𝓝 (c s)) (𝓝 0) := by
      have := (continuous_abs.comp Complex.continuous_im).continuousAt.comp h1
      simpa [ContinuousAt, he₀0, Function.comp_def] using this
    exact (h2.eventually_lt_const hr₁).and (h3.eventually_lt_const hr₂)
  obtain ⟨U, hU, hUo, hsU⟩ := eventually_nhds_iff.1
    ((hnear.and hdouble).and (hsmall.and (hW.mem_nhds hsW)))
  set e₁ := e₀.restrOpen U hUo with he₁
  have hsrc : ∀ x, x ∈ e₁.source ↔ x ∈ e₀.source ∧ x ∈ U := fun x => Iff.rfl
  have hse₁ : c s ∈ e₁.source := ⟨he₀, hsU⟩
  have he₁a : ∀ x, e₁ x = e₀ x := fun x => rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e₁.open_target 0 (by
    have := e₁.map_source hse₁
    rwa [he₁a, he₀0] at this)
  -- the chart with the right signs and scale
  have hσ0 : σ * (2 / ρ) ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
    (by positivity)
  have hτ0 : -τ * (2 / ρ) ≠ 0 := mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num)
    (by positivity)
  have hρ2 : 0 < 2 / ρ := by positivity
  set e := e₁.transHomeomorph (scaleAxes _ _ hσ0 hτ0) with he
  have hre' : ∀ x, (e x).re = σ * (2 / ρ) * (e₀ x).re := fun x => rfl
  have him' : ∀ x, (e x).im = -τ * (2 / ρ) * (e₀ x).im := fun x => rfl
  have hinj : ∀ u v, c u ∈ e.source → c u ≠ c s → c u = c v → Congruent T u v := by
    intro u v hu hne huv
    by_contra hcon
    exact (hU _ hu.2).1.2 ⟨⟨u, v, rfl, huv.symm, hcon⟩, hne⟩
  have hnear' : ∀ u, c u ∈ e.source →
      ∃ v, |v| < η ∧ (Congruent T u (s + v) ∨ Congruent T u (t + v)) := by
    intro u hu
    by_cases hus : c u = c s
    · refine ⟨0, by simpa using hη, ?_⟩
      simpa using hpre u hus
    obtain ⟨τ', hτ', v, hv, hvu⟩ := (hU _ hu.2).1.1 ⟨u, rfl⟩
    have h1 := hinj u _ hu hus hvu.symm
    rcases Finset.mem_insert.1 hτ' with rfl | h2
    · exact ⟨v, hv, Or.inl h1⟩
    · rw [Finset.mem_singleton.1 h2] at h1
      exact ⟨v, hv, Or.inr h1⟩
  refine ⟨e, η, ⟨hη, hc, hη5, hη6, hse₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnear', hinj⟩,
    fun x hx => (hU x hx.2).2.2⟩
  · exact Complex.ext (by rw [hre', he₀0]; simp) (by rw [him', he₀0]; simp)
  · -- the closed square lies in the target
    intro z hz
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hτ1 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hτa : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
    set w : ℂ := ⟨σ * (ρ / 2) * z.re, -τ * (ρ / 2) * z.im⟩ with hw
    have hwρ : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      have h1 := Complex.norm_le_abs_re_add_abs_im w
      have h2 : |w.re| = ρ / 2 * |z.re| := by
        rw [hw, abs_mul, abs_mul, hσa, one_mul, abs_of_pos (half_pos hρ)]
      have h3 : |w.im| = ρ / 2 * |z.im| := by
        rw [hw, abs_mul, abs_mul, abs_neg, hτa, one_mul, abs_of_pos (half_pos hρ)]
      rw [h2, h3] at h1
      nlinarith
    have h1 : scaleAxes _ _ hσ0 hτ0 w = z := by
      refine Complex.ext ?_ ?_
      · rw [scaleAxes_re, hw]
        field_simp
        rw [sq, hσ1, one_mul]
      · rw [scaleAxes_im, hw]
        field_simp
        rw [sq, hτ1, one_mul]
    change (scaleAxes _ _ hσ0 hτ0).symm z ∈ e₁.target
    rw [← h1, Homeomorph.symm_apply_apply]
    exact hball hwρ
  · -- the image of the curve is the cross
    intro x hx
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv, h1 | h1⟩ := hnear' u hx
      · right
        rw [him', h.apply_eq h1, (hs' v ⟨by linarith [(abs_lt.1 hv).1], (abs_lt.1 hv).2.le⟩).1,
          mul_zero]
      · left
        rw [hre', h.apply_eq h1, (ht' v ⟨by linarith [(abs_lt.1 hv).1], (abs_lt.1 hv).2.le⟩).1,
          mul_zero]
    · rintro (h1 | h1)
      · have h2 : (e₀ x).re = 0 := (mul_eq_zero.1 ((hre' x).symm.trans h1)).resolve_left hσ0
        obtain ⟨v, hv, h3⟩ := hr₂' _ (hU x hx.2).2.1.2
        exact ⟨t + v, e₀.injOn (ht' v hv).2 hx.1 (Complex.ext ((ht' v hv).1.trans h2.symm) h3)⟩
      · have h2 : (e₀ x).im = 0 := (mul_eq_zero.1 ((him' x).symm.trans h1)).resolve_left hτ0
        obtain ⟨v, hv, h3⟩ := hr₁' _ (hU x hx.2).2.1.1
        exact ⟨s + v, e₀.injOn (hs' v hv).2 hx.1 (Complex.ext h3 ((hs' v hv).1.trans h2.symm))⟩
  · intro u hu hux
    refine ⟨?_, by rw [him', (hs' u ⟨by linarith [hu.1], hu.2.le⟩).1, mul_zero]⟩
    have h1 := hσ1 u ⟨hu.1, hu.2.le⟩
    rw [hre']
    nlinarith
  · intro u hu hux
    have hmem : -u ∈ Icc (-η) η := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [sub_eq_add_neg]
    refine ⟨?_, by rw [him', (hs' _ hmem).1, mul_zero]⟩
    have h1 := hσ2 (-u) ⟨hmem.1, by linarith [hu.1]⟩
    rw [hre']
    nlinarith
  · intro u hu hux
    have hmem : -u ∈ Icc (-η) η := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [sub_eq_add_neg]
    refine ⟨by rw [hre', (ht' _ hmem).1, mul_zero], ?_⟩
    have h1 := hτ2 (-u) ⟨hmem.1, by linarith [hu.1]⟩
    rw [him']
    nlinarith
  · intro u hu hux
    refine ⟨by rw [hre', (ht' u ⟨by linarith [hu.1], hu.2.le⟩).1, mul_zero], ?_⟩
    have h1 := hτ1 u ⟨hu.1, hu.2.le⟩
    rw [him']
    nlinarith

/-- Parameters strictly between `v` and `v + T` are not congruent to `v`. -/
theorem Congruent.false_of_lt {T u v : ℝ} (h : Congruent T u v) (h₁ : v < u) (h₂ : u < v + T) :
    False := by
  have hT : 0 < T := by linarith
  exact h₁.ne' (h.eq_of_abs_sub_lt hT (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- **The four half axes.** A point of the curve in the domain of a corner chart is the centre or
lies on one of the four half axes, which the curve runs through shortly after and before the two
passages. -/
theorem IsCornerChart.cases {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}
    (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η) {u : ℝ} (hu : c u ∈ e.source) :
    (∃ a ∈ Ioo 0 η, Congruent T u (s + a) ∧ 0 < (e (c u)).re ∧ (e (c u)).im = 0) ∨
    (∃ a ∈ Ioo 0 η, Congruent T u (s - a) ∧ (e (c u)).re < 0 ∧ (e (c u)).im = 0) ∨
    (∃ a ∈ Ioo 0 η, Congruent T u (t - a) ∧ (e (c u)).re = 0 ∧ 0 < (e (c u)).im) ∨
    (∃ a ∈ Ioo 0 η, Congruent T u (t + a) ∧ (e (c u)).re = 0 ∧ (e (c u)).im < 0) ∨
    (c u = c s ∧ e (c u) = 0 ∧ (Congruent T u s ∨ Congruent T u t)) := by
  obtain ⟨v, hv, hc⟩ := he.near u hu
  have hv' := abs_lt.1 hv
  rcases hc with hc | hc
  · rw [h.apply_eq hc] at hu ⊢
    rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · have hmem : -v ∈ Ioo 0 η := ⟨by linarith, by linarith⟩
      have h1 := he.left (-v) hmem (by rwa [sub_neg_eq_add])
      rw [sub_neg_eq_add] at h1
      exact Or.inr (Or.inl ⟨-v, hmem, by rwa [sub_neg_eq_add], h1⟩)
    · rw [add_zero] at hc ⊢
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, he.apply_eq, Or.inl hc⟩)))
    · exact Or.inl ⟨v, ⟨hv0, hv'.2⟩, hc, he.right v ⟨hv0, hv'.2⟩ hu⟩
  · rw [h.apply_eq hc] at hu ⊢
    rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · have hmem : -v ∈ Ioo 0 η := ⟨by linarith, by linarith⟩
      have h1 := he.up (-v) hmem (by rwa [sub_neg_eq_add])
      rw [sub_neg_eq_add] at h1
      exact Or.inr (Or.inr (Or.inl ⟨-v, hmem, by rwa [sub_neg_eq_add], h1⟩))
    · rw [add_zero] at hc ⊢
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he.double.symm, he.double ▸ he.apply_eq, Or.inr hc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ⟨hv0, hv'.2⟩, hc, he.down v ⟨hv0, hv'.2⟩ hu⟩)))

end FurtherNotions.LoopClass
