/-
Signs which jump across the hypersurfaces of collars.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionSliceDuals

/-!
# Signs across collars

## Main results

* `FarTopology.Excision.exists_jump`: signs which are given near each point and come from a
  function off a collared hypersurface come from a function which jumps there.
* `FarTopology.Excision.exists_circleMap`: a map to the circle which turns across collars.
-/

open Set Filter Topology

namespace FarTopology.Excision

/-- A function which is locally constant above the height zero is constant there near a point. -/
private theorem exists_eq_above {Z : Type*} [TopologicalSpace Z] {f : Z × ℝ → ℤˣ} {p : Z}
    (h : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), 0 < q.2 → ∀ᶠ q' in 𝓝 q, f q' = f q) :
    ∃ a, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), 0 < q.2 → f q = a := by
  rw [nhds_prod_eq] at h
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.1 h
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  have h1 {z s} (hz : z ∈ V) (hs : s ∈ Ioo 0 δ) : ∀ᶠ q' in 𝓝 (z, s), f q' = f (z, s) :=
    hVW ⟨hz, hδW (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩ hs.1
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have h2 : ∀ᶠ z in 𝓝 p, f (z, δ / 2) = f (p, δ / 2) :=
    (by fun_prop : ContinuousAt (fun z => (z, δ / 2)) p).eventually (h1 (mem_of_mem_nhds hV) hδ2)
  refine ⟨f (p, δ / 2), ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem hV h2) (Metric.ball_mem_nhds _ hδ)] with q hq hq0
  rw [Real.ball_eq_Ioo] at hq
  refine Eq.trans ?_ hq.1.2
  refine isPreconnected_Ioo.constant (f := fun s => f (q.1, s)) (fun s hs => ?_)
    ⟨hq0, by linarith [hq.2.2]⟩ hδ2
  have h3 : ∀ᶠ s' in 𝓝 s, f (q.1, s') = f (q.1, s) :=
    (by fun_prop : ContinuousAt (fun s' => (q.1, s')) s).eventually (h1 hq.1.1 hs)
  exact (continuousAt_const.congr (h3.mono fun _ h => h.symm)).continuousWithinAt

/-- A function which is locally constant off the height zero is constant near a point on either
side. -/
private theorem exists_eq_sides {Z : Type*} [TopologicalSpace Z] {f : Z × ℝ → ℤˣ} {p : Z}
    (h : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), q.2 ≠ 0 → ∀ᶠ q' in 𝓝 q, f q' = f q) :
    ∃ a b, ∀ᶠ q in 𝓝 (p, (0 : ℝ)), (0 < q.2 → f q = a) ∧ (q.2 < 0 → f q = b) := by
  have h1 : ContinuousAt (fun q : Z × ℝ => (q.1, -q.2)) (p, 0) := by fun_prop
  have h2 : Tendsto (fun q : Z × ℝ => (q.1, -q.2)) (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    simpa [ContinuousAt] using h1
  obtain ⟨a, ha⟩ := exists_eq_above (h.mono fun q h hq => h hq.ne')
  obtain ⟨b, hb⟩ := exists_eq_above (f := fun q => f (q.1, -q.2)) ((h2.eventually h).mono
    fun q h hq => (by fun_prop : ContinuousAt (fun q : Z × ℝ => (q.1, -q.2)) q).eventually
      (h (neg_ne_zero.2 hq.ne')))
  refine ⟨a, b, ?_⟩
  filter_upwards [ha, h2.eventually hb] with q h3 h4
  exact ⟨h3, fun h => by simpa using h4 (neg_pos.2 h)⟩

variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z] {c : Z × ℝ → M} {R : Set M}
  {σ : M → M → ℤˣ} {ε : M → ℤˣ}

/-- **Signs across a collar.**  Signs which are given near each point, up to one sign, and which
come from a function off the hypersurface of a collar, come from a function which jumps there. -/
theorem exists_jump (hc : IsOpenEmbedding c) (hT : IsClosed (range fun p => c (p, 0)))
    (hR : IsOpen R)
    (hσ : ∀ m ∈ R, ∀ᶠ m' in 𝓝 m, ∀ᶠ z in 𝓝 m', σ m z = σ m m' * σ m' z)
    (hε : ∀ m ∈ R \ range fun p => c (p, 0), ∀ᶠ z in 𝓝 m, ε z = ε m * σ m z) :
    ∃ (e : Z → ℤˣ) (ε' : M → ℤˣ), (∀ p, c (p, 0) ∈ R → ∀ᶠ p' in 𝓝 p, e p' = e p) ∧
      (∀ m ∈ R \ range fun p => c (p, 0), ∀ᶠ z in 𝓝 m, ε' z = ε' m * σ m z) ∧
      ∀ p, c (p, 0) ∈ R → ∀ᶠ q in 𝓝 (p, 0), ε' (c q) =
        ε' (c (p, 0)) * σ (c (p, 0)) (c q) * if q.2 < 0 then e p else 1 := by
  have h0 {q : Z × ℝ} (hq : q.2 ≠ 0) : c q ∉ range fun p => c (p, 0) := by
    rintro ⟨p, hp⟩
    exact hq (congrArg Prod.snd (hc.injective hp)).symm
  have h1 : ∀ p, c (p, 0) ∈ R → ∃ a b, ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
      (0 < q.2 → ε (c q) * σ (c (p, 0)) (c q) = a) ∧
        (q.2 < 0 → ε (c q) * σ (c (p, 0)) (c q) = b) := fun p hp => by
    refine exists_eq_sides (f := fun q => ε (c q) * σ (c (p, 0)) (c q)) ?_
    have h2 : ContinuousAt c (p, 0) := hc.continuous.continuousAt
    filter_upwards [h2.eventually (hσ _ hp), h2.eventually (hR.mem_nhds hp)] with q h3 h4 h5
    filter_upwards [hc.continuous.continuousAt.eventually h3,
      hc.continuous.continuousAt.eventually (hε _ ⟨h4, h0 h5⟩)] with q' h6 h7
    rw [h6, h7]
    have h8 := Int.units_mul_self (σ (c q) (c q'))
    calc ε (c q) * σ (c q) (c q') * (σ (c (p, 0)) (c q) * σ (c q) (c q'))
        = ε (c q) * σ (c (p, 0)) (c q) * (σ (c q) (c q') * σ (c q) (c q')) := by ac_rfl
      _ = _ := by rw [h8, mul_one]
  choose! a b hab using h1
  have hi : Function.Injective fun p => c (p, 0) := fun p p' h => congrArg Prod.fst (hc.injective h)
  have h2 : ∀ p, c (p, 0) ∈ R → ∀ᶠ p' in 𝓝 p, a p' = a p * σ (c (p, 0)) (c (p', 0)) ∧
      b p' = b p * σ (c (p, 0)) (c (p', 0)) := fun p hp => by
    have h3 : ContinuousAt (fun p' : Z => (p', (0 : ℝ))) p := by fun_prop
    have h4 : ContinuousAt (fun p' => c (p', 0)) p := hc.continuous.continuousAt.comp h3
    filter_upwards [h3.eventually (eventually_eventually_nhds.2 (hab p hp)),
      h4.eventually (hσ _ hp), h4.eventually (hR.mem_nhds hp)] with p' h5 h6 h7
    have h8 := (by fun_prop : ContinuousAt (fun s : ℝ => (p', s)) 0).eventually
      (h5.and ((hab p' h7).and (hc.continuous.continuousAt.eventually h6)))
    obtain ⟨s, hs, hs0⟩ := ((h8.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨t, ht, ht0⟩ := ((h8.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have h9 {x y z u v w : ℤˣ} (h : x * y = u) (h' : x * v = w) (h'' : y = z * v) : w = u * z := by
      rw [← h, ← h', h'', mul_comm z, ← mul_assoc, mul_assoc, Int.units_mul_self, mul_one]
    exact ⟨h9 (hs.1.1 hs0) (hs.2.1.1 hs0) hs.2.2, h9 (ht.1.2 ht0) (ht.2.1.2 ht0) ht.2.2⟩
  refine ⟨fun p => a p * b p, Function.extend (fun p => c (p, 0)) a ε, fun p hp => ?_,
    fun m hm => ?_, fun p hp => ?_⟩
  · filter_upwards [h2 p hp] with p' h3
    rw [h3.1, h3.2, mul_mul_mul_comm, Int.units_mul_self, mul_one]
  · filter_upwards [hε m hm, hT.isOpen_compl.mem_nhds hm.2] with z h3 h4
    rw [Function.extend_apply' _ _ _ h4, Function.extend_apply' _ _ _ hm.2, h3]
  · rw [hi.extend_apply]
    have h3 : ContinuousAt (Prod.fst : Z × ℝ → Z) (p, 0) := by fun_prop
    filter_upwards [hab p hp, h3.eventually (h2 p hp)] with q h4 h5
    obtain ⟨p', s⟩ := q
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [Function.extend_apply' _ _ _ (h0 hs.ne), if_pos hs, ← h4.2 hs, mul_mul_mul_comm,
        Int.units_mul_self, one_mul, mul_left_comm, Int.units_mul_self, mul_one]
    · rw [hi.extend_apply, if_neg (lt_irrefl _), mul_one, h5.1]
    · rw [Function.extend_apply' _ _ _ (h0 hs.ne'), if_neg hs.not_gt, ← h4.1 hs, mul_one,
        mul_assoc, Int.units_mul_self, mul_one]

open Classical in
/-- **A map to the circle which turns across some of several collars**, once each, and which is
`1` on their hypersurfaces alone. -/
theorem exists_circleMap {ι : Type*} {Z : ι → Type*} [∀ k, TopologicalSpace (Z k)]
    {c : (Σ k, Z k × ℝ) → M} (hc : IsOpenEmbedding c) (hb : IsClosed (c '' {q | |q.2.2| ≤ 1}))
    (J : Set ι) : ∃ F : C(M, Circle), (∀ y, F y = 1 → ∃ k ∈ J, ∃ p, c ⟨k, p, 0⟩ = y) ∧
      ∀ k ∈ J, ∀ p, F (c ⟨k, p, 0⟩) = 1 ∧
        ∀ᶠ q in 𝓝 (p, 0), ((F (c ⟨k, q⟩) : ℂ).im < 0 ↔ q.2 < 0) := by
  let g : (Σ k, Z k × ℝ) → Circle := fun q =>
    Circle.exp (Real.pi * if q.1 ∈ J then max (-1) (min q.2.2 1) else 1)
  have hg : Continuous g := by
    refine continuous_sigma fun k => ?_
    by_cases hk : k ∈ J <;> simp only [g, hk, if_true, if_false] <;> fun_prop
  have h1 {q : Σ k, Z k × ℝ} (hq : 1 < |q.2.2|) : g q = Circle.exp Real.pi := by
    simp only [g]
    split_ifs
    · rcases lt_abs.1 hq with h | h
      · rw [min_eq_right h.le, max_eq_right (by norm_num), mul_one]
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · rw [mul_one]
  let F : C(M, Circle) := ⟨Function.extend c g fun _ => Circle.exp Real.pi, by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      rw [← hc.continuousAt_iff, Function.extend_comp hc.injective]
      exact hg.continuousAt
    · refine ContinuousAt.congr (f := fun _ => Circle.exp Real.pi) continuousAt_const ?_
      filter_upwards [hb.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases h : z ∈ range c
      · obtain ⟨q, rfl⟩ := h
        rw [hc.injective.extend_apply, h1 (not_le.1 fun h => hz (mem_image_of_mem _ h))]
      · rw [Function.extend_apply' _ _ _ h]⟩
  have hF (q) : F (c q) = g q := hc.injective.extend_apply g (fun _ => Circle.exp Real.pi) q
  refine ⟨F, fun y hy => ?_, fun k hk p => ⟨by simp [hF, g, hk], ?_⟩⟩
  · by_cases h : y ∈ range c
    · obtain ⟨⟨k, p, s⟩, rfl⟩ := h
      by_cases hk : k ∈ J
      · refine ⟨k, hk, p, ?_⟩
        simp only [hF, g, if_pos hk] at hy
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hy
        have h2 : max (-1) (min s 1) = 2 * n :=
          mul_left_cancel₀ Real.pi_ne_zero (hn.trans (by ring))
        have h3 : (-1 : ℝ) ≤ 2 * n := h2 ▸ le_max_left _ _
        have h4 : 2 * (n : ℝ) ≤ 1 := h2 ▸ max_le (by norm_num) (min_le_right _ _)
        have h5 : n = 0 := by
          have h6 : -1 ≤ 2 * n := by exact_mod_cast h3
          have h7 : 2 * n ≤ 1 := by exact_mod_cast h4
          lia
        rw [h5, Int.cast_zero, mul_zero] at h2
        have h6 : s = 0 := by
          rcases lt_trichotomy s 0 with h | h | h
          · exact absurd h2 (max_lt (by norm_num) ((min_le_left _ _).trans_lt h)).ne
          · exact h
          · exact absurd h2 ((lt_min h one_pos).trans_le (le_max_right _ _)).ne'
        rw [h6]
      · simp only [hF, g, if_neg hk, mul_one] at hy
        exact (GaugeAnalysis.Excision.exp_pi_ne_one hy).elim
    · have h2 : F y = Circle.exp Real.pi :=
        Function.extend_apply' g (fun _ => Circle.exp Real.pi) y h
      exact (GaugeAnalysis.Excision.exp_pi_ne_one (h2.symm.trans hy)).elim
  · have h2 : ContinuousAt (fun q : Z k × ℝ => q.2) (p, 0) := by fun_prop
    filter_upwards [h2.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)] with q hq
    simp only [hF, g, if_pos hk, min_eq_left hq.2.le, max_eq_right hq.1.le, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
    constructor
    · intro h
      by_contra h3
      exact h.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (not_lt.1 h3)) (mul_le_of_le_one_right Real.pi_pos.le hq.2.le))
    · exact fun h => Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos h)
        (by nlinarith [hq.1, Real.pi_pos])

end FarTopology.Excision
