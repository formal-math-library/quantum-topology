/-
The sine near a parameter, and where a level set of the sine starts.
-/
import Canon.Lemmas.Kontsevich.MorseLinks

/-!
# Where the sine enters a band

The height of the round unknot is the sine of the parameter, so its slices are read on the sine.
This file holds the facts on real sets and on the sine that this needs; none of them mentions a
knot.

* `Kontsevich.start_iff_eventually`: a set of reals starts at `s` (it holds an interval
  `[s, s + ε]` and no interval `(s - ε, s)`) when `s` lies in it, the points just after `s` lie in
  it, and the points just before `s` do not all lie in it.
* `Kontsevich.sin_start_iff`: the set of the parameters at which the sine lies in `[a, b]` starts
  where the sine crosses the level `a` upwards or the level `b` downwards.
* `Kontsevich.le_sin_of_mem_Icc`, `Kontsevich.sin_le_of_le_arcsin`,
  `Kontsevich.sin_le_of_pi_sub_arcsin_le`: bounds for the sine between two points of one height.
-/

open Set Filter Topology

namespace Kontsevich

/-! ### Where a set of reals starts -/

/-- A set of reals holds an interval `[s, s + ε]` and no interval `(s - ε, s)` exactly when `s`
lies in it, the points just after `s` lie in it, and the points just before `s` do not all lie
in it. -/
theorem start_iff_eventually {A : Set ℝ} {s : ℝ} :
    ((∃ ε > 0, Icc s (s + ε) ⊆ A) ∧ ∀ ε > 0, ¬ Ioo (s - ε) s ⊆ A) ↔
      s ∈ A ∧ (∀ᶠ u in 𝓝[>] s, u ∈ A) ∧ ¬ ∀ᶠ u in 𝓝[<] s, u ∈ A := by
  constructor
  · rintro ⟨⟨ε, hε, hsub⟩, hleft⟩
    refine ⟨hsub ⟨le_rfl, by linarith⟩, ?_, fun hl => ?_⟩
    · exact mem_nhdsGT_iff_exists_Ioo_subset.2
        ⟨s + ε, by simpa using hε, fun u hu => hsub ⟨hu.1.le, hu.2.le⟩⟩
    · obtain ⟨l, hl', hsub'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hl
      exact hleft (s - l) (sub_pos.2 hl') (by rwa [sub_sub_cancel])
  · rintro ⟨hs, hr, hl⟩
    obtain ⟨t, hts, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
    have hts' : s < t := hts
    refine ⟨⟨(t - s) / 2, by linarith, fun u hu => ?_⟩, fun ε hε hsub => hl ?_⟩
    · rcases eq_or_lt_of_le hu.1 with h | h
      · exact h ▸ hs
      · exact ht ⟨h, by linarith [hu.2]⟩
    · exact mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨s - ε, by simpa using hε, hsub⟩

/-! ### The sine near a parameter -/

/-- Near a parameter `s`, the cosine at the midpoint of `s` and `u` has the sign of the cosine
at `s`, and `u` is at distance less than `π` from `s`. -/
theorem eventually_cos_midpoint (s : ℝ) :
    ∀ᶠ u in 𝓝 s, (0 < Real.cos s → 0 < Real.cos ((u + s) / 2)) ∧
      (Real.cos s < 0 → Real.cos ((u + s) / 2) < 0) ∧ |u - s| < Real.pi := by
  have hc : ContinuousAt (fun u : ℝ => Real.cos ((u + s) / 2)) s := by fun_prop
  have hval : Real.cos ((s + s) / 2) = Real.cos s := by rw [add_self_div_two]
  have h1 : ∀ᶠ u in 𝓝 s, 0 < Real.cos s → 0 < Real.cos ((u + s) / 2) := by
    by_cases h : 0 < Real.cos s
    · have h' : 0 < (fun u : ℝ => Real.cos ((u + s) / 2)) s := by
        change 0 < Real.cos ((s + s) / 2)
        rw [hval]
        exact h
      exact (hc.eventually (lt_mem_nhds h')).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u hu => absurd hu h
  have h2 : ∀ᶠ u in 𝓝 s, Real.cos s < 0 → Real.cos ((u + s) / 2) < 0 := by
    by_cases h : Real.cos s < 0
    · have h' : (fun u : ℝ => Real.cos ((u + s) / 2)) s < 0 := by
        change Real.cos ((s + s) / 2) < 0
        rw [hval]
        exact h
      exact (hc.eventually (gt_mem_nhds h')).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u hu => absurd hu h
  have hd : ContinuousAt (fun u : ℝ => |u - s|) s := by fun_prop
  have h3 : ∀ᶠ u in 𝓝 s, |u - s| < Real.pi :=
    hd.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3 using ⟨hu1, hu2, hu3⟩

/-- Just after a parameter with positive cosine the sine is larger. -/
theorem eventually_sin_gt_right {s : ℝ} (h : 0 < Real.cos s) :
    ∀ᶠ u in 𝓝[>] s, Real.sin s < Real.sin u := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cos_midpoint s), self_mem_nhdsWithin]
    with u ⟨hu1, _, hu3⟩ hu
  have hus : s < u := hu
  rw [abs_lt] at hu3
  have := Real.sin_sub_sin u s
  have h4 : 0 < Real.sin ((u - s) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  nlinarith [mul_pos h4 (hu1 h)]

/-- Just before a parameter with positive cosine the sine is smaller. -/
theorem eventually_sin_lt_left {s : ℝ} (h : 0 < Real.cos s) :
    ∀ᶠ u in 𝓝[<] s, Real.sin u < Real.sin s := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cos_midpoint s), self_mem_nhdsWithin]
    with u ⟨hu1, _, hu3⟩ hu
  have hus : u < s := hu
  rw [abs_lt] at hu3
  have := Real.sin_sub_sin u s
  have h4 : Real.sin ((u - s) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
  nlinarith [mul_pos (neg_pos.2 h4) (hu1 h)]

/-- Just after a parameter with negative cosine the sine is smaller. -/
theorem eventually_sin_lt_right {s : ℝ} (h : Real.cos s < 0) :
    ∀ᶠ u in 𝓝[>] s, Real.sin u < Real.sin s := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cos_midpoint s), self_mem_nhdsWithin]
    with u ⟨_, hu2, hu3⟩ hu
  have hus : s < u := hu
  rw [abs_lt] at hu3
  have := Real.sin_sub_sin u s
  have h4 : 0 < Real.sin ((u - s) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  nlinarith [mul_pos h4 (neg_pos.2 (hu2 h))]

/-- Just before a parameter with negative cosine the sine is larger. -/
theorem eventually_sin_gt_left {s : ℝ} (h : Real.cos s < 0) :
    ∀ᶠ u in 𝓝[<] s, Real.sin s < Real.sin u := by
  filter_upwards [nhdsWithin_le_nhds (eventually_cos_midpoint s), self_mem_nhdsWithin]
    with u ⟨_, hu2, hu3⟩ hu
  have hus : u < s := hu
  rw [abs_lt] at hu3
  have := Real.sin_sub_sin u s
  have h4 : Real.sin ((u - s) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
  nlinarith [mul_pos (neg_pos.2 h4) (neg_pos.2 (hu2 h))]

/-- The sine is symmetric about a parameter at which the cosine vanishes. -/
theorem sin_reflect {s : ℝ} (h : Real.cos s = 0) (u : ℝ) :
    Real.sin (2 * s - u) = Real.sin u := by
  rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, h]
  ring

/-! ### Where the sine enters a band -/

/-- The set of the parameters at which the sine lies in `[a, b]`, for `a < b`, starts at `s`
exactly when the sine crosses the level `a` upwards or the level `b` downwards at `s`. -/
theorem sin_start_iff {a b s : ℝ} (hab : a < b) :
    ((∃ ε > 0, Icc s (s + ε) ⊆ Real.sin ⁻¹' Icc a b) ∧
        ∀ ε > 0, ¬ Ioo (s - ε) s ⊆ Real.sin ⁻¹' Icc a b) ↔
      (Real.sin s = a ∧ 0 < Real.cos s) ∨ (Real.sin s = b ∧ Real.cos s < 0) := by
  rw [start_iff_eventually]
  simp only [mem_preimage, mem_Icc]
  have hcont : ContinuousAt Real.sin s := Real.continuous_sin.continuousAt
  constructor
  · rintro ⟨⟨h1, h2⟩, hr, hl⟩
    rcases lt_trichotomy (Real.cos s) 0 with hc | hc | hc
    · refine Or.inr ⟨?_, hc⟩
      by_contra hne
      have hlt : Real.sin s < b := lt_of_le_of_ne h2 hne
      refine hl ?_
      filter_upwards [eventually_sin_gt_left hc,
        nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds hlt))] with u hu1 hu2
      exact ⟨h1.trans hu1.le, hu2.le⟩
    · exfalso
      refine hl ?_
      have ht : Tendsto (fun u : ℝ => 2 * s - u) (𝓝[<] s) (𝓝[>] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : ContinuousAt (fun u : ℝ => 2 * s - u) s := by fun_prop
          have h' := this.tendsto
          rw [show 2 * s - s = s by ring] at h'
          exact h'.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have : u < s := hu
          change s < 2 * s - u
          linarith
      have := ht.eventually hr
      simpa only [sin_reflect hc] using this
    · refine Or.inl ⟨?_, hc⟩
      by_contra hne
      have hlt : a < Real.sin s := lt_of_le_of_ne h1 (Ne.symm hne)
      refine hl ?_
      filter_upwards [eventually_sin_lt_left hc,
        nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hlt))] with u hu1 hu2
      exact ⟨hu2.le, hu1.le.trans h2⟩
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · refine ⟨⟨le_rfl, hab.le⟩, ?_, fun hl => ?_⟩
      · filter_upwards [eventually_sin_gt_right hc,
          nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds hab))] with u hu1 hu2
        exact ⟨hu1.le, hu2.le⟩
      · obtain ⟨u, hu1, hu2⟩ := (hl.and (eventually_sin_lt_left hc)).exists
        exact absurd hu1.1 (not_le.2 hu2)
    · refine ⟨⟨hab.le, le_rfl⟩, ?_, fun hl => ?_⟩
      · filter_upwards [eventually_sin_lt_right hc,
          nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds hab))] with u hu1 hu2
        exact ⟨hu2.le, hu1.le⟩
      · obtain ⟨u, hu1, hu2⟩ := (hl.and (eventually_sin_gt_left hc)).exists
        exact absurd hu1.2 (not_le.2 hu2)

/-! ### The sine between two points of one height -/

/-- On the rising half of the circle and over its top, the sine is at least `a` between the two
points of height `a`. -/
theorem le_sin_of_mem_Icc {a v : ℝ} (h1 : -1 ≤ a) (h2 : a ≤ 1) (hv1 : Real.arcsin a ≤ v)
    (hv2 : v ≤ Real.pi - Real.arcsin a) : a ≤ Real.sin v := by
  have hlow := Real.neg_pi_div_two_le_arcsin a
  rcases le_or_gt v (Real.pi / 2) with hv | hv
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two hlow hv hv1
    rwa [Real.sin_arcsin h1 h2] at this
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two hlow (show Real.pi - v ≤ Real.pi / 2 by linarith)
      (show Real.arcsin a ≤ Real.pi - v by linarith)
    rwa [Real.sin_arcsin h1 h2, Real.sin_pi_sub] at this

/-- On the rising half of the circle the sine is at most `b` up to the point of height `b`. -/
theorem sin_le_of_le_arcsin {b v : ℝ} (h1 : -1 ≤ b) (h2 : b ≤ 1) (hv1 : -(Real.pi / 2) ≤ v)
    (hv2 : v ≤ Real.arcsin b) : Real.sin v ≤ b := by
  have := Real.sin_le_sin_of_le_of_le_pi_div_two hv1 (Real.arcsin_le_pi_div_two b) hv2
  rwa [Real.sin_arcsin h1 h2] at this

/-- On the falling half of the circle the sine is at most `b` from the point of height `b`
on. -/
theorem sin_le_of_pi_sub_arcsin_le {b v : ℝ} (h1 : -1 ≤ b) (h2 : b ≤ 1)
    (hv1 : Real.pi - Real.arcsin b ≤ v) (hv2 : v ≤ 3 * Real.pi / 2) : Real.sin v ≤ b := by
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi / 2) ≤ Real.pi - v by linarith)
    (Real.arcsin_le_pi_div_two b) (show Real.pi - v ≤ Real.arcsin b by linarith)
  rwa [Real.sin_arcsin h1 h2, Real.sin_pi_sub] at this

end Kontsevich
