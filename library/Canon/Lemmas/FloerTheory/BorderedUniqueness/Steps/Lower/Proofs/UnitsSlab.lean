/-
Lemmas only: the band sum near the zeros of a wave, and the set it bounds with the two cores.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# The slab of a band sum

A band sum, the core it replaces and the core along which it runs bound a slab: the rectangle
between the two strands and the annulus below the copy.  Off the band sum and the replaced core
the slab is locally constant, at the missing part of that core it lies above, and near the zeros
of the sine it is only above the other core.  A small graph of a multiple of the sine meets the
band sum at those zeros only.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.band_eq_path`: where a path meets the bands.
* `FloerTheory.BorderedUniqueness.Lower.bandSum_mem_graph`,
  `eventually_mem_bandSum_iff`: the band sum near a small wave and at its zeros.
* `FloerTheory.BorderedUniqueness.Lower.exists_slab`: the slab.
-/

open Set Filter Topology Function Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {K B : Set S}
  {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S} {u₀ w₀ δ ε η : ℝ}
  {c : Fin d → Circle → S}

/-- A path meets the narrow bands at its two ends only, in their coordinates. -/
theorem band_eq_path (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ) {i : Fin d}
    {p : ℝ × ℝ} (hp : |p.2| ≤ δ) {x y : ℝ} (hx : |x| ≤ δ) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : G i p = ψ (x, y)) :
    (i = s ∧ p.2 = y ∧ ∃ m : ℤ, p.1 = u₀ + x + m * (2 * π)) ∨
      i = j ∧ p.2 = 1 - y ∧ ∃ m : ℤ, p.1 = w₀ - x + m * (2 * π) := by
  have h1 : |p.2| < 1 := hp.trans_lt (by linarith [hψ.lt])
  rcases le_or_gt y δ with hlo | hlo
  · have hy' : |y| ≤ δ := by rwa [abs_of_nonneg hy.1]
    rw [hψ.apply_start x y hx hy'] at h
    obtain rfl := hG.eq_of_apply_eq i s p _ h1 (hy'.trans_lt (by linarith [hψ.lt])) h
    obtain ⟨h2, m, hm⟩ := (hG.isBand i).injective p _ h1 (hy'.trans_lt (by linarith [hψ.lt])) h
    exact Or.inl ⟨rfl, h2, m, by linarith⟩
  rcases lt_or_ge y (1 - δ) with hhi | hhi
  · exact absurd h.symm (hψ.apply_between x y hx hlo hhi i p hp)
  · have hy' : |1 - y| ≤ δ := abs_le.2 ⟨by linarith [hy.2, hψ.pos], by linarith⟩
    have e := hψ.apply_end x (1 - y) hx hy'
    rw [sub_sub_cancel] at e
    rw [e] at h
    obtain rfl := hG.eq_of_apply_eq i j p _ h1 (hy'.trans_lt (by linarith [hψ.lt])) h
    obtain ⟨h2, m, hm⟩ := (hG.isBand i).injective p _ h1 (hy'.trans_lt (by linarith [hψ.lt])) h
    exact Or.inr ⟨rfl, h2, m, by linarith⟩

/-- The sine is negative near the start of a path. -/
theorem sin_neg_of_start (hψ : IsBandPath G B s j ψ u₀ w₀ δ) {x : ℝ} (hx : |x| ≤ δ) (m : ℤ) :
    Real.sin (u₀ + x + m * (2 * π)) < 0 := by
  rw [Real.sin_add_int_mul_two_pi,
    show u₀ + x = u₀ + x - π + π by ring, Real.sin_add_pi, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_le.1 hx).1, hψ.start.1])
    (by linarith [(abs_le.1 hx).2, hψ.start.2])

variable (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ)

include hG hψ hc hε hη

/-- A point of the narrow bands on the band sum is on a core or the copy, or near the start or the
end of the path. -/
theorem bandSum_mem_cases {i : Fin d} {p : ℝ × ℝ} (hp : |p.2| ≤ δ)
    (h : G i p ∈ circleSet c) :
    p.2 = 0 ∨ i = j ∧ η ≤ p.2 ∨
      i = s ∧ 0 ≤ p.2 ∧ ∃ x, |x| ≤ δ ∧ ∃ m : ℤ, p.1 = u₀ + x + m * (2 * π) := by
  have h1 : |p.2| < 1 := hp.trans_lt (by linarith [hψ.lt])
  obtain ⟨g, -, -, -, hg, -, hslid⟩ := hc.range_slid
  have hcore : ∀ k t, G i p = G k (t, 0) → p.2 = 0 := fun k t e => by
    obtain rfl := hG.eq_of_apply_eq i k p (t, 0) h1 (by simp) e
    exact ((hG.isBand i).injective p (t, 0) h1 (by simp) e).1
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  rcases eq_or_ne k s with rfl | hks
  · have hstrand : ∀ σ y, |σ| ≤ 1 → y ∈ Icc 0 (1 - η) → G i p = ψ (σ * g y, y) →
        p.2 = 0 ∨ i = j ∧ η ≤ p.2 ∨
          i = k ∧ 0 ≤ p.2 ∧ ∃ x, |x| ≤ δ ∧ ∃ m : ℤ, p.1 = u₀ + x + m * (2 * π) :=
      fun σ y hσ hy e => by
        have hx : |σ * g y| ≤ δ := by
          rw [abs_mul, abs_of_pos (hg y hy).1]
          nlinarith [(hg y hy).1, (hg y hy).2, abs_nonneg σ]
        rcases band_eq_path hG hψ hp hx ⟨hy.1, by linarith [hy.2, hc.pos.2]⟩ e with
          ⟨hi, h2, m, hm⟩ | ⟨hi, h2, -⟩
        · exact Or.inr (Or.inr ⟨hi, h2 ▸ hy.1, _, hx, m, hm⟩)
        · exact Or.inr (Or.inl ⟨hi, by linarith [hy.2]⟩)
    rw [hslid] at hk
    rcases hk with (⟨t, -, e⟩ | ⟨t, -, e⟩) | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · exact Or.inl (hcore _ _ e.symm)
    · have hη1 : |((t, η) : ℝ × ℝ).2| < 1 := by
        rw [abs_of_pos hc.pos.2]; linarith [hψ.lt]
      obtain rfl := hG.eq_of_apply_eq i j p (t, η) h1 hη1 e.symm
      exact Or.inr (Or.inl ⟨rfl, ((hG.isBand i).injective p (t, η) h1 hη1 e.symm).1.ge⟩)
    · exact hstrand 1 y (by simp) hy (by rw [one_mul]; exact e.symm)
    · exact hstrand (-1) y (by simp) hy (by rw [neg_one_mul]; exact e.symm)
  · rw [hc.range_other k hks] at hk
    obtain ⟨t, e⟩ := hk
    exact Or.inl (hcore k t e.symm)

/-- A graph of a small multiple of the sine meets the band sum at the zeros of the sine only. -/
theorem bandSum_mem_graph {τ : ℝ} (hτ : 0 < τ) (hτη : τ < η) {i : Fin d} {t : ℝ}
    (h : G i (t, τ * Real.sin t) ∈ circleSet c) : Real.sin t = 0 := by
  have hle : |τ * Real.sin t| ≤ τ := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_of_le_one_right hτ.le (Real.abs_sin_le_one t)
  rcases bandSum_mem_cases hG hψ hc hε hη (p := (t, τ * Real.sin t))
      (hle.trans (by linarith)) h with h | ⟨-, h⟩ | ⟨-, h, x, hx, m, rfl⟩
  · exact (mul_eq_zero.1 h).resolve_left hτ.ne'
  · exact absurd h (((le_abs_self _).trans hle).trans_lt hτη).not_ge
  · exact absurd h (mul_neg_of_pos_of_neg hτ (sin_neg_of_start hψ hx m)).not_ge

omit hη in
/-- A point of a core is on the band sum, or it is the slid circle's near the start of the path. -/
theorem core_mem_bandSum (k : Fin d) (t : ℝ) :
    G k (t, 0) ∈ circleSet c ∨
      k = s ∧ ∃ x, |x| < ε ∧ ∃ m : ℤ, t = u₀ + x + m * (2 * π) := by
  obtain ⟨g, -, -, -, -, -, hslid⟩ := hc.range_slid
  rcases eq_or_ne k s with rfl | hk
  swap
  · exact Or.inl (mem_iUnion.2 ⟨k, (hc.range_other k hk).superset ⟨t, rfl⟩⟩)
  set t' := toIcoMod Real.two_pi_pos (u₀ - ε) t with ht'
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (u₀ - ε) t
  have htt : t = t' + (toIcoDiv Real.two_pi_pos (u₀ - ε) t : ℤ) * (2 * π) := by
    rw [ht', ← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  rcases lt_or_ge t' (u₀ + ε) with hlt | hge
  · rcases eq_or_lt_of_le hmem.1 with he | hgt
    · refine Or.inl (mem_iUnion.2 ⟨k, hslid.superset (Or.inl (Or.inl
        ⟨t' + 2 * π, ⟨by linarith [hψ.lt, Real.two_le_pi], by linarith⟩, ?_⟩))⟩)
      show G k (t' + 2 * π, 0) = G k (t, 0)
      rw [(hG.isBand k).periodic, htt, (hG.isBand k).periodic_int]
    · exact Or.inr ⟨rfl, t' - u₀, abs_lt.2 ⟨by linarith, by linarith⟩, _,
        htt.trans (by ring)⟩
  · refine Or.inl (mem_iUnion.2 ⟨k, hslid.superset (Or.inl (Or.inl
      ⟨t', ⟨hge, by linarith [hmem.2]⟩, ?_⟩))⟩)
    show G k (t', 0) = G k (t, 0)
    rw [htt, (hG.isBand k).periodic_int]

omit hG hc hε hη in
/-- Near a zero of the sine the angles are away from the start of the path. -/
theorem eventually_ne_start {θ : ℝ} (hθ : Real.sin θ = 0) :
    ∀ᶠ t in 𝓝 θ, ∀ x, |x| ≤ δ → ∀ m : ℤ, t ≠ u₀ + x + m * (2 * π) := by
  set S₀ := Real.sin '' Icc (u₀ - δ) (u₀ + δ)
  have hS₀ : Real.sin θ ∉ S₀ := by
    rw [hθ]
    rintro ⟨u, hu, e⟩
    have := sin_neg_of_start hψ (x := u - u₀) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) 0
    simp [e] at this
  filter_upwards [Real.continuous_sin.tendsto θ |>.eventually
    ((isCompact_Icc.image Real.continuous_sin).isClosed.isOpen_compl.mem_nhds hS₀)]
    with t ht x hx m e
  exact ht ⟨u₀ + x, ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩,
    by rw [e, Real.sin_add_int_mul_two_pi]⟩

/-- **Near the zeros of the sine the band sum is the cores.** -/
theorem eventually_mem_bandSum_iff (i : Fin d) {θ : ℝ} (hθ : Real.sin θ = 0) :
    ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G i p ∈ circleSet c ↔ p.2 = 0 := by
  filter_upwards [(continuous_fst.tendsto (θ, (0 : ℝ))).eventually
      (eventually_ne_start hψ hθ),
    (continuous_snd.abs.tendsto (θ, (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < η by simpa using hc.pos.2))] with p hp1 hp2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases bandSum_mem_cases hG hψ hc hε hη (hp2.le.trans hη.le) h with
      h | ⟨-, h⟩ | ⟨-, -, x, hx, m, e⟩
    · exact h
    · exact absurd h ((le_abs_self _).trans_lt hp2).not_ge
    · exact absurd e (hp1 x hx m)
  · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl h]
    exact (core_mem_bandSum hG hψ hc hε i p.1).resolve_right fun ⟨_, x, hx, m, e⟩ =>
      hp1 x (hx.le.trans hε.le) m e

variable [T2Space S]

/-- **The slab of a band sum.** -/
theorem exists_slab :
    ∃ R : Set S, closure R ⊆ pathRect ψ δ 1 ∪ G j '' {p | |p.2| ≤ η} ∧
      (∀ x ∉ circleSet c, (∀ t, G s (t, 0) ≠ x) → ∀ᶠ y in 𝓝 x, y ∈ R ↔ x ∈ R) ∧
      (∀ t, G s (t, 0) ∉ circleSet c → Real.sin t < 0 ∧
        ∀ᶠ p in 𝓝 (t, (0 : ℝ)), G s p ∈ R ↔ 0 ≤ p.2) ∧
      ∀ i θ, Real.sin θ = 0 → ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G i p ∈ R ↔ i = j ∧ 0 < p.2 := by
  have hmemc := core_mem_bandSum hG hψ hc hε
  obtain ⟨g, hgc, hg0, hg1, hg, -, hslid⟩ := hc.range_slid
  obtain ⟨U, -, hbox, hψs, -, hψd⟩ := hψ.chart
  have hη0 := hc.pos.2
  have hη1 : η < 1 := by linarith [hψ.lt]
  set A₁ : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 (1 - η) ∧ |p.1| < g p.2}
  set A₂ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < η}
  set R : Set S := ψ '' A₁ ∪ G j '' A₂ with hR
  have hA₁ : ∀ p ∈ A₁, |p.1| ≤ δ ∧ p.2 ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.2, (hg p.2 hp.1).2], hp.1.1, by linarith [hp.1.2]⟩
  -- the slab in the narrow bands
  have hcases : ∀ {i : Fin d} {p : ℝ × ℝ}, |p.2| ≤ δ → G i p ∈ R →
      (i = j ∧ 0 < p.2) ∨
        i = s ∧ 0 ≤ p.2 ∧ ∃ x, |x| ≤ δ ∧ ∃ m : ℤ, p.1 = u₀ + x + m * (2 * π) := by
    intro i p hp h
    have h1 : |p.2| < 1 := hp.trans_lt (by linarith [hψ.lt])
    rcases h with ⟨⟨x, y⟩, hxy, e⟩ | ⟨⟨t, z⟩, hz, e⟩
    · obtain ⟨hx, hy⟩ := hA₁ _ hxy
      rcases band_eq_path hG hψ hp hx hy e.symm with ⟨hi, h2, m, hm⟩ | ⟨hi, h2, -⟩
      · exact Or.inr ⟨hi, h2 ▸ hy.1, x, hx, m, hm⟩
      · exact Or.inl ⟨hi, by linarith [hxy.1.2]⟩
    · have hz1 : |z| < 1 := by rw [abs_of_pos hz.1]; linarith [hz.2]
      obtain rfl := hG.eq_of_apply_eq i j p (t, z) h1 hz1 e.symm
      exact Or.inl ⟨rfl, ((hG.isBand i).injective p (t, z) h1 hz1 e.symm).1 ▸ hz.1⟩
  have hann : IsOpen (G j '' A₂) :=
    (hG.isBand j).isOpen_image ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)) fun p hp => by
        rw [abs_of_pos hp.1]; linarith [hp.2]
  -- what the closure adds
  set A₁' : Set (ℝ × ℝ) := {p ∈ Icc (-δ) δ ×ˢ Icc 0 (1 - η) | |p.1| ≤ g p.2}
  have hA₁c : IsCompact A₁' := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).isClosed_le continuous_fst.abs.continuousOn
      (hgc.comp continuous_snd.continuousOn fun p hp => hp.2)) fun p hp => hp.1
  have hsub : A₁' ⊆ Icc (-δ) δ ×ˢ Icc 0 1 := fun p hp =>
    ⟨hp.1.1, hp.1.2.1, by linarith [hp.1.2.2]⟩
  set R' : Set S := ψ '' A₁' ∪ G j '' (Icc 0 (2 * π) ×ˢ Icc 0 η)
  have hR'c : IsClosed R' :=
    ((hA₁c.image_of_continuousOn (hψs.continuousOn.mono (hsub.trans hbox))).union
      ((isCompact_Icc.prod isCompact_Icc).image (hG.isBand j).contMDiff.continuous)).isClosed
  have hperiod : ∀ t z, ∃ t' ∈ Icc (0 : ℝ) (2 * π), G j (t, z) = G j (t', z) := fun t z => by
    obtain ⟨t', ht', e⟩ := (show Periodic (fun u => G j (u, z)) (2 * π) from fun u =>
      (hG.isBand j).periodic u z).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨t', Ico_subset_Icc_self ht', e⟩
  have hRR' : closure R ⊆ R' := hR'c.closure_subset_iff.2 (union_subset_union
    (image_mono fun p hp => ⟨⟨abs_le.1 (hA₁ p hp).1, hp.1⟩, hp.2.le⟩)
    (by
      rintro _ ⟨⟨t, z⟩, hz, rfl⟩
      obtain ⟨t', ht', e⟩ := hperiod t z
      exact ⟨(t', z), ⟨ht', hz.1.le, hz.2.le⟩, e.symm⟩))
  refine ⟨R, hRR'.trans (union_subset_union (image_mono hsub) (image_mono fun p hp =>
    (abs_of_nonneg hp.2.1).trans_le hp.2.2)), fun x hx hxs => ?_, fun t ht => ?_,
    fun i θ hθ => ?_⟩
  · by_cases hxR : x ∈ R
    · suffices R ∈ 𝓝 x from Filter.mem_of_superset this fun y hy => iff_of_true hy hxR
      rcases hxR with ⟨⟨a, b⟩, ⟨hb, hab⟩, rfl⟩ | hxR
      swap
      · exact mem_of_superset (hann.mem_nhds hxR) subset_union_right
      have ha : |a| ≤ δ := (hA₁ (a, b) ⟨hb, hab⟩).1
      rcases eq_or_lt_of_le hb.1 with hb0 | hb0
      · obtain rfl : b = 0 := hb0.symm
        exact absurd (hψ.apply_start a 0 ha (by simpa using hψ.pos.le)).symm (hxs (u₀ + a))
      rcases eq_or_lt_of_le hb.2 with hb1 | hb1
      · subst hb1
        have hab' : |a| < ε := hg1 ▸ hab
        have e : ψ (a, 1 - η) = G j (w₀ - a, η) :=
          hψ.apply_end a η ha (by rw [abs_of_pos hη0]; exact hη.le)
        rw [e]
        have hev : ∀ᶠ p in 𝓝 ((w₀ - a, η) : ℝ × ℝ), G j p ∈ R := by
          have hlim : Tendsto (fun p : ℝ × ℝ => 1 - p.2) (𝓝 (w₀ - a, η)) (𝓝 (1 - η)) :=
            (continuous_const.sub continuous_snd).tendsto _
          obtain ⟨r, hr, hrg⟩ := Metric.mem_nhdsWithin_iff.1
            ((hgc (1 - η) (right_mem_Icc.2 (by linarith))).eventually
              (lt_mem_nhds (show (|a| + ε) / 2 < g (1 - η) by rw [hg1]; linarith)))
          filter_upwards [(continuous_snd.tendsto ((w₀ - a, η) : ℝ × ℝ)).eventually
              (Ioo_mem_nhds hη0 hη),
            ((continuous_const.sub continuous_fst).abs.tendsto ((w₀ - a, η) : ℝ × ℝ)).eventually
              (gt_mem_nhds (show |w₀ - (w₀ - a)| < (|a| + ε) / 2 by
                rw [sub_sub_cancel]; linarith)),
            hlim.eventually (Metric.ball_mem_nhds _ hr)] with p hp2 (hp1 : |w₀ - p.1| < _) hpb
          rcases lt_or_ge p.2 η with hlt | hge
          · exact Or.inr ⟨p, ⟨hp2.1, hlt⟩, rfl⟩
          · have hy : 1 - p.2 ∈ Icc 0 (1 - η) := ⟨by linarith [hp2.2, hψ.lt], by linarith⟩
            refine Or.inl ⟨(w₀ - p.1, 1 - p.2), ⟨hy, hp1.trans (hrg ⟨hpb, hy⟩)⟩, ?_⟩
            rw [hψ.apply_end _ _ (hp1.le.trans (by linarith [abs_nonneg a]))
              (by rw [abs_of_pos hp2.1]; exact hp2.2.le), sub_sub_cancel]
        obtain ⟨O, hO, hOo, hmem⟩ := _root_.mem_nhds_iff.1 (hev.and
          ((continuous_snd.abs.tendsto ((w₀ - a, η) : ℝ × ℝ)).eventually
            (gt_mem_nhds (show |η| < 1 by rwa [abs_of_pos hη0]))))
        refine mem_of_superset (((hG.isBand j).isOpen_image hOo fun p hp => (hO hp).2).mem_nhds
          (mem_image_of_mem _ hmem)) ?_
        rintro _ ⟨p, hp, rfl⟩
        exact (hO hp).1
      · have habU : (a, b) ∈ U := hbox ⟨abs_le.1 ha, hb.1, by linarith [hb.2]⟩
        obtain ⟨Φ, hΦs, hΦ⟩ := hψd (a, b) habU
        have hnhds : ∀ᶠ p in 𝓝 ((a, b) : ℝ × ℝ), p ∈ A₁ := by
          filter_upwards [(continuous_snd.tendsto ((a, b) : ℝ × ℝ)).eventually
            (Ioo_mem_nhds hb0 hb1),
            ((continuous_fst.abs.continuousAt).prodMk
              ((hgc.continuousAt (Icc_mem_nhds hb0 hb1)).comp
                continuous_snd.continuousAt)).eventually
              ((isOpen_lt continuous_fst continuous_snd).mem_nhds
                (show (|a|, g b) ∈ {q : ℝ × ℝ | q.1 < q.2} from hab))] with p hp2 hp
          exact ⟨Ioo_subset_Icc_self hp2, hp⟩
        obtain ⟨O, hO, hOo, hmem⟩ := _root_.mem_nhds_iff.1 hnhds
        refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (hOo.inter Φ.open_source) inter_subset_right).mem_nhds
          ⟨(a, b), ⟨hmem, hΦs⟩, (hΦ hΦs).symm⟩) ?_
        rintro _ ⟨p, ⟨hp, hpΦ⟩, rfl⟩
        exact Or.inl ⟨p, hO hp, hΦ hpΦ⟩
    · suffices x ∉ closure R from Filter.mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds this) fun y hy =>
          iff_of_false (fun h => hy (subset_closure h)) hxR
      intro h
      rcases hRR' h with ⟨⟨a, b⟩, ⟨hab, hle⟩, rfl⟩ | ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact hxR (Or.inl ⟨(a, b), ⟨hab.2, hlt⟩, rfl⟩)
        · refine hx (mem_iUnion.2 ⟨s, hslid.superset (Or.inr ?_)⟩)
          rcases (abs_eq (hg b hab.2).1.le).1 heq with rfl | rfl
          exacts [Or.inl ⟨b, hab.2, rfl⟩, Or.inr ⟨b, hab.2, rfl⟩]
      · rcases eq_or_lt_of_le hz.1 with hz0 | hz0
        · obtain rfl : z = 0 := hz0.symm
          exact hx ((hmemc j t).resolve_right fun h => hψ.ne h.1.symm)
        rcases lt_or_eq_of_le hz.2 with hlt | rfl
        · exact hxR (Or.inr ⟨(t, z), ⟨hz0, hlt⟩, rfl⟩)
        set t' := toIcoMod Real.two_pi_pos (w₀ - ε) t with ht'
        have hmem := toIcoMod_mem_Ico Real.two_pi_pos (w₀ - ε) t
        have htt : G j (t, z) = G j (t', z) := by
          conv_lhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (w₀ - ε) t, zsmul_eq_mul,
            (hG.isBand j).periodic_int]
        rcases lt_or_ge t' (w₀ + ε) with hlt' | hge
        · rcases eq_or_lt_of_le hmem.1 with he | hgt
          · refine hx (mem_iUnion.2 ⟨s, hslid.superset (Or.inl (Or.inr
              ⟨t' + 2 * π, ⟨by linarith [hψ.lt, Real.two_le_pi], by linarith⟩, ?_⟩))⟩)
            show G j (t' + 2 * π, z) = G j (t, z)
            rw [(hG.isBand j).periodic, htt]
          · have hw : |w₀ - t'| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
            refine hxR (Or.inl ⟨(w₀ - t', 1 - z), ⟨⟨by linarith, le_rfl⟩, hg1 ▸ hw⟩, ?_⟩)
            rw [hψ.apply_end _ _ (hw.le.trans hε.le) (by rw [abs_of_pos hη0]; exact hη.le),
              sub_sub_cancel, htt]
        · refine hx (mem_iUnion.2 ⟨s, hslid.superset (Or.inl (Or.inr
            ⟨t', ⟨hge, by linarith [hmem.2]⟩, htt.symm⟩))⟩)
  · obtain ⟨-, x, hx, m, hxm⟩ := (hmemc s t).resolve_left ht
    have hx' : |x| ≤ δ := hx.le.trans hε.le
    refine ⟨hxm ▸ sin_neg_of_start hψ hx' m, ?_⟩
    obtain ⟨r, hr, hrg⟩ := Metric.mem_nhdsWithin_iff.1 ((hgc 0 (left_mem_Icc.2 (by linarith))
      ).eventually (lt_mem_nhds (show (|x| + ε) / 2 < g 0 by rw [hg0]; linarith)))
    filter_upwards [(continuous_snd.abs.tendsto (t, (0 : ℝ))).eventually
        (gt_mem_nhds (show |(0 : ℝ)| < min η r by simpa using lt_min hη0 hr)),
      ((continuous_fst.sub continuous_const).sub continuous_const).abs.tendsto (t, (0 : ℝ))
        |>.eventually (gt_mem_nhds (show |t - m * (2 * π) - u₀| < (|x| + ε) / 2 by
          rw [hxm, add_sub_cancel_right, add_sub_cancel_left]; linarith))]
      with p hp2 (hp1 : |p.1 - m * (2 * π) - u₀| < _)
    rw [lt_min_iff] at hp2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases (hp2.1.le.trans hη.le) h with ⟨hsj, -⟩ | ⟨-, h, -⟩
      exacts [absurd hsj hψ.ne, h]
    · have hy : p.2 ∈ Icc 0 (1 - η) := ⟨h, by linarith [le_abs_self p.2, hp2.1, hψ.lt]⟩
      refine Or.inl ⟨(p.1 - m * (2 * π) - u₀, p.2), ⟨hy, hp1.trans (hrg ⟨?_, hy⟩)⟩, ?_⟩
      · simpa [Metric.mem_ball, Real.dist_eq] using hp2.2
      · rw [hψ.apply_start _ _ (hp1.le.trans (by linarith [abs_nonneg x])) (hp2.1.le.trans hη.le),
          add_sub_cancel]
        conv_rhs => rw [← (hG.isBand s).periodic_int (-m)]
        push_cast
        ring_nf
  · filter_upwards [(continuous_fst.tendsto (θ, (0 : ℝ))).eventually
        (eventually_ne_start hψ hθ),
      (continuous_snd.abs.tendsto (θ, (0 : ℝ))).eventually
        (gt_mem_nhds (show |(0 : ℝ)| < η by simpa using hη0))] with p hp1 hp2
    refine ⟨fun h => ?_, fun ⟨hi, hp⟩ => ?_⟩
    · rcases hcases (hp2.le.trans hη.le) h with h | ⟨-, -, x, hx, m, e⟩
      exacts [h, absurd e (hp1 x hx m)]
    · exact Or.inr ⟨p, ⟨hp, (le_abs_self _).trans_lt hp2⟩, by rw [hi]⟩

end FloerTheory.BorderedUniqueness.Lower

end
