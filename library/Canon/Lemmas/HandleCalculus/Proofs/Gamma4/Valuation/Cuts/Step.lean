/-
A surface closed in a slab has a step function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Defs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Step functions of surfaces in a slab

A compact connected set `K` in a slab which is an isolated part of the zero set of a function `v`
has a continuous function which is one half exactly on `K`, lies on the side of `v` near `K`, and
can only increase along a curve which near `K` moves towards larger `v`. It is a circle-valued
step across `K`, lifted to the line as space is simply connected.

## Main definitions and results

* `HandleCalculus.Gamma4.IsStep`
* `HandleCalculus.Gamma4.exists_step`
* `HandleCalculus.Gamma4.IsStep.lt_half`, `HandleCalculus.Gamma4.IsStep.half_lt`
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Real

namespace HandleCalculus.Gamma4

/-- A step across the part `K` of the zero set of `v` in the slab, for curves with positive
speed against `v` in `O`. -/
structure IsStep (v : ℂ × ℝ → ℝ) (lo hi : ℝ) (K O : Set (ℂ × ℝ)) (f : ℂ × ℝ → ℝ) : Prop where
  continuous : Continuous f
  eq_half : ∀ p ∈ K, f p = 1 / 2
  mem_of_eq_half : ∀ p : ℂ × ℝ, p.2 ∈ Icc lo hi → f p = 1 / 2 → p ∈ K
  near : ∀ p ∈ K, ∀ᶠ q in 𝓝[Prod.snd ⁻¹' Icc lo hi] p,
    (v q < 0 → f q < 1 / 2) ∧ (0 < v q → 1 / 2 < f q)
  mono : ∀ (γ : ℝ → ℂ × ℝ) (t₀ t₁ : ℝ), Continuous γ →
    (∀ t ∈ Icc t₀ t₁, (γ t).2 ∈ Icc lo hi) →
    (∀ t ∈ Icc t₀ t₁, γ t ∈ O → ∃ d > 0, HasDerivAt (v ∘ γ) d t) →
    MonotoneOn (f ∘ γ) (Icc t₀ t₁)

/-- The profile of a step. -/
def stepProfile (δ x : ℝ) : ℝ := max 0 (min 1 ((x / δ + 1) / 2))

/-- The profile is continuous and monotone, one half exactly at zero, and constant outside the
band. -/
theorem stepProfile_spec {δ : ℝ} (hδ : 0 < δ) :
    Continuous (stepProfile δ) ∧ Monotone (stepProfile δ) ∧
      (∀ x, (x < 0 → stepProfile δ x < 1 / 2) ∧ (0 < x → 1 / 2 < stepProfile δ x) ∧
        (stepProfile δ x = 1 / 2 ↔ x = 0)) ∧
      ∀ x, δ ≤ |x| → stepProfile δ x = 0 ∨ stepProfile δ x = 1 := by
  refine ⟨by unfold stepProfile; fun_prop, fun x y h => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact max_le_max le_rfl (min_le_min le_rfl (by gcongr))
  · have hneg : x < 0 → stepProfile δ x < 1 / 2 := fun h => by
      have := div_neg_of_neg_of_pos h hδ
      exact max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
    have hpos : 0 < x → 1 / 2 < stepProfile δ x := fun h => by
      have := div_pos h hδ
      exact (lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)
    refine ⟨hneg, hpos, fun h => ?_, fun h => ?_⟩
    · rcases lt_trichotomy x 0 with hx | hx | hx
      · exact absurd h (hneg hx).ne
      · exact hx
      · exact absurd h (hpos hx).ne'
    · subst h
      norm_num [stepProfile]
  · rcases le_abs'.1 hx with h | h
    · left
      have : x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · right
      have : 1 ≤ x / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [stepProfile, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Continuous functions whose values on a preconnected set are integers are constant there. -/
theorem eq_of_mem_range_intCast {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) {e : α → ℝ} (he : ContinuousOn e S)
    (hint : MapsTo e S (range ((↑) : ℤ → ℝ))) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : e x = e y := by
  exact hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ))
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range he hint
    hx hy

/-- **Steps exist.** -/
theorem exists_step {v : ℂ × ℝ → ℝ} (hv : Continuous v) {lo hi : ℝ} (hle : lo ≤ hi)
    {K U O : Set (ℂ × ℝ)} (hK : IsCompact K) (hKc : IsConnected K)
    (hKs : K ⊆ Prod.snd ⁻¹' Icc lo hi) (hv0 : ∀ p ∈ K, v p = 0) (hU : IsOpen U) (hKU : K ⊆ U)
    (hiso : ∀ p ∈ U, p.2 ∈ Icc lo hi → v p = 0 → p ∈ K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f, IsStep v lo hi K O f := by
  classical
  set slab : Set (ℂ × ℝ) := Prod.snd ⁻¹' Icc lo hi
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open (hU.inter hO) (subset_inter hKU hKO)
  set N := thickening r K
  have hNo : IsOpen N := isOpen_thickening
  have hNU : closure N ⊆ U ∩ O := (closure_thickening_subset_cthickening r K).trans hrU
  have hzero : ∀ p ∈ closure N, p.2 ∈ Icc lo hi → v p = 0 → p ∈ K := fun p hp hs h =>
    hiso p (hNU hp).1 hs h
  -- a width below the values of `v` on the rim
  obtain ⟨δ, hδ, hrim⟩ : ∃ δ > 0, ∀ p ∈ frontier N, p.2 ∈ Icc lo hi → δ < |v p| := by
    have hF : IsCompact (frontier N ∩ slab) :=
      (hK.cthickening.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans
        (closure_thickening_subset_cthickening r K))).inter_right
          (isClosed_Icc.preimage continuous_snd)
    have hne : ∀ p ∈ frontier N ∩ slab, v p ≠ 0 := fun p hp h => by
      have hk := hzero p (frontier_subset_closure hp.1) hp.2 h
      exact (hNo.frontier_eq ▸ hp.1).2 (self_subset_thickening hr K hk)
    rcases (frontier N ∩ slab).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp hs =>
        absurd (show p ∈ frontier N ∩ slab from ⟨hp, hs⟩) (by simp [h])⟩
    obtain ⟨m, hm, hmin⟩ := hF.exists_isMinOn h hv.abs.continuousOn
    exact ⟨|v m| / 2, by linarith [abs_pos.2 (hne m hm)], fun p hp hs => by
      linarith [show |v m| ≤ |v p| from hmin ⟨hp, hs⟩, abs_pos.2 (hne m hm)]⟩
  obtain ⟨hhc, hhm, hhs, hhb⟩ := stepProfile_spec hδ
  -- the step on the circle, seen through the clamp onto the slab
  set c : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, max lo (min hi p.2))
  have hc : Continuous c := by fun_prop
  have hcs : ∀ p, c p ∈ slab := fun p => ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  have hcid : ∀ p ∈ slab, c p = p := fun p hp => by
    simp [c, min_eq_right hp.2, max_eq_right hp.1]
  set g : ℂ × ℝ → Circle := fun p =>
    if p ∈ N then Circle.exp (2 * π * stepProfile δ (v p)) else 1
  have hexp : ∀ x, δ ≤ |x| → Circle.exp (2 * π * stepProfile δ x) = 1 := fun x hx => by
    rcases hhb x hx with h | h <;> simp [h, Circle.exp_two_pi]
  have hg : ContinuousOn g slab := by
    refine ContinuousOn.if (fun p hp => hexp _ (hrim p hp.2 hp.1).le) ?_ continuousOn_const
    exact (Circle.exp.continuous.comp (continuous_const.mul (hhc.comp hv))).continuousOn
  have hg' : Continuous fun p => g (c p) := hg.comp_continuous hc hcs
  obtain ⟨k₀, hk₀⟩ := hKc.nonempty
  have hgK : ∀ k ∈ K, g k = Circle.exp π := fun k hk => by
    have h2 : stepProfile δ (v k) = 1 / 2 := ((hhs _).2.2).2 (hv0 k hk)
    simp only [g, N, if_pos (self_subset_thickening hr K hk), h2]
    congr 1
    ring
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hg'⟩ k₀ π (by simp only [ContinuousMap.coe_mk, hcid k₀ (hKs hk₀), hgK k₀ hk₀])
  have hFs : ∀ p ∈ slab, Circle.exp (F p) = g p := fun p hp => by
    have h := congrFun hF p
    simp only [Function.comp_apply, ContinuousMap.coe_mk, hcid p hp] at h
    exact h
  set f : ℂ × ℝ → ℝ := fun p => F p / (2 * π)
  have hf : Continuous f := F.continuous.div_const _
  -- off the collar the step is an integer, in it the profile plus an integer
  have hout : ∀ p ∈ slab, p ∉ N → ∃ m : ℤ, f p = m := fun p hp hpN => by
    have h := hFs p hp
    simp only [g, if_neg hpN] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    exact ⟨m, by simp only [f, hm]; field_simp⟩
  set e : ℂ × ℝ → ℝ := fun p => f p - stepProfile δ (v p)
  have he : Continuous e := hf.sub (hhc.comp hv)
  have hin : MapsTo e (N ∩ slab) (range ((↑) : ℤ → ℝ)) := fun p hp => by
    have h := hFs p hp.2
    simp only [g, if_pos hp.1] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by simp only [e, f, hm]; field_simp; ring⟩
  have hK0 : ∀ k ∈ K, e k = 0 := fun k hk => by
    rw [eq_of_mem_range_intCast hKc.isPreconnected he.continuousOn
      (fun p hp => hin ⟨self_subset_thickening hr K hp, hKs hp⟩) hk hk₀]
    have h2 : stepProfile δ (v k₀) = 1 / 2 := ((hhs _).2.2).2 (hv0 k₀ hk₀)
    simp only [e, f, hF0, h2]
    field_simp
    ring
  have hcollar : ∀ p ∈ N, p.2 ∈ Icc lo hi → f p = stepProfile δ (v p) := fun p hp hs => by
    obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hp
    have hconv : Convex ℝ (ball k r ∩ slab) :=
      (convex_ball k r).inter ((convex_Icc lo hi).linear_preimage (LinearMap.snd ℝ ℂ ℝ))
    have := eq_of_mem_range_intCast hconv.isPreconnected he.continuousOn
      (fun q hq => hin ⟨mem_thickening_iff.2 ⟨k, hk, hq.1⟩, hq.2⟩)
      (⟨mem_ball.2 hd, hs⟩ : p ∈ ball k r ∩ slab) ⟨mem_ball_self hr, hKs hk⟩
    have := this.trans (hK0 k hk)
    simp only [e] at this
    linarith
  -- constancy off the collar
  have hflat : ∀ p ∈ slab, p ∉ N → ∀ᶠ q in 𝓝[slab] p, f q = f p := fun p hp hpN => by
    have hint : ∀ᶠ q in 𝓝[slab] p, ∃ m : ℤ, f q = m := by
      by_cases hcl : p ∈ closure N
      · have hbig : δ < |v p| := hrim p (hNo.frontier_eq ▸ ⟨hcl, hpN⟩) hp
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hv.abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hbig))] with q hq hq'
        by_cases hqN : q ∈ N
        · rcases hhb (v q) hq'.le with h | h
          · exact ⟨0, by rw [hcollar q hqN hq, h]; simp⟩
          · exact ⟨1, by rw [hcollar q hqN hq, h]; simp⟩
        · exact hout q hq hqN
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hcl)] with q hq hq'
        exact hout q hq fun h => hq' (subset_closure h)
    obtain ⟨m, hm⟩ := hout p hp hpN
    filter_upwards [hint, mem_nhdsWithin_of_mem_nhds
      (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f p) one_pos))] with q ⟨n, hn⟩ hq
    rw [mem_preimage, mem_ball, hn, hm, Real.dist_eq] at hq
    rw [hn, hm]
    exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 (show |n - m| < 1 by exact_mod_cast hq))
  refine ⟨f, hf, fun p hp => ?_, fun p hp h => ?_, fun p hp => ?_, fun γ t₀ t₁ hγ hs hd => ?_⟩
  · rw [hcollar p (self_subset_thickening hr K hp) (hKs hp)]
    exact ((hhs _).2.2).2 (hv0 p hp)
  · by_cases hpN : p ∈ N
    · rw [hcollar p hpN hp] at h
      exact hzero p (subset_closure hpN) hp ((hhs _).2.2.1 h)
    · obtain ⟨m, hm⟩ := hout p hp hpN
      rw [hm] at h
      have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
      omega
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_thickening.mem_nhds (self_subset_thickening hr K hp))]
      with q hq hqN
    rw [hcollar q hqN hq]
    exact ⟨(hhs _).1, (hhs _).2.1⟩
  · have hloc : ∀ x ∈ Ico t₀ t₁, ∀ᶠ y in 𝓝[>] x, f (γ x) ≤ f (γ y) := fun x hx => by
      have hx' : x ∈ Icc t₀ t₁ := Ico_subset_Icc_self hx
      have hmem : ∀ᶠ y in 𝓝[>] x, y ∈ Icc t₀ t₁ :=
        mem_of_superset (Ioc_mem_nhdsGT hx.2) fun y hy => ⟨hx.1.trans hy.1.le, hy.2⟩
      by_cases hxN : γ x ∈ N
      · obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
          (hγ.continuousAt.preimage_mem_nhds (isOpen_thickening.mem_nhds hxN))
        filter_upwards [hmem, Ioo_mem_nhdsGT (lt_add_of_pos_right x hε)] with y hy hy'
        have hsub : Icc x y ⊆ γ ⁻¹' N := fun z hz => hεN (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hz.1, hz.2, hy'.2])
        rw [hcollar _ hxN (hs x hx'), hcollar _ (hsub ⟨hy'.1.le, le_rfl⟩) (hs y hy)]
        refine hhm (StrictMonoOn.monotoneOn ?_ (left_mem_Icc.2 hy'.1.le)
          (right_mem_Icc.2 hy'.1.le) hy'.1.le : (v ∘ γ) x ≤ (v ∘ γ) y)
        refine strictMonoOn_of_deriv_pos (convex_Icc x y) (hv.comp hγ).continuousOn fun z hz => ?_
        rw [interior_Icc] at hz
        obtain ⟨d, hd0, hd1⟩ := hd z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
          (hNU (subset_closure (hsub (Ioo_subset_Icc_self hz)))).2
        rwa [hd1.deriv]
      · have := (hflat _ (hs x hx') hxN)
        have hlim : Tendsto γ (𝓝[>] x) (𝓝[slab] γ x) := tendsto_nhdsWithin_iff.2
          ⟨hγ.continuousAt.mono_left nhdsWithin_le_nhds, hmem.mono fun y hy => hs y hy⟩
        exact (hlim.eventually this).mono fun y hy => hy.ge
    intro a ha b hb hab
    refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {x | f (γ a) ≤ f (γ x)})
      ((isClosed_le continuous_const (hf.comp hγ)).inter isClosed_Icc) (le_refl (f (γ a))) ?_
      (right_mem_Icc.2 hab) : f (γ a) ≤ f (γ b))
    rintro x ⟨hx1, hx2⟩
    exact (hloc x ⟨ha.1.trans hx2.1, hx2.2.trans_le hb.2⟩).mono fun y hy => le_trans hx1 hy

variable {v : ℂ × ℝ → ℝ} {lo hi : ℝ} {K O : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℝ}

/-- A rising curve is below one half before it meets `K`. -/
theorem IsStep.lt_half (h : IsStep v lo hi K O f) (hKO : K ⊆ O) (hv0 : ∀ p ∈ K, v p = 0)
    {γ : ℝ → ℂ × ℝ} {t₀ t₁ t : ℝ} (hγ : Continuous γ)
    (hs : ∀ t ∈ Icc t₀ t₁, (γ t).2 ∈ Icc lo hi)
    (hd : ∀ t ∈ Icc t₀ t₁, γ t ∈ O → ∃ d > 0, HasDerivAt (v ∘ γ) d t) (ht : t ∈ Ioc t₀ t₁)
    (hK : γ t ∈ K) : f (γ t₀) < 1 / 2 := by
  obtain ⟨d, hd0, hd1⟩ := hd t (Ioc_subset_Icc_self ht) (hKO hK)
  have hev : ∀ᶠ s in 𝓝[<] t, f (γ s) < 1 / 2 := by
    have hlim : Tendsto γ (𝓝[<] t) (𝓝[Prod.snd ⁻¹' Icc lo hi] γ t) := tendsto_nhdsWithin_iff.2
      ⟨hγ.continuousAt.mono_left nhdsWithin_le_nhds, mem_of_superset (Ioo_mem_nhdsLT ht.1)
        fun s hs' => hs s ⟨hs'.1.le, hs'.2.le.trans ht.2⟩⟩
    have hneg : ∀ᶠ s in 𝓝[<] t, v (γ s) < 0 := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
        (nhdsWithin_mono t fun s (hs : s < t) => hs.ne) |>.eventually_const_lt hd0,
        self_mem_nhdsWithin] with s hs1 (hs2 : s < t)
      simp only [slope_def_field, comp_apply, hv0 _ hK, sub_zero] at hs1
      rcases (div_pos_iff.1 hs1) with h | h
      · linarith
      · exact h.1
    exact ((hlim.eventually (h.near _ hK)).and hneg).mono fun s hs => hs.1.1 hs.2
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsLT ht.1)).exists
  exact (h.mono γ t₀ t₁ hγ hs hd (left_mem_Icc.2 (ht.1.le.trans ht.2))
    ⟨hs2.1.le, hs2.2.le.trans ht.2⟩ hs2.1.le).trans_lt hs1

/-- A rising curve is above one half after it meets `K`. -/
theorem IsStep.half_lt (h : IsStep v lo hi K O f) (hKO : K ⊆ O) (hv0 : ∀ p ∈ K, v p = 0)
    {γ : ℝ → ℂ × ℝ} {t₀ t₁ t : ℝ} (hγ : Continuous γ)
    (hs : ∀ t ∈ Icc t₀ t₁, (γ t).2 ∈ Icc lo hi)
    (hd : ∀ t ∈ Icc t₀ t₁, γ t ∈ O → ∃ d > 0, HasDerivAt (v ∘ γ) d t) (ht : t ∈ Ico t₀ t₁)
    (hK : γ t ∈ K) : 1 / 2 < f (γ t₁) := by
  obtain ⟨d, hd0, hd1⟩ := hd t (Ico_subset_Icc_self ht) (hKO hK)
  have hev : ∀ᶠ s in 𝓝[>] t, 1 / 2 < f (γ s) := by
    have hlim : Tendsto γ (𝓝[>] t) (𝓝[Prod.snd ⁻¹' Icc lo hi] γ t) := tendsto_nhdsWithin_iff.2
      ⟨hγ.continuousAt.mono_left nhdsWithin_le_nhds, mem_of_superset (Ioo_mem_nhdsGT ht.2)
        fun s hs' => hs s ⟨ht.1.trans hs'.1.le, hs'.2.le⟩⟩
    have hpos : ∀ᶠ s in 𝓝[>] t, 0 < v (γ s) := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
        (nhdsWithin_mono t fun s (hs : t < s) => hs.ne') |>.eventually_const_lt hd0,
        self_mem_nhdsWithin] with s hs1 (hs2 : t < s)
      simp only [slope_def_field, comp_apply, hv0 _ hK, sub_zero] at hs1
      exact (div_pos_iff_of_pos_right (sub_pos.2 hs2)).1 hs1
    exact ((hlim.eventually (h.near _ hK)).and hpos).mono fun s hs => hs.1.2 hs.2
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
  exact hs1.trans_le (h.mono γ t₀ t₁ hγ hs hd ⟨ht.1.trans hs2.1.le, hs2.2.le⟩
    (right_mem_Icc.2 (ht.1.trans ht.2.le)) hs2.2.le)

end HandleCalculus.Gamma4

end
