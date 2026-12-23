/-
The classes of maps near a configuration, numbered by a real number, are an end of the space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.NumberedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Oriented

/-!
# Signed ends from numbers

The classes of maps near a configuration are numbered by a real number, which changes along arcs
with a velocity that is not zero.  So they are a curve with a direction.  It leaves every compact
set, and it does not meet itself: a directed curve that comes back to a point covers an open and
compact set.

## Main results

* `KnotContact.injOn_of_isDirectedAt`: a directed curve that leaves every compact set is injective.
* `KnotContact.hasSignedEnds_of_isNumberedEnd`: signed ends from numbers.
-/

open Set Filter Topology UpperHalfPlane FloerAnalysis.GLUB

namespace KnotContact

section Curves

variable {M : Type*} {C : Set (Set M × (M → ℝ))} {e : ℝ → M} {σ : ℤ}

/-- A change of time with a velocity that is not zero keeps or reverses the direction. -/
theorem isDirectedAt_of_comp {θ : ℝ → ℝ} {r s : ℝ} {k : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hk : k = 1 ∨ k = -1) (hθ : HasStrictDerivAt θ r s) (hr : 0 < (σ * k : ℝ) * r)
    (h : IsDirectedAt C (e ∘ θ) k s) : IsDirectedAt C e σ (θ s) := by
  have hr' : r ≠ 0 := right_ne_zero_of_mul hr.ne'
  have h1 := hθ.to_localInverse hr'
  have h2 : hθ.localInverse θ r s hr' (θ s) = s :=
    (hθ.hasStrictFDerivAt_equiv hr').localInverse_apply_image
  obtain ⟨N, hN, hm⟩ := eventually_prod_self_iff'.1 (eventually_lt_of_hasStrictDerivAt
    (h1.const_mul ((σ * k : ℤ) : ℝ)) (by
      rw [Int.cast_mul, ← div_eq_mul_inv]
      exact div_pos_iff.2 (mul_pos_iff.1 hr)))
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
  rw [Real.ball_eq_Ioo] at hδN
  have h3 := IsDirectedAt.comp (k := σ * k) (h2.symm ▸ h) h1.hasDerivAt.continuousAt
    (by rcases hσ with rfl | rfl <;> rcases hk with rfl | rfl <;> simp) hδ
      fun x hx y hy hxy => hm x (hδN hx) y (hδN hy) hxy
  have h4 : k * (σ * k) = σ := by rcases hk with rfl | rfl <;> simp
  rw [h4] at h3
  exact h3.congr ((hθ.eventually_right_inverse hr').mono fun x hx => congrArg e hx)

variable [TopologicalSpace M]

/-- A directed curve before a time `s` and after a time `t` at which it is at the same point covers
the points near it. -/
theorem image_Icc_mem_nhds (hC : IsOrientingFamily C) (he : ContinuousOn e (Ioi 0)) (hσ : σ ≠ 0)
    (hdir : ∀ t > 0, IsDirectedAt C e σ t) {a b s t : ℝ} (ha : 0 < a) (hs : s ∈ Ioc a b)
    (ht : t ∈ Ico a b) (hst : e s = e t) : e '' Icc a b ∈ 𝓝 (e s) := by
  obtain ⟨c, hc, hp⟩ := hC.exists_mem (e s)
  let f (q : M) : ℝ := σ * c.2 q
  have key (r : ℝ) (hr : 0 < r) (hrc : e r ∈ c.1) : ∃ δ > 0, MapsTo e (Icc (r - δ) (r + δ)) c.1 ∧
      StrictMonoOn (f ∘ e) (Icc (r - δ) (r + δ)) ∧
        ContinuousOn (f ∘ e) (Icc (r - δ) (r + δ)) := by
    obtain ⟨δ, hδ, hm⟩ := hdir r hr c hc hrc
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      (((he.continuousAt (Ioi_mem_nhds hr)).eventually ((hC.isOpen c hc).eventually_mem hrc)).and
        (eventually_gt_nhds hr))
    have h1 : ∀ x ∈ Icc (r - min δ η / 2) (r + min δ η / 2), e x ∈ c.1 ∧ 0 < x := fun x hx => h (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2, min_le_right δ η])
    refine ⟨_, half_pos (lt_min hδ hη), fun x hx => (h1 x hx).1, hm.mono fun x hx => ?_,
      continuousOn_const.mul ((hC.continuousOn c hc).comp (he.mono fun x hx => (h1 x hx).2)
        fun x hx => (h1 x hx).1)⟩
    constructor <;> linarith [hx.1, hx.2, min_le_left δ η]
  obtain ⟨δ, hδ, hmap, hmono, hcont⟩ := key s (ha.trans hs.1) hp
  obtain ⟨η, hη, hmap', hmono', hcont'⟩ := key t (ha.trans_le ht.1) (hst ▸ hp)
  have hx : max a (s - δ) < s := max_lt hs.1 (sub_lt_self s hδ)
  have hy : t < min b (t + η) := lt_min ht.2 (lt_add_of_pos_right t hη)
  have hxs : Icc (max a (s - δ)) s ⊆ Icc (s - δ) (s + δ) :=
    Icc_subset_Icc (le_max_right _ _) (le_add_of_nonneg_right hδ.le)
  have hty : Icc t (min b (t + η)) ⊆ Icc (t - η) (t + η) :=
    Icc_subset_Icc (sub_le_self t hη.le) (min_le_right _ _)
  have h1 : f (e (max a (s - δ))) < f (e s) := hmono (hxs ⟨le_rfl, hx.le⟩) (hxs ⟨hx.le, le_rfl⟩) hx
  have h2 : f (e s) < f (e (min b (t + η))) :=
    hst ▸ hmono' (hty ⟨le_rfl, hy.le⟩) (hty ⟨hy.le, le_rfl⟩) hy
  have hf : ContinuousAt f (e s) :=
    continuousAt_const.mul ((hC.continuousOn c hc).continuousAt ((hC.isOpen c hc).mem_nhds hp))
  filter_upwards [(hC.isOpen c hc).mem_nhds hp, hf.eventually (Ioo_mem_nhds h1 h2)] with q hq hfq
  have hinj (r : ℝ) (hr : e r ∈ c.1) (h : f (e r) = f q) : e r = q :=
    hC.injOn c hc hr hq (mul_left_cancel₀ (Int.cast_ne_zero.2 hσ) h)
  rcases le_total (f q) (f (e s)) with h | h
  · obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hx.le (hcont.mono hxs) ⟨hfq.1.le, h⟩
    exact ⟨r, ⟨(le_max_left _ _).trans hr.1, hr.2.trans hs.2⟩, hinj r (hmap (hxs hr)) hrq⟩
  · rw [hst] at h
    obtain ⟨r, hr, hrq⟩ := intermediate_value_Icc hy.le (hcont'.mono hty) ⟨h, hfq.2.le⟩
    exact ⟨r, ⟨ht.1.trans hr.1, hr.2.trans (min_le_left _ _)⟩, hinj r (hmap' (hty hr)) hrq⟩

/-- A directed curve that leaves every compact set is injective. -/
theorem injOn_of_isDirectedAt [T2Space M] (hC : IsOrientingFamily C) (he : ContinuousOn e (Ioi 0))
    (hσ : σ ≠ 0) (hdir : ∀ t > 0, IsDirectedAt C e σ t)
    (hK : ∀ K, IsCompact K → ∀ᶠ t in atTop, e t ∉ K) : InjOn e (Ioi 0) := by
  have key (s : ℝ) (hs : 0 < s) (t : ℝ) (hst : s < t) : e s ≠ e t := fun h => by
    have h1 : IsCompact (e '' Icc s t) :=
      isCompact_Icc.image_of_continuousOn (he.mono fun r hr => hs.trans_le hr.1)
    have h2 : IsClopen (e '' Icc s t) := by
      refine ⟨h1.isClosed, isOpen_iff_mem_nhds.2 ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      have h3 : e '' Icc s t ∈ 𝓝 (e t) :=
        image_Icc_mem_nhds hC he hσ hdir hs (right_mem_Ioc.2 hst) (left_mem_Ico.2 hst) h.symm
      rcases hr.1.eq_or_lt with rfl | hsr
      · exact h ▸ h3
      rcases hr.2.eq_or_lt with rfl | hrt
      · exact h3
      · exact image_Icc_mem_nhds hC he hσ hdir hs ⟨hsr, hr.2⟩ ⟨hr.1, hrt⟩ rfl
    obtain ⟨r, hr, hsr⟩ := ((hK _ h1).and (eventually_ge_atTop s)).exists
    exact hr ((isPreconnected_Ici.image e (he.mono fun r hr => hs.trans_le hr)).subset_isClopen h2
      ⟨e s, mem_image_of_mem e self_mem_Ici, mem_image_of_mem e (left_mem_Icc.2 hst.le)⟩
        (mem_image_of_mem e hsr))
  intro s hs t ht h
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd h (key s hs t hst)
  · exact hst
  · exact absurd h.symm (key t ht s hst)

end Curves

variable {S : Subgroup ℝˣ} {A : Set HalfMap}

/-- The classes of a numbered end are a curve with a direction. -/
theorem IsNumberedEnd.exists_curve (hA : HasSlices S A) [T2Space (MapModuli S A)]
    {κ : HalfMap → (ℍ → Phase) → ℤ} (hκ : IsDirection S A κ) {N : ℝ → Set (MapModuli S A)}
    {G : ℝ → HalfMap → ℝ → Prop} {u : ℝ → HalfMap} {σ : ℤ} (h : IsNumberedEnd S A κ N G u σ)
    (hN : ∀ p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N ε)
    {C : Set (Set (MapModuli S A) × (MapModuli S A → ℝ))} (hC : IsOrientingFamily C)
    (hdir : ∀ (γ : ℝ → HalfMap) (e : ℝ → MapModuli S A) (t₀ : ℝ), IsSmoothArcAt γ t₀ →
      (∀ᶠ t in 𝓝 t₀, ∃ h : γ t ∈ A, e t = MapModuli.mk S ⟨γ t, h⟩) →
        IsCrossing S (γ t₀) (arcVelocity γ t₀) →
          IsDirectedAt C e (κ (γ t₀) (arcVelocity γ t₀)) t₀) :
    ∃ e : ℝ → MapModuli S A, IsEndCurve N e ∧ ∀ t > 0, IsDirectedAt C e σ t := by
  obtain ⟨ε, ⟨hmov, hvel⟩, hε⟩ :=
    ((h.isMoved.and h.exists_velocity).and eventually_mem_nhdsWithin).exists
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (h.eventually_number ε hε)
  have hu (t : ℝ) : u (|t| + R₀) ∈ A := (hR₀ _ (le_add_of_nonneg_left (abs_nonneg t))).1
  let e (t : ℝ) : MapModuli S A := MapModuli.mk S ⟨u (|t| + R₀), hu t⟩
  have he (v : A) (R : ℝ) (hR : R₀ < R) (hv : HalfMap.IsMoved S (u R) v) :
      e (R - R₀) = MapModuli.mk S v := MapModuli.mk_eq_mk.2 (by
    have h1 : |R - R₀| + R₀ = R := by rw [abs_of_pos (sub_pos.2 hR), sub_add_cancel]
    simpa only [h1] using hv)
  have hmem (η : ℝ) (hη : 0 < η) : ∀ᶠ t in atTop, e t ∈ N η := by
    obtain ⟨η', hη', h1⟩ := h.mem η hη
    exact ((tendsto_atTop_add_const_right _ R₀ tendsto_abs_atTop_atTop).eventually
      (h.eventually_number η' hη')).mono fun t ht => h1 _ _ ht.2
  have hloc (t : ℝ) (ht : 0 < t) : ContinuousAt e t ∧ IsDirectedAt C e σ t := by
    obtain ⟨hv, hG⟩ := hR₀ (t + R₀) (le_add_of_nonneg_left ht.le)
    obtain ⟨γ, hγ0, hγA, hγ, hcr, -⟩ := hA.exists_arc _ hv
    rw [← hγ0] at hG hcr
    obtain ⟨r, r', hr0, hr, hGr, hpos⟩ := hvel γ 0 _ hγ hγA hcr hG
    have hθ : HasStrictDerivAt (fun s => r s - R₀) r' 0 := hr.sub_const R₀
    have h0 : r 0 - R₀ = t := by rw [hr0, add_sub_cancel_right]
    have hf : ∀ᶠ s in 𝓝 0, ∃ h : γ s ∈ A, (e ∘ fun s => r s - R₀) s = MapModuli.mk S ⟨γ s, h⟩ := by
      filter_upwards [hγA, hGr, hr.hasDerivAt.continuousAt.eventually_const_lt
        (sub_pos.1 (h0 ▸ ht))] with s h1 h2 h3 using ⟨h1, he ⟨_, h1⟩ _ h3 (hmov _ h1 _ h2)⟩
    have h1 := continuousAt_of_eventually_mk hγ.continuousAt hf
    rw [← h0]
    refine ⟨?_, isDirectedAt_of_comp (θ := fun s => r s - R₀) (s := 0) h.eq_one_or
      (hκ.eq_one_or γ 0 hγ hγA hcr).1 hθ hpos (hdir γ _ 0 hγ hf hcr)⟩
    rw [ContinuousAt, ← hθ.map_nhds_eq (right_ne_zero_of_mul hpos.ne')]
    exact tendsto_map'_iff.2 h1
  have hcont : ContinuousOn e (Ioi 0) := fun t ht => (hloc t ht).1.continuousWithinAt
  refine ⟨e, ⟨hcont, injOn_of_isDirectedAt hC hcont (by rcases h.eq_one_or with h | h <;> simp [h])
    (fun t ht => (hloc t ht).2) fun K hK => ?_, hmem, fun T => ?_⟩, fun t ht => (hloc t ht).2⟩
  · refine hK.induction_on (by simp) (fun s t hst ht => ht.mono fun _ h hs => h (hst hs))
      (fun s t hs ht => (hs.and ht).mono fun _ h => not_or.2 h) fun p _ => ?_
    obtain ⟨η, hη, hp⟩ := hN p
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hp, (hmem η hη).mono fun t ht h => h ht⟩
  · obtain ⟨η, ⟨h1, h2⟩, hη⟩ := ((h.isMoved.and (tendsto_inv_nhdsGT_zero.eventually
      (eventually_ge_atTop (R₀ + max T 0)))).and eventually_mem_nhdsWithin).exists
    obtain ⟨η', hη', h3⟩ := h.exists_number η hη
    refine ⟨η', hη', fun p hp => ?_⟩
    obtain ⟨v, rfl⟩ := hA.isOpenQuotientMap_mk.surjective p
    obtain ⟨R, hR, hG⟩ := h3 v hp
    have h4 := h2.trans_lt hR
    exact ⟨R - R₀, mem_Ioi.2 (by linarith [le_max_left T 0]), he v R
      (by linarith [le_max_right T 0]) (h1 v v.2 R hG)⟩

/-- **Signed ends from numbers.** Numbered ends that are apart, and that catch the sequences without
a limit, are all the ends, with the signs of the velocities of their numbers. -/
theorem hasSignedEnds_of_isNumberedEnd (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (hA : HasSlices S A)
    {κ : HalfMap → (ℍ → Phase) → ℤ} (hκ : IsDirection S A κ) {ι : Type*}
    {N : ι → ℝ → Set (MapModuli S A)} {σ : ι → ℤ} (h2 : T2Space (MapModuli S A))
    (hmono : ∀ i {ε ε'}, 0 < ε → ε ≤ ε' → N i ε ⊆ N i ε')
    (hnot : ∀ i p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N i ε)
    (hdis : ∀ i j, i ≠ j → ∃ ε > 0, Disjoint (N i ε) (N j ε))
    (hcpt : ∀ w : ℕ → MapModuli S A,
      (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
        ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (k n) ∈ N i ε)
    (hend : ∀ i, ∃ G u, IsNumberedEnd S A κ (N i) G u (σ i)) : HasSignedEnds N σ := by
  obtain ⟨hchart, C, hC, hdir⟩ := exists_isOrientingFamily hS hA hκ
  refine ⟨h2, hA.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
    hA.isOpenQuotientMap_mk.isOpenMap, hchart, hmono, hnot, hdis, hcpt, C, hC, fun i => ?_⟩
  obtain ⟨G, u, h⟩ := hend i
  obtain ⟨e, he, he'⟩ := h.exists_curve hA hκ (hnot i) hC hdir
  exact ⟨e, he, h.eq_one_or, (eventually_gt_atTop 0).mono he'⟩

end KnotContact
