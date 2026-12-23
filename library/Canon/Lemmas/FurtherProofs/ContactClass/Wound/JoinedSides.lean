/-
Curves whose sides are joined off them do not separate.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Arcs with joined sides

A closed set `Z` with dense complement contains a set with connected complement.  If near every
other point of `Z` the complement of `Z` lies in one connected part, then `Z` has a connected
complement.  For an arc made of parts of cores of bands it is enough to know this at one point.

## Main definitions and results

* `FurtherProofs.ContactClass.HasJoinedSides`: the condition at a point.
* `FurtherProofs.ContactClass.isPreconnected_compl_of_joinedSides`: connected complements.
* `FurtherProofs.ContactClass.HasJoinedSides.of_isPreconnected`: all points of an arc.
* `FurtherProofs.ContactClass.hasJoinedSides_radius`: a radius round which a band leads.
* `FurtherProofs.ContactClass.isPreconnected_compl_union_hook`: an arc that ends inside a band.
-/

open Set Filter Topology FloerAnalysis
open Isotopy (IsBand)
open scoped Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] {Z W : Set S}

/-- Near the point `p` the complement of `Z` lies in one connected part of it. -/
def HasJoinedSides (Z : Set S) (p : S) : Prop :=
  ∃ A ⊆ Zᶜ, IsPreconnected A ∧ ∃ N ∈ 𝓝 p, N ∩ Zᶜ ⊆ A

/-- **Connected complements.** -/
theorem isPreconnected_compl_of_joinedSides (hWZ : W ⊆ Z) (hW : IsPreconnected Wᶜ)
    (hZ : Dense Zᶜ) (h : ∀ p ∈ Z, p ∉ W → HasJoinedSides Z p) : IsPreconnected Zᶜ := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  by_contra hne
  push Not at hne
  obtain ⟨⟨x, hx, hxu⟩, y, hy, hyv⟩ := And.imp not_subset.1 not_subset.1 hne
  -- the points near which the complement lies in one part
  let E : Set S → Set S := fun u => {p | ∀ᶠ z in 𝓝 p, z ∈ Zᶜ → z ∈ u}
  have hE : ∀ u, IsOpen (E u) := fun u => isOpen_setOfPred_eventually_nhds
  have hsub : ∀ {u : Set S}, IsOpen u → u ⊆ E u := fun hu p hp =>
    mem_of_superset (hu.mem_nhds hp) fun z hz _ => hz
  obtain ⟨p, hpW, hpu, hpv⟩ := hW (E u) (E v) (hE u) (hE v) (fun p hp => by
    by_cases hpZ : p ∈ Z
    · obtain ⟨A, hAs, hA, N, hN, hNA⟩ := h p hpZ hp
      refine (isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAs.trans huv)
        (subset_empty_iff.1 fun z hz => hd.subset ⟨hAs hz.1, hz.2⟩)).imp (fun hu => ?_) fun hv => ?_
      · exact mem_of_superset hN fun z hz hzZ => hu (hNA ⟨hz, hzZ⟩)
      · exact mem_of_superset hN fun z hz hzZ => hv (hNA ⟨hz, hzZ⟩)
    · exact (huv hpZ).imp (fun h => hsub hu h) fun h => hsub hv h)
    ⟨y, fun h => hy (hWZ h), hsub hu ((huv hy).resolve_right hyv)⟩
    ⟨x, fun h => hx (hWZ h), hsub hv ((huv hx).resolve_left hxu)⟩
  obtain ⟨z, hz, hzu, hzv⟩ :=
    ((mem_closure_iff_frequently.1 (hZ p)).and_eventually (hpu.and hpv)).exists
  exact notMem_empty z (hd.subset ⟨hz, hzu hz, hzv hz⟩)

variable [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- A part of a core: if the sides are joined at one of its points, they are at all. -/
theorem HasJoinedSides.of_core (hG : IsBand G) {x y w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hZ : ∀ s ∈ Ioo x y, ∀ t : ℝ, |t| < w → (G (s, t) ∈ Z ↔ t = 0)) {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo x y)
    (h : HasJoinedSides Z (G (s₁, 0))) {s : ℝ} (hs : s ∈ Ioo x y) :
    HasJoinedSides Z (G (s, 0)) := by
  obtain ⟨A, hAZ, hA, N, hN, hNA⟩ := h
  have hc := hG.contMDiff.continuous
  have hoff : ∀ {a b : ℝ}, Ioo a b ⊆ Ioo (-w) w → 0 ∉ Ioo a b →
      G '' (Ioo x y ×ˢ Ioo a b) ⊆ Zᶜ := by
    rintro a b hab h0 _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hz
    exact h0 ((hZ s hs t (abs_lt.2 (hab ht))).1 hz ▸ ht)
  have hpre : ∀ a b : ℝ, IsPreconnected (G '' (Ioo x y ×ˢ Ioo a b)) := fun a b =>
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image G hc.continuousOn
  -- each side meets the connected part
  have hmeet : ∀ a b : ℝ, Ioo a b ⊆ Ioo (-w) w → 0 ∉ Ioo a b → (0 : ℝ) ∈ closure (Ioo a b) →
      (A ∩ G '' (Ioo x y ×ˢ Ioo a b)).Nonempty := fun a b hab h0 hcl => by
    obtain ⟨t, htN, ht⟩ := mem_closure_iff_nhds.1 hcl _
      ((hc.comp (Continuous.prodMk_right s₁)).continuousAt.preimage_mem_nhds hN)
    have hm : G (s₁, t) ∈ G '' (Ioo x y ×ˢ Ioo a b) := mem_image_of_mem G ⟨hs₁, ht⟩
    exact ⟨_, hNA ⟨htN, hoff hab h0 hm⟩, hm⟩
  have hp : Ioo (0 : ℝ) w ⊆ Ioo (-w) w := Ioo_subset_Ioo_left (by linarith)
  have hm : Ioo (-w) 0 ⊆ Ioo (-w) w := Ioo_subset_Ioo_right hw.le
  have hp0 : (0 : ℝ) ∉ Ioo 0 w := fun h => lt_irrefl 0 h.1
  have hm0 : (0 : ℝ) ∉ Ioo (-w) 0 := fun h => lt_irrefl 0 h.2
  have hpc : (0 : ℝ) ∈ closure (Ioo 0 w) := by simp [closure_Ioo hw.ne, hw.le]
  have hmc : (0 : ℝ) ∈ closure (Ioo (-w) 0) := by
    simp [closure_Ioo (neg_neg_iff_pos.2 hw).ne, hw.le]
  refine ⟨A ∪ G '' (Ioo x y ×ˢ Ioo 0 w) ∪ G '' (Ioo x y ×ˢ Ioo (-w) 0),
    union_subset (union_subset hAZ (hoff hp hp0)) (hoff hm hm0), ?_, G '' (Ioo x y ×ˢ Ioo (-w) w),
    (hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => (abs_lt.2 hp.2).trans_le hw1).mem_nhds
      (mem_image_of_mem G ⟨hs, by linarith, hw⟩), ?_⟩
  · refine IsPreconnected.union' ?_ (IsPreconnected.union' (hmeet _ _ hp hp0 hpc) hA (hpre 0 w))
      (hpre (-w) 0)
    exact (hmeet _ _ hm hm0 hmc).mono (inter_subset_inter_left _ subset_union_left)
  · rintro _ ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hz⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inr (mem_image_of_mem G ⟨hs, ht.1, h⟩)
    · exact absurd ((hZ s hs t (abs_lt.2 ht)).2 h) hz
    · exact Or.inl (Or.inr (mem_image_of_mem G ⟨hs, h, ht.2⟩))

/-- **An arc of cores**: if the sides are joined at one of its points, they are at all. -/
theorem HasJoinedSides.of_isPreconnected {P : Set S} (hP : IsPreconnected P)
    (hZ : ∀ p ∈ P, ∃ G : ℝ × ℝ → S, IsBand G ∧ ∃ s, G (s, 0) = p ∧
      ∀ᶠ z in 𝓝 (s, (0 : ℝ)), G z ∈ Z ↔ z.2 = 0)
    {p₁ : S} (hp₁ : p₁ ∈ P) (h : HasJoinedSides Z p₁) {p : S} (hp : p ∈ P) :
    HasJoinedSides Z p := by
  have hloc : ∀ p ∈ P, ∃ N, IsOpen N ∧ p ∈ N ∧
      ∀ p₁ ∈ N ∩ Z, ∀ p₂ ∈ N ∩ Z, HasJoinedSides Z p₁ → HasJoinedSides Z p₂ := fun p hp => by
    obtain ⟨G, hG, s, rfl, hev⟩ := hZ p hp
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set w := min ε 1
    have hw : 0 < w := lt_min hε one_pos
    have hw1 : w ≤ 1 := min_le_right _ _
    have hwin : ∀ r ∈ Ioo (s - ε) (s + ε), ∀ t : ℝ, |t| < w → (G (r, t) ∈ Z ↔ t = 0) :=
      fun r hr t ht => hball (y := (r, t)) (max_lt
        (by rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        (by rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _)))
    refine ⟨G '' (Ioo (s - ε) (s + ε) ×ˢ Ioo (-w) w),
      hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => (abs_lt.2 hp.2).trans_le hw1,
      mem_image_of_mem G ⟨⟨by linarith, by linarith⟩, by linarith, hw⟩, ?_⟩
    rintro _ ⟨⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩, hz⟩ _ ⟨⟨⟨r', t'⟩, ⟨hr', ht'⟩, rfl⟩, hz'⟩ h
    obtain rfl := (hwin r hr t (abs_lt.2 ht)).1 hz
    obtain rfl := (hwin r' hr' t' (abs_lt.2 ht')).1 hz'
    exact h.of_core hG hw hw1 hwin hr hr'
  have hPZ : P ⊆ Z := fun p hp => by
    obtain ⟨G, -, s, rfl, hev⟩ := hZ p hp
    exact hev.self_of_nhds.2 rfl
  choose N hN hpN hNj using hloc
  by_contra hn
  obtain ⟨z, hz, hzu, hzv⟩ := hP (⋃ (p) (hp : p ∈ P) (_ : HasJoinedSides Z p), N p hp)
    (⋃ (p) (hp : p ∈ P) (_ : ¬HasJoinedSides Z p), N p hp)
    (isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_iUnion fun _ => hN p hp)
    (isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_iUnion fun _ => hN p hp)
    (fun p hp => by
      by_cases hj : HasJoinedSides Z p
      · exact Or.inl (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, mem_iUnion.2 ⟨hj, hpN p hp⟩⟩⟩)
      · exact Or.inr (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, mem_iUnion.2 ⟨hj, hpN p hp⟩⟩⟩))
    ⟨p₁, hp₁, mem_iUnion.2 ⟨p₁, mem_iUnion.2 ⟨hp₁, mem_iUnion.2 ⟨h, hpN p₁ hp₁⟩⟩⟩⟩
    ⟨p, hp, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, mem_iUnion.2 ⟨hn, hpN p hp⟩⟩⟩⟩
  simp only [mem_iUnion] at hzu hzv
  obtain ⟨p', hp', hj, hz'⟩ := hzu
  obtain ⟨p'', hp'', hj', hz''⟩ := hzv
  exact hj' (hNj p'' hp'' z ⟨hz'', hPZ hz⟩ p'' ⟨hpN p'' hp'', hPZ hp''⟩
    (hNj p' hp' p' ⟨hpN p' hp', hPZ hp'⟩ z ⟨hz', hPZ hz⟩ hj))

/-- **A radius round which a band leads**: in a strip of the band the set `Z` is the core and one
radius. -/
theorem hasJoinedSides_radius (hG : IsBand G) {q w : ℝ} (hw : w ≤ 1)
    (hZ : ∀ s t : ℝ, |t| < w → t ≠ 0 → (G (s, t) ∈ Z ↔ ∃ k : ℤ, s = q + k * (2 * π))) {t : ℝ}
    (ht : |t| < w) (h0 : t ≠ 0) : HasJoinedSides Z (G (q, t)) := by
  have hc := hG.contMDiff.continuous
  -- the side of the core on which the point lies
  obtain ⟨a, b, hab, htab, h0ab⟩ : ∃ a b : ℝ, Ioo a b ⊆ Ioo (-w) w ∧ t ∈ Ioo a b ∧ 0 ∉ Ioo a b := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-w, 0, Ioo_subset_Ioo_right ((abs_nonneg t).trans ht.le), ⟨(abs_lt.1 ht).1, h⟩,
        fun h => lt_irrefl 0 h.2⟩
    · exact ⟨0, w, Ioo_subset_Ioo_left (neg_nonpos.2 ((abs_nonneg t).trans ht.le)),
        ⟨h, (abs_lt.1 ht).2⟩, fun h => lt_irrefl 0 h.1⟩
  have hmem : ∀ {s r : ℝ}, r ∈ Ioo a b → (G (s, r) ∈ Z ↔ ∃ k : ℤ, s = q + k * (2 * π)) :=
    fun hr => hZ _ _ (abs_lt.2 (hab hr)) fun h => h0ab (h ▸ hr)
  have hnot : ∀ {s r : ℝ}, s ∈ Ioo q (q + 2 * π) → r ∈ Ioo a b → G (s, r) ∉ Z := fun hs hr h => by
    obtain ⟨k, hk⟩ := (hmem hr).1 h
    have h1 : (0 : ℝ) < k := by
      by_contra hk0
      nlinarith [hs.1, Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by
      by_contra hk0
      nlinarith [hs.2, Real.pi_pos]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  refine ⟨G '' (Ioo q (q + 2 * π) ×ˢ Ioo a b), ?_,
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image G hc.continuousOn,
    G '' (Ioo (q - 2 * π) (q + 2 * π) ×ˢ Ioo a b),
    (hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      (abs_lt.2 (hab hp.2)).trans_le hw).mem_nhds
      (mem_image_of_mem G ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, htab⟩), ?_⟩
  · rintro _ ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
    exact hnot hs hr
  · rintro _ ⟨⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩, hz⟩
    rcases lt_trichotomy s q with h | h | h
    · rw [← hG.periodic]
      exact mem_image_of_mem G ⟨⟨by linarith [hs.1], by linarith⟩, hr⟩
    · exact absurd ((hmem hr).2 ⟨0, by simp [h]⟩) hz
    · exact mem_image_of_mem G ⟨⟨h, hs.2⟩, hr⟩

/-- **An arc that ends inside a band**: in a part of the strip the set `Z` is the core up to the
angle `s₀`, and there the radius up to the height `t₁`. -/
theorem hasJoinedSides_hook (hG : IsBand G) {x y s₀ t₁ : ℝ} (hs₀ : s₀ ∈ Ioo x y)
    (ht₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (hZ : ∀ s ∈ Ioo x y, ∀ t : ℝ, |t| < 1 →
      (G (s, t) ∈ Z ↔ t = 0 ∧ s ≤ s₀ ∨ s = s₀ ∧ t ∈ Icc 0 t₁)) {s t : ℝ} (hs : s ∈ Ioo x y)
    (ht : |t| < 1) : HasJoinedSides Z (G (s, t)) := by
  have hc := hG.contMDiff.continuous
  have hpre : ∀ a b c d : ℝ, IsPreconnected (Ioo a b ×ˢ Ioo c d) := fun a b c d =>
    isPreconnected_Ioo.prod isPreconnected_Ioo
  set R : Set (ℝ × ℝ) := Ioo x y ×ˢ Ioo (-1) 0 ∪ Ioo s₀ y ×ˢ Ioo (-1) 1 ∪ Ioo x y ×ˢ Ioo t₁ 1 ∪
    Ioo x s₀ ×ˢ Ioo 0 1
  have hR : IsPreconnected R := by
    obtain ⟨a, ha⟩ := exists_between hs₀.2
    obtain ⟨b, hb⟩ := exists_between hs₀.1
    obtain ⟨c, hc⟩ := exists_between ht₁.2
    refine IsPreconnected.union' ⟨(b, c), Or.inr ?_, ?_⟩ (IsPreconnected.union' ⟨(a, c),
      Or.inr ?_, ?_⟩ (IsPreconnected.union' ⟨(a, -1 / 2), ?_, ?_⟩ (hpre _ _ _ _) (hpre _ _ _ _))
      (hpre _ _ _ _)) (hpre _ _ _ _)
    · exact ⟨⟨hb.1, hb.2.trans hs₀.2⟩, hc⟩
    · exact ⟨hb, ht₁.1.trans_lt hc.1, hc.2⟩
    · exact ⟨ha, by linarith [ht₁.1, hc.1], hc.2⟩
    · exact ⟨⟨hs₀.1.trans ha.1, ha.2⟩, hc⟩
    · exact ⟨⟨hs₀.1.trans ha.1, ha.2⟩, by norm_num⟩
    · exact ⟨ha, by norm_num⟩
  have hsub : R ⊆ Ioo x y ×ˢ Ioo (-1) 1 := union_subset (union_subset (union_subset
    (prod_mono_right (Ioo_subset_Ioo_right zero_le_one)) (prod_mono_left
      (Ioo_subset_Ioo_left hs₀.1.le))) (prod_mono_right (Ioo_subset_Ioo_left
        (by linarith [ht₁.1])))) (prod_mono (Ioo_subset_Ioo_right hs₀.2.le)
          (Ioo_subset_Ioo_left (by norm_num)))
  have hiff : ∀ s ∈ Ioo x y, ∀ t ∈ Ioo (-1 : ℝ) 1, (s, t) ∈ R ↔ G (s, t) ∉ Z := by
    intro s hs t ht
    rw [hZ s hs t (abs_lt.2 ht)]
    constructor
    · rintro (((h | h) | h) | h) (⟨h0, h1⟩ | ⟨h0, h1⟩)
      exacts [h.2.2.ne h0, h.2.2.not_ge h1.1, h.1.1.not_ge h1, h.1.1.ne' h0,
        (ht₁.1.trans_lt h.2.1).ne' h0, h.2.1.not_ge h1.2, h.2.1.ne' h0, h.1.2.ne h0]
    · intro h
      push Not at h
      rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
      · exact Or.inl (Or.inl (Or.inl ⟨hs, ht.1, ht0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h.1 ht0, hs.2⟩, ht⟩))
      · rcases lt_trichotomy s s₀ with hs0 | hs0 | hs0
        · exact Or.inr ⟨⟨hs.1, hs0⟩, ht0, ht.2⟩
        · exact Or.inl (Or.inr ⟨hs, not_le.1 fun h1 => h.2 hs0 ⟨ht0.le, h1⟩, ht.2⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hs0, hs.2⟩, ht⟩))
  refine ⟨G '' R, ?_, hR.image G hc.continuousOn, G '' (Ioo x y ×ˢ Ioo (-1) 1),
    (hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => abs_lt.2 hp.2).mem_nhds
      (mem_image_of_mem G ⟨hs, abs_lt.1 ht⟩), ?_⟩
  · rintro _ ⟨⟨s, r⟩, hp, rfl⟩
    exact (hiff s (hsub hp).1 r (hsub hp).2).1 hp
  · rintro _ ⟨⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩, hz⟩
    exact mem_image_of_mem G ((hiff s hs r hr).2 hz)

/-- The *hook* in the band `G`: the core from the angle `x` to `s₀` and there the radius up to the
height `t₁`. -/
def bandHook (G : ℝ × ℝ → S) (x s₀ t₁ : ℝ) : Set S :=
  G '' (Icc x s₀ ×ˢ {0} ∪ {s₀} ×ˢ Icc 0 t₁)

/-- A hook is closed. -/
theorem isClosed_bandHook [T2Space S] (hG : IsBand G) (x s₀ t₁ : ℝ) :
    IsClosed (bandHook G x s₀ t₁) :=
  (((isCompact_Icc.prod isCompact_singleton).union
    (isCompact_singleton.prod isCompact_Icc)).image hG.contMDiff.continuous).isClosed

/-- **A hook does not separate**: it starts on a set with connected dense complement and runs in a
sector that misses this set. -/
theorem isPreconnected_compl_union_hook [T2Space S] (hG : IsBand G) (hW : IsPreconnected Wᶜ)
    (hWd : Dense Wᶜ) {x y s₀ t₁ : ℝ} (hs₀ : s₀ ∈ Ioo x y) (hxy : y ≤ x + 2 * π)
    (ht₁ : t₁ ∈ Ico (0 : ℝ) 1) (hx : G (x, 0) ∈ W)
    (hfree : ∀ s ∈ Ioo x y, ∀ t : ℝ, |t| < 1 → G (s, t) ∉ W) :
    IsPreconnected (W ∪ bandHook G x s₀ t₁)ᶜ ∧ Dense (W ∪ bandHook G x s₀ t₁)ᶜ := by
  have hc := hG.contMDiff.continuous
  have hmem : ∀ s ∈ Ioo x y, ∀ t : ℝ, |t| < 1 → (G (s, t) ∈ W ∪ bandHook G x s₀ t₁ ↔
      t = 0 ∧ s ≤ s₀ ∨ s = s₀ ∧ t ∈ Icc 0 t₁) := fun s hs t ht => by
    rw [mem_union, or_iff_right (hfree s hs t ht)]
    constructor
    · rintro ⟨⟨r, u⟩, hru, e⟩
      have hu : |u| < 1 ∧ r ∈ Icc x s₀ := by
        rcases hru with ⟨hr, rfl : u = 0⟩ | ⟨rfl : r = s₀, hu⟩
        · exact ⟨by simp, hr⟩
        · exact ⟨by rw [abs_of_nonneg hu.1]; exact hu.2.trans_lt ht₁.2, hs₀.1.le, le_rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hG.eq_of_abs_lt hu.1 ht e (abs_lt.2
        ⟨by simp only; linarith [hu.2.1, hs.2], by simp only; linarith [hu.2.2, hs₀.2, hs.1]⟩))
      exact hru.imp (fun h => ⟨h.2, h.1.2⟩) fun h => h
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact mem_image_of_mem G (Or.inl ⟨⟨hs.1.le, h⟩, rfl⟩)
      · exact mem_image_of_mem G (Or.inr ⟨rfl, h⟩)
  have hd : Dense (W ∪ bandHook G x s₀ t₁)ᶜ := fun z => by
    by_cases hz : z ∈ bandHook G x s₀ t₁
    · have hQ : G '' (Ioo x s₀ ×ˢ Ioo 0 1) ⊆ (W ∪ bandHook G x s₀ t₁)ᶜ := by
        rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ h
        rcases (hmem s ⟨hs.1, hs.2.trans hs₀.2⟩ t (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩)).1 h with
          h | h
        exacts [ht.1.ne' h.1, hs.2.ne h.1]
      refine closure_mono hQ (image_closure_subset_closure_image hc ?_)
      rw [closure_prod_eq, closure_Ioo hs₀.1.ne, closure_Ioo zero_ne_one]
      obtain ⟨⟨s, t⟩, h, rfl⟩ := hz
      refine mem_image_of_mem G ?_
      rcases h with ⟨hs, rfl : t = 0⟩ | ⟨rfl : s = s₀, ht⟩
      exacts [⟨hs, by simp⟩, ⟨⟨hs₀.1.le, le_rfl⟩, ht.1, ht.2.trans ht₁.2.le⟩]
    · rw [compl_union, inter_comm]
      exact (isClosed_bandHook hG x s₀ t₁).isOpen_compl.inter_closure ⟨hz, hWd z⟩
  refine ⟨isPreconnected_compl_of_joinedSides subset_union_left hW hd fun p hp hpW => ?_, hd⟩
  obtain ⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩ | ⟨rfl : s = s₀, ht⟩, rfl⟩ := hp.resolve_left hpW
  · exact hasJoinedSides_hook hG hs₀ ht₁ hmem ⟨hs.1.lt_of_ne fun h => hpW
      (by rwa [← show x = s from h]), hs.2.trans_lt hs₀.2⟩ (by simp)
  · exact hasJoinedSides_hook hG hs₀ ht₁ hmem hs₀
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt ht₁.2)

end FurtherProofs.ContactClass

end
