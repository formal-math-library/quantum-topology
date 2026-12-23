/-
Disjoint connected compact subsets of the square are smoothed to a 1-manifold.
-/
import Canon.Lemmas.Checks.TemperleyLieb.DrawnArcs
import Canon.Lemmas.Links2.TemperleyLieb.SmoothArcs

/-!
# Smoothing of disjoint connected compact sets

Disjoint connected compact subsets of the unit square, some of which contain two of the chosen
points of its edges, have smooth arcs and circles near them that are disjoint as well.

## Main results

* `Published2.Links.TemperleyLieb.exists_isParametrisation`: these arcs and circles form a smooth
  1-manifold in the square, as near to the given sets as one likes.
-/

open Set Function Metric Filter Sum
open TemperleyLieb TemperleyLiebB Checks.DrawnArcs
open scoped ContDiff Topology ENNReal

noncomputable section

namespace Published2.Links.TemperleyLieb

variable {m n c : ℕ}

/-- Disjoint sets of a finite family of compact sets have disjoint neighbourhoods of one radius. -/
theorem exists_disjoint_thickening {X ι : Type*} [MetricSpace X] [Finite ι] {P : ι → Set X}
    (hP : ∀ i, IsCompact (P i)) {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, r ≤ ε ∧
      ∀ i j, Disjoint (P i) (P j) → Disjoint (thickening r (P i)) (thickening r (P j)) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, Disjoint (P i) (P j) →
      Disjoint (thickening r (P i)) (thickening r (P j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : Disjoint (P i) (P j)
    · obtain ⟨δ, hδ, hd⟩ := h.exists_thickenings (hP i) (hP j).isClosed
      filter_upwards [Ioc_mem_nhdsGT hδ] with r hr _
      exact hd.mono (thickening_mono hr.2 _) (thickening_mono hr.2 _)
    · exact Eventually.of_forall fun r h' => (h h').elim
  obtain ⟨r, h, hr⟩ := (h.and (Ioc_mem_nhdsGT hε)).exists
  exact ⟨r, hr.1, hr.2, h⟩

/-- The chosen points lie on the edges of the square. -/
theorem mark_snd (z : Fin m ⊕ Fin n) : (mark z).2 = 0 ∨ (mark z).2 = 1 := by
  cases z
  exacts [Or.inl rfl, Or.inr rfl]

/-- A smooth arc near a connected compact subset of the closed square which contains two chosen
points joins these points and comes near every point of the subset. -/
theorem exists_arc_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKs : K ⊆ Icc 0 1 ×ˢ Icc 0 1) {z w : Fin m ⊕ Fin n} (hzw : z ≠ w) (hz : mark z ∈ K)
    (hw : mark w ∈ K) {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Injective γ ∧ γ 0 = mark z ∧
      γ 1 = mark w ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ thickening r K ∩ openSquare) ∧
      ∀ p ∈ K, ∃ t ∈ Ioo (0 : ℝ) 1, dist p (γ t) < 2 * r := by
  obtain ⟨W, hW, hWf, hWK⟩ := exists_finite_near hK hKs hr
  have : Finite W := hWf
  have hev : ∀ x : Fin m ⊕ Fin n, mark x ∈ K →
      ∀ᶠ p in 𝓝 (mark x), p.2 ∈ Ioo (0 : ℝ) 1 → p ∈ thickening r K ∩ openSquare := fun x hx => by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hr K hx),
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (mark_fst_mem x))] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_arc
    (isOpen_thickening.inter (isOpen_Ioo.prod isOpen_Ioo))
    (isPreconnected_thickening_inter hKc hKs hr) (fun p hp => hp.2.2) (mark_injective.ne hzw)
    (mark_snd z) (mark_snd w) (hev z hz) (hev w hw) (w := ((↑) : W → ℝ × ℝ))
    Subtype.val_injective fun p => hW p.2
  refine ⟨γ, h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := hWK p hp
  obtain ⟨t, ht, e⟩ := h7 ⟨q, hq⟩
  exact ⟨t, ht, e ▸ hpq⟩

/-- A smooth circle near a connected compact subset of the closed square comes near every point of
the subset. -/
theorem exists_circle_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : IsConnected K)
    (hKs : K ⊆ Icc 0 1 ×ˢ Icc 0 1) {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ Periodic γ 1 ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ (∀ t, γ t ∈ thickening r K ∩ openSquare) ∧
      ∀ p ∈ K, ∃ t, dist p (γ t) < 2 * r := by
  obtain ⟨W, hW, hWf, hWK⟩ := exists_finite_near hK hKs hr
  have : Finite W := hWf
  obtain ⟨p₀, hp₀⟩ := hKc.nonempty
  obtain ⟨w₀, hw₀, -⟩ := hWK p₀ hp₀
  obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := exists_circle
    (isOpen_thickening.inter (isOpen_Ioo.prod isOpen_Ioo))
    ⟨⟨w₀, hW hw₀⟩, isPreconnected_thickening_inter hKc.isPreconnected hKs hr⟩
    (q := ((↑) : W → ℝ × ℝ)) Subtype.val_injective fun p => hW p.2
  refine ⟨γ, h1, h2, h3, h4, h5, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := hWK p hp
  obtain ⟨t, e⟩ := h6 ⟨q, hq⟩
  exact ⟨t, e ▸ hpq⟩

/-- **Smoothing.** Disjoint connected compact subsets of the closed square, one through the chosen
points `z` and `f z` for each `z` and `c` others, have near them a smooth 1-manifold with `c`
circles whose arcs join the chosen points as `f` does. -/
theorem exists_isParametrisation {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hinv : ∀ z, f (f z) = z)
    (hfix : ∀ z, f z ≠ z) {K : Fin m ⊕ Fin n → Set (ℝ × ℝ)} {O : Fin c → Set (ℝ × ℝ)}
    (hK : ∀ z, IsCompact (K z) ∧ IsConnected (K z) ∧ K z ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (hKm : ∀ z, mark z ∈ K z) (hKf : ∀ z, K (f z) = K z)
    (hO : ∀ i, IsCompact (O i) ∧ IsConnected (O i) ∧ O i ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (hKK : ∀ z w, w ≠ z → w ≠ f z → Disjoint (K z) (K w)) (hKO : ∀ z i, Disjoint (K z) (O i))
    (hOO : Pairwise fun i j => Disjoint (O i) (O j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℕ) (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ),
      IsParametrisation m n arc circle ∧ Joins arc f ∧
        hausdorffEDist (picture arc circle) ((⋃ z, K z) ∪ ⋃ i, O i) ≤ ENNReal.ofReal ε := by
  classical
  -- disjoint pieces have disjoint neighbourhoods
  obtain ⟨r, hr, hrε, hd⟩ := exists_disjoint_thickening (P := Sum.elim K O)
    (Sum.rec (fun z => (hK z).1) fun i => (hO i).1) (half_pos hε)
  choose γ hγ hγ' hγi hγ0 hγ1 hγU hγK using fun z => exists_arc_near (hK z).1
    (hK z).2.1.isPreconnected (hK z).2.2 (hfix z).symm (hKm z) (hKf z ▸ hKm (f z)) hr
  choose circle hc hcp hc' hci hcU hcO using fun i =>
    exists_circle_near (hO i).1 (hO i).2.1 (hO i).2.2 hr
  -- one arc for each pair, from the point that comes first
  let S := {x : Fin m ⊕ Fin n // boundaryPos x < boundaryPos (f x)}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hpair : ∀ x, ∃ i, (e i).1 = x ∨ (e i).1 = f x := by
    intro x
    rcases lt_trichotomy (boundaryPos x) (boundaryPos (f x)) with h | h | h
    · exact ⟨e.symm ⟨x, h⟩, Or.inl (by simp)⟩
    · exact absurd (boundaryPos_injective h).symm (hfix x)
    · exact ⟨e.symm ⟨f x, by rwa [hinv]⟩, Or.inr (by simp)⟩
  have hγI : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, γ z t ∈ thickening r (K z) := by
    intro z t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact self_subset_thickening hr _ (hγ0 z ▸ hKm z)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact self_subset_thickening hr _ (hγ1 z ▸ hKf z ▸ hKm (f z))
    · exact (hγU z t ⟨h0, h1⟩).1
  have hends : ∀ z, ({γ z 0, γ z 1} : Set (ℝ × ℝ)) = {mark z, mark (f z)} := fun z => by
    rw [hγ0, hγ1]
  have hjoins : Joins (fun i => γ (e i).1) f := fun x => by
    obtain ⟨i, h | h⟩ := hpair x
    · exact ⟨i, by rw [hends, h]⟩
    · exact ⟨i, by rw [hends, h, hinv, pair_comm]⟩
  refine ⟨Fintype.card S, fun i => γ (e i).1, circle, ⟨fun i => ⟨hγ _, fun t _ => hγ' _ t,
    fun t ht => (hγU _ t ht).2⟩, fun j => ⟨hc j, hcp j, hc' j, fun t => (hcU j t).2⟩,
    fun i j s hs t ht h => ?_, fun j j' s t h => ?_, fun i j s hs t h => ?_, ?_⟩, hjoins, ?_⟩
  · have hij : i = j := by
      by_contra hne
      have h1 : (e j).1 ≠ (e i).1 := fun h => hne (e.injective (Subtype.ext h)).symm
      have h2 : (e j).1 ≠ f (e i).1 := fun h => by
        have hi := (e i).2
        have hj := (e j).2
        rw [h, hinv] at hj
        omega
      exact (hd (inl (e i).1) (inl (e j).1) (hKK _ _ h1 h2)).ne_of_mem (hγI _ s hs) (hγI _ t ht) h
    subst hij
    exact ⟨rfl, hγi _ h⟩
  · have hj : j = j' := by
      by_contra hne
      exact (hd (inr j) (inr j') (hOO hne)).ne_of_mem (hcU j s).1 (hcU j' t).1 h
    subst hj
    exact ⟨rfl, hci _ _ _ h⟩
  · exact (hd (inl (e i).1) (inr j) (hKO _ _)).ne_of_mem (hγI _ s hs) (hcU j t).1 h
  · rw [← range_mark]
    ext p
    simp only [hends, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    · rintro ⟨x, rfl⟩
      obtain ⟨i, h | h⟩ := hpair x
      exacts [⟨i, Or.inl (by rw [h])⟩, ⟨i, Or.inr (by rw [h, hinv]; rfl)⟩]
  · have hle : ∀ {p q : ℝ × ℝ}, dist p q < 2 * r → edist p q ≤ ENNReal.ofReal ε := fun h => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine hausdorffEDist_le_of_mem_edist (fun p hp => ?_) fun p hp => ?_
    · rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨q, hq, hpq⟩ := mem_thickening_iff.1 (hγI _ t ht)
        exact ⟨q, Or.inl (mem_iUnion.2 ⟨_, hq⟩), hle (by linarith)⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨q, hq, hpq⟩ := mem_thickening_iff.1 (hcU j t).1
        exact ⟨q, Or.inr (mem_iUnion.2 ⟨_, hq⟩), hle (by linarith)⟩
    · rcases hp with hp | hp
      · obtain ⟨z, hz⟩ := mem_iUnion.1 hp
        obtain ⟨i, hi⟩ := hpair z
        have hKi : K (e i).1 = K z := hi.elim (congrArg K) fun h => h ▸ hKf z
        obtain ⟨t, ht, hpt⟩ := hγK (e i).1 p (hKi ▸ hz)
        exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩), hle hpt⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        obtain ⟨t, hpt⟩ := hcO j p hj
        exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), hle hpt⟩

end Published2.Links.TemperleyLieb
