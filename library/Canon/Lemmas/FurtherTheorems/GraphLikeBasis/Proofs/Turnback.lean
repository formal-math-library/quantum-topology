/-
Flat vectors whose diagram turns back at a coloured point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackCylinder
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollarStrip
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ReplacedArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.TurnedTangle
import Canon.Lemmas.Skein.CableCentre
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# Turnbacks at the coloured points

A diagram other than the identity on the edge of a coloured point joins two neighbouring strands
there.  The arc may be drawn in the collar, where it is a turnback; so zero is a flat vector with
this diagram.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isFlatVector_zero`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT WRT.CollarArch TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A diagram other than the identity joins two neighbouring points on each side. -/
theorem exists_sidePoint_eq {n : ℕ} {D : Diagram n n} (hD : D ≠ Diagram.id n) (b : Bool) :
    ∃ k k' : Fin n, (k : ℕ) + 1 = k' ∧ D.1 (sidePoint b k) = sidePoint b k' := by
  cases b
  · have hD' : D.flip ≠ Diagram.id n := fun h => hD
      (by rw [← Diagram.flip_flip D, h, Diagram.flip_id])
    obtain ⟨i, hi, h⟩ := Diagram.exists_inr_succ_of_ne_id hD'
    refine ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, rfl, ?_⟩
    simpa [Diagram.flip, flipPartner, sidePoint] using congrArg Sum.swap h
  · obtain ⟨i, hi, h⟩ := Diagram.exists_inr_succ_of_ne_id hD
    exact ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, rfl, h⟩

/-- Seen from a banded point, whichever way it runs, a diagram other than the identity on its edge
joins two neighbouring strands. -/
theorem exists_strands {n c : ℕ} (hc : n = c) {D : Diagram n n} (hD : D ≠ Diagram.id n) (b : Bool)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (l l' : Fin n) (k k' : Fin c), (k : ℕ) + 1 = k' ∧ D.1 (sidePoint b l) = sidePoint b l' ∧
      ε * cableCentre c k = cableCentre n l ∧ ε * cableCentre c k' = cableCentre n l' := by
  subst hc
  obtain ⟨k, k', hk, h⟩ := exists_sidePoint_eq hD b
  rcases hε with rfl | rfl
  · exact ⟨k, k', k, k', hk, h, one_mul _, one_mul _⟩
  · refine ⟨k', k, k'.rev, k.rev, ?_, by rw [← h, D.2.1], ?_, ?_⟩
    · have := k'.2
      rw [Fin.val_rev, Fin.val_rev]
      omega
    · rw [cableCentre_rev, neg_one_mul, neg_neg]
    · rw [cableCentre_rev, neg_one_mul, neg_neg]

variable {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → H.toBordismB.carrier} {a : Fin m → ℝ × ℝ → H.toBordismB.carrier}

/-- A band joins the strands whose centres are on its centre line. -/
theorem exists_joinsStrands (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => H.toBordismB.outCollar (halfLineMk 0, P.cable l t)) b a)
    {i : Fin P.count} {k k' : Fin (P.colour i)} (hk : k ≠ k') {j : Fin m}
    (h : ∀ l, l = k ∨ l = k' → H.toBordismB.outCollar
      (halfLineMk 0, P.interval i (cableCentre _ l)) ∈ a j '' (Icc 0 1 ×ˢ {0})) :
    ∃ e, JoinsStrands P H (a j) e i k k' := by
  obtain ⟨i₁, i₂, hends⟩ := hp.2.2.2.2.2.2.2.1 j
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
  have key : ∀ l, l = k ∨ l = k' →
      (∀ t, P.cable i₁ t = P.interval i (cableStrand _ l t)) ∨
        ∀ t, P.cable i₂ t = P.interval i (cableStrand _ l t) := by
    intro l hl
    obtain ⟨l', hl'⟩ := FurtherNotions.PointAction.exists_cable_eq P i l
    obtain ⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, hst⟩ := h l hl
    have h1 : P.interval i (cableCentre _ l) = P.cable l' 0 := by simp [hl', cableStrand]
    rw [h1] at hst
    have hb : a j (s, 0) ∈ regionBoundary (𝓡∂ (2 + 1)) univ := by
      refine Or.inr ⟨mem_univ _, ?_⟩
      rw [hst, H.toBordismB.boundary_eq]
      exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    rcases (hp.2.2.2.2.2.2.1 j (s, 0) ⟨hs, h0⟩).2.1 hb with rfl | rfl
    · rw [(hends 0 h0).1, neg_zero] at hst
      have h2 := (Prod.mk.inj (H.toBordismB.injective_outCollar hst)).2
      rw [(BandedPoints.cable_eq_cable h0 h0 h2).1]
      exact Or.inl hl'
    · rw [(hends 0 h0).2] at hst
      have h2 := (Prod.mk.inj (H.toBordismB.injective_outCollar hst)).2
      rw [(BandedPoints.cable_eq_cable h0 h0 h2).1]
      exact Or.inr hl'
  have hne : ∀ i', (∀ t, P.cable i' t = P.interval i (cableStrand _ k t)) →
      ¬ ∀ t, P.cable i' t = P.interval i (cableStrand _ k' t) := fun i' h1 h2 => hk <| by
    have h3 := (h1 0).symm.trans (h2 0)
    have h4 := (P.interval_injective i i _ (cableStrand_mem_Icc _ h0) _
      (cableStrand_mem_Icc _ h0) h3).2
    simpa [cableStrand, (strictMono_cableCentre _).injective.eq_iff] using h4
  rcases key k (Or.inl rfl), key k' (Or.inr rfl) with ⟨h1 | h1, h2 | h2⟩
  · exact (hne _ h1 h2).elim
  · refine ⟨false, fun t ht => ?_⟩
    rw [endGerm_false, endGerm_false, (hends _ (hneg ht)).1, (hends _ (hneg ht)).2, neg_neg]
    exact ⟨congrArg (fun y => H.toBordismB.outCollar (halfLineMk 0, y)) (h1 t),
      congrArg (fun y => H.toBordismB.outCollar (halfLineMk 0, y)) (h2 (-t))⟩
  · refine ⟨true, fun t ht => ?_⟩
    rw [endGerm_true, endGerm_true, sub_zero, sub_self, (hends _ ht).1, (hends _ ht).2]
    exact ⟨congrArg (fun y => H.toBordismB.outCollar (halfLineMk 0, y)) (h1 t),
      congrArg (fun y => H.toBordismB.outCollar (halfLineMk 0, y)) (h2 (-t))⟩
  · exact (hne _ h1 h2).elim

theorem centreLine_subset : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ domain := prod_mono Subset.rfl (by simp)

/-- The centre line of a band and the other centre lines are compact. -/
theorem isCompact_bandLines {k : ℕ} {ξ : Fin k → ℝ → H.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) (j : Fin m) :
    IsCompact (a j '' (Icc 0 1 ×ˢ {0})) ∧
      IsCompact (bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0})) := by
  have ha : ∀ j, IsCompact (a j '' (Icc 0 1 ×ˢ {0})) := fun j =>
    (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((hp.2.2.1 j).continuousOn.mono centreLine_subset)
  have hb : ∀ i, IsCompact (b i '' (univ ×ˢ {0})) := fun i => by
    have h1 : b i '' (univ ×ˢ {0}) = range fun s => b i (s, 0) := by
      ext x
      simp
    rw [h1]
    exact Periodic.compact_of_continuous (c := 1) (fun s => hp.1.2.1 i s 0) one_ne_zero
      ((hp.1.1 i).continuous.comp (by fun_prop))
  refine ⟨ha j, ?_⟩
  have h1 : bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0}) = (⋃ i, b i '' (univ ×ˢ {0})) ∪
      ⋃ j' ∈ ({j}ᶜ : Set (Fin m)), a j' '' (Icc 0 1 ×ˢ {0}) := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxj⟩
      · exact Or.inl hx
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨j', fun h => hxj (h ▸ hj'), hj'⟩)
    · rintro (hx | hx)
      · refine ⟨Or.inl hx, ?_⟩
        obtain ⟨i, ⟨s, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := mem_iUnion.1 hx
        rintro ⟨q, hq, h⟩
        exact hp.2.2.2.2.2.1 i j s 0 (by simp) q (centreLine_subset hq) h.symm
      · obtain ⟨j', hj', hx⟩ := mem_iUnion₂.1 hx
        refine ⟨Or.inr (mem_iUnion.2 ⟨j', hx⟩), ?_⟩
        obtain ⟨q, hq, rfl⟩ := hx
        rintro ⟨q', hq', h⟩
        exact hj' (hp.2.2.2.2.1 j j' q' (centreLine_subset hq') q (centreLine_subset hq) h).1.symm
  rw [h1]
  exact (isCompact_iUnion hb).union ((toFinite _).isCompact_biUnion fun j _ => ha j)

/-- The other centre lines miss the band. -/
theorem bandLines_sdiff_subset {k : ℕ} {ξ : Fin k → ℝ → H.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) (j : Fin m) :
    bandLines b a {0} \ a j '' (Icc 0 1 ×ˢ {0}) ⊆ (bandSet b ∪ arcSet a) \ a j '' domain := by
  rintro x ⟨hx | hx, hxj⟩
  · obtain ⟨i, ⟨s, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨Or.inl ⟨i, s, 0, by simp, rfl⟩, ?_⟩
    rintro ⟨q, hq, h⟩
    exact hp.2.2.2.2.2.1 i j s 0 (by simp) q hq h.symm
  · obtain ⟨j', ⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨Or.inr ⟨j', s, 0, hs.1, hs.2, by simp, rfl⟩, ?_⟩
    rintro ⟨q, hq, h⟩
    obtain ⟨rfl, rfl⟩ := hp.2.2.2.2.1 j j' q hq (s, 0) ⟨hs, by simp⟩ h
    exact hxj ⟨_, ⟨hs, rfl⟩, rfl⟩

/-- **Curves at one level.**  The centre line of a band is carried onto the component of the curves
at level zero which it meets. -/
theorem image_eq_prod {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] [T2Space F]
    {κ : X → F × ℝ} (hκ : Continuous κ) (hi : Injective κ) {γ K : Set X} (hγ : IsCompact γ)
    (hγp : IsPreconnected γ) (hK : IsCompact (K \ γ)) (hγK : γ ⊆ K) {C A : Set F} {L : Set ℝ}
    (hL : L.Finite) (hL0 : 0 ∉ L) (h : κ '' K ⊆ C ×ˢ {0} ∪ univ ×ˢ L) (h' : C ×ˢ {0} ⊆ κ '' K)
    (hAC : A ⊆ C) (hA : IsClosed A) (hAp : IsPreconnected A) (hCA : IsClosed (C \ A)) {y : X}
    (hy : y ∈ γ) (hyA : κ y ∈ A ×ˢ {0}) : κ '' γ = A ×ˢ {0} := by
  refine Subset.antisymm ?_ ?_
  · refine subset_of_isPreconnected (hγp.image _ hκ.continuousOn) (hA.prod isClosed_singleton)
      ((hCA.prod (isClosed_singleton (x := 0))).union (isClosed_univ.prod hL.isClosed)) ?_ ?_
      (mem_image_of_mem _ hy) hyA
    · rw [disjoint_left]
      rintro ⟨x, t⟩ ⟨hx, rfl : t = 0⟩ (h | h)
      exacts [h.1.2 hx, hL0 h.2]
    · rintro _ ⟨z, hz, rfl⟩
      rcases h ⟨z, hγK hz, rfl⟩ with h | h
      · exact (em ((κ z).1 ∈ A)).elim (fun hA => Or.inl ⟨hA, h.2⟩)
          fun hA => Or.inr (Or.inl ⟨⟨h.1, hA⟩, h.2⟩)
      · exact Or.inr (Or.inr h)
  · refine subset_of_isPreconnected (hAp.prod isPreconnected_singleton)
      (hγ.image hκ).isClosed (hK.image hκ).isClosed ?_ ?_ hyA (mem_image_of_mem _ hy)
    · exact (disjoint_image_iff hi).2 disjoint_sdiff_right
    · rw [← image_union, union_sdiff_cancel hγK]
      exact (prod_mono hAC Subset.rfl).trans h'

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {κ : H.toBordismB.carrier → F × ℝ}
  [IsEmpty E.surface.carrier] {p : ℕ} {A : ℂˣ}

/-- **Turnbacks at the coloured points.**  If some vector is flat with a diagram other than the
identity on the edge of a coloured point, then so is zero. -/
theorem IsFlatPresentation.isFlatVector_zero (hκ : IsFlatPresentation G o point P H κ)
    {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) {colour : Fin nE → ℕ}
    (hc : colour h.1 = point (G.ends h.1 h.2)) {D : ∀ e, Diagram (colour e) (colour e)}
    (hD : D h.1 ≠ Diagram.id _) {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))}
    {w : PointStateSpace p A P} (hw : IsFlatVector G loop H κ colour D s w) :
    IsFlatVector G loop H κ colour D s (0 : PointStateSpace p A P) := by
  obtain ⟨C, Z, l, T, K, hT, hC, hZ, hl, ⟨-, n', m', b, a, hp, hTp, hKp⟩, hK, hTl, -⟩ := hw
  rw [← bandLines_zero] at hKp
  have hκc := hκ.contMDiff.continuous
  obtain ⟨e, b₀⟩ := h
  obtain ⟨i, hci, ε, hε, hi⟩ := hκ.exists_interval_eq hh
  obtain ⟨l₀, l₀', k, k', hk, hDl, hl₀, hl₀'⟩ := exists_strands (hc.trans hci) hD b₀ hε
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hcen : ∀ k : Fin (P.colour i), cableCentre _ k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  -- the centres of the two strands
  have hy : κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre _ k))) =
      (G.endPoint colour e b₀ l₀, 0) := by rw [hi _ (hcen k), hl₀]; rfl
  have hy' : κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre _ k'))) =
      (G.endPoint colour e b₀ l₀', 0) := by rw [hi _ (hcen k'), hl₀']; rfl
  -- the levels
  have hlev : (l '' s).Finite := s.finite_toSet.image _
  have hlev0 : (0 : ℝ) ∉ l '' s := by
    rintro ⟨q, hq, h⟩
    exact (hZ q hq).1.ne' h
  have hK1 : κ '' K ⊆ C ×ˢ {0} ∪ univ ×ˢ (l '' s) := by
    rw [hK]
    refine union_subset_union_right _ (iUnion₂_subset fun q hq => ?_)
    exact prod_mono (subset_univ _) (singleton_subset_iff.2 ⟨q, hq, rfl⟩)
  have hK2 : C ×ˢ {0} ⊆ κ '' K := hK ▸ subset_union_left
  -- the band that ends in the first strand
  obtain ⟨l₁, hl₁⟩ := FurtherNotions.PointAction.exists_cable_eq P i k
  obtain ⟨j, hj⟩ := hp.2.2.2.2.2.2.2.2 l₁
  have hyj : H.toBordismB.outCollar (halfLineMk 0, P.interval i (cableCentre _ k)) ∈
      a j '' (Icc 0 1 ×ˢ {0}) := by
    have h1 : P.interval i (cableCentre _ k) = P.cable l₁ 0 := by simp [hl₁, cableStrand]
    rw [h1]
    rcases hj with hj | hj
    exacts [⟨(0, 0), by simp, hj⟩, ⟨(1, 0), by simp, hj⟩]
  obtain ⟨hγ, hKγ⟩ := isCompact_bandLines hp j
  rw [← hKp] at hKγ
  have hγK : a j '' (Icc 0 1 ×ˢ {0}) ⊆ K := hKp ▸ fun x hx => Or.inr (mem_iUnion.2 ⟨j, hx⟩)
  have hKc : IsCompact K := by
    rw [← union_sdiff_cancel hγK]
    exact hγ.union hKγ
  have hCc : IsClosed C := by
    have h1 : C = (fun x => (x, (0 : ℝ))) ⁻¹' (κ '' K) := by
      ext x
      refine ⟨fun hx => hK2 ⟨hx, rfl⟩, fun hx => ?_⟩
      exact (hK1 hx).elim (fun h => h.1) fun h => (hlev0 h.2).elim
    rw [h1]
    exact (hKc.image hκc).isClosed.preimage (by fun_prop)
  -- its arc in the strip
  have hone : (G.halfEdges (G.ends e b₀)).card = 1 := (Finset.mem_filter.1 hh).2
  obtain ⟨B, hB⟩ : ∃ B, B = connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (G.endPoint colour e b₀ l₀) := ⟨_, rfl⟩
  obtain ⟨hBc, hCB, hBend, hBend'⟩ := isClosed_sdiff_arc hC hCc hone hDl hB
  have hBC : B ⊆ C := hB ▸ (connectedComponentIn_subset _ _).trans inter_subset_left
  have hγB : κ '' (a j '' (Icc 0 1 ×ˢ {0})) = B ×ˢ {0} := by
    refine image_eq_prod hκc hκ.injective hγ ?_ hKγ hγK hlev hlev0 hK1 hK2 hBC hBc ?_ hCB hyj ?_
    · exact (isPreconnected_Icc.prod isPreconnected_singleton).image _
        ((hp.2.2.1 j).continuousOn.mono centreLine_subset)
    · exact hB ▸ isPreconnected_connectedComponentIn
    · rw [hy]
      exact ⟨(hBend.superset (Or.inl rfl)).1, rfl⟩
  obtain ⟨e', he'⟩ := exists_joinsStrands hp (k := k) (k' := k')
    (fun h => by rw [h] at hk; omega) (j := j) fun l hl => by
      rcases hl with rfl | rfl
      · exact hyj
      · rw [← hκ.injective.mem_set_image, hγB, hy']
        exact ⟨(hBend.superset (Or.inr rfl)).1, rfl⟩
  -- the arch in the collar
  have hcol : (0 : ℝ) < P.colour i := by exact_mod_cast k.pos
  obtain ⟨δ₀, hδ₀, hstrip⟩ := hκ.exists_collar_mem_strip hh hε hi
    (t₀ := 1 - 1 / (2 * P.colour i)) (sub_lt_self _ (by positivity))
  obtain ⟨δ, hδ, T', K', hT', hTK, hd, hTs, hKs, hturn⟩ := exists_turnedTangle hT hp hTp hk he' hδ₀
  set L := lowArch H.toBordismB P i k δ
  have hin : ∀ q ∈ domain, q.1 ∈ Ioo (0 : ℝ) 1 →
      κ (L q) ∈ (G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) ×ˢ {0} := fun q hq hq1 => by
    have h1 : 0 < height q := lt_of_le_of_ne (height_mem hq).1 fun h => by
      rcases (height_eq_zero_iff hq).1 h.symm with h | h
      exacts [hq1.1.ne' h, hq1.2.ne h]
    refine hstrip _ ⟨mul_pos hδ.1 h1, ?_⟩ _ (abs_le.1
      (FurtherNotions.PointAction.abs_le_of_mem_strands (pairPlace_mem hk hq)))
    exact (mul_le_of_le_one_right hδ.1.le (height_mem hq).2).trans_lt hδ.2
  have hends : ∀ t, L (0, t) = _ ∧ L (1, t) = _ := lowArch_ends H.toBordismB hk
  have hLc : ContinuousOn (fun q => (κ (L q)).1) (Icc 0 1 ×ˢ {0}) :=
    (continuous_fst.comp hκc).comp_continuousOn
      ((contMDiffOn_lowArch H.toBordismB hk hδ.1).1.continuousOn.mono centreLine_subset)
  clear_value L
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, (κ (L (0, t))).2 = 0 ∧ (κ (L (1, t))).2 = 0 := fun t ht => by
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
    rw [(hends t).1, (hends t).2, hi _ (cableStrand_mem_Icc _ ht'), hi _ (cableStrand_mem_Icc _ ht)]
    exact ⟨rfl, rfl⟩
  have hlevel : ∀ q ∈ domain, (κ (L q)).2 = 0 := fun q hq => by
    rcases eq_or_lt_of_le hq.1.1 with h | h
    · rw [← Prod.mk.eta (p := q), ← h]
      exact (hend _ hq.2).1
    rcases eq_or_lt_of_le hq.1.2 with h' | h'
    · rw [← Prod.mk.eta (p := q), h']
      exact (hend _ hq.2).2
    · exact (hin q hq ⟨h, h'⟩).2
  obtain ⟨U, hU⟩ : ∃ U, U = (fun q => (κ (L q)).1) '' (Icc 0 1 ×ˢ {0}) := ⟨_, rfl⟩
  have hUL : κ '' (L '' (Icc 0 1 ×ˢ {0})) = U ×ˢ {0} := by
    rw [hU]
    ext ⟨x, t⟩
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
      exact ⟨⟨q, hq, congrArg Prod.fst h⟩,
        (congrArg Prod.snd h).symm.trans (hlevel q (centreLine_subset hq))⟩
    · rintro ⟨⟨q, hq, h⟩, ht⟩
      exact ⟨_, ⟨q, hq, rfl⟩, Prod.ext h ((hlevel q (centreLine_subset hq)).trans ht.symm)⟩
  have hU0 : κ (L (0, 0)) = (G.endPoint colour e b₀ l₀, 0) := by
    rw [(hends 0).1, ← hy]
    simp [cableStrand]
  have hU1 : κ (L (1, 0)) = (G.endPoint colour e b₀ l₀', 0) := by
    rw [(hends 0).2, ← hy']
    simp [cableStrand]
  have hUx : ∀ x ∈ U, x ∈ ({G.endPoint colour e b₀ l₀, G.endPoint colour e b₀ l₀'} : Set F) ∨
      x ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := by
    rw [hU]
    rintro _ ⟨⟨r, t⟩, ⟨hr, rfl : t = 0⟩, rfl⟩
    rcases eq_or_lt_of_le hr.1 with rfl | h
    · exact Or.inl (Or.inl (congrArg Prod.fst hU0))
    rcases eq_or_lt_of_le hr.2 with rfl | h'
    · exact Or.inl (Or.inr (congrArg Prod.fst hU1))
    · exact Or.inr (hin _ ⟨hr, h0⟩ ⟨h, h'⟩).1
  refine ⟨(C \ B) ∪ U, Z, l, T', K', hT', ?_, hZ, hl, hT'.isRelFramingOf hTK, ?_, ?_,
    PointStateSpace.mk_eq_zero_of_hasTurnback hturn⟩
  · refine isTangleState_replace hC (endPoint_mem hC e b₀ l₀) hB hBc hCB ?_ ?_ ?_ ?_ ?_
    · exact hU ▸ ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn hLc).isClosed
    · exact hU ▸ (isPreconnected_Icc.prod isPreconnected_singleton).image _ hLc
    · intro x hx
      rcases hUx x hx with (rfl | rfl) | h
      · exact G.endPoint_mem_strip colour e b₀ l₀
      · exact G.endPoint_mem_strip colour e b₀ l₀'
      · exact image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h
    · rw [disjoint_left]
      intro x hx hxC
      obtain ⟨q, hq, hqx⟩ := hU.subset hx
      have h1 : κ (L q) = (x, 0) := Prod.ext hqx (hlevel q (centreLine_subset hq))
      have h2 : L q ∈ K := hκ.injective.mem_set_image.1 (h1 ▸ hK2 ⟨hxC.1, rfl⟩)
      have h3 : L q ∈ a j '' (Icc 0 1 ×ˢ {0}) := by
        by_contra h3
        have h4 := bandLines_sdiff_subset hp j ⟨hKp ▸ h2, h3⟩
        rw [← hTp] at h4
        exact disjoint_left.1 hd ⟨q, centreLine_subset hq, rfl⟩ h4
      have h4 := mem_image_of_mem κ h3
      rw [hγB, h1] at h4
      exact hxC.2 h4.1
    · intro b'
      ext x
      constructor
      · rintro ⟨hx, t, ht, rfl⟩
        refine ⟨?_, t, ht, rfl⟩
        rcases hUx _ hx with h | ⟨q, hq, h⟩
        · exact (hBend.superset h).1
        · obtain ⟨-, rfl⟩ := G.strip_injective _ _ q
            ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩ _
              ⟨by cases b' <;> simp, ht⟩ h
          have h1 := hq.1
          cases b' <;> simp at h1
      · rintro ⟨hx, hxe⟩
        refine ⟨?_, hxe⟩
        rcases Bool.eq_or_eq_not b' b₀ with rfl | rfl
        · rcases hBend.subset ⟨hx, hxe⟩ with rfl | rfl
          · exact hU ▸ ⟨(0, 0), by simp, congrArg Prod.fst hU0⟩
          · exact hU ▸ ⟨(1, 0), by simp, congrArg Prod.fst hU1⟩
        · exact (hBend'.subset ⟨hx, hxe⟩).elim
  · have hR : Disjoint (⋃ q ∈ s, Z q ×ˢ {l q}) (B ×ˢ {(0 : ℝ)}) := by
      rw [disjoint_left]
      rintro ⟨x, t⟩ hx ⟨-, rfl : t = 0⟩
      obtain ⟨q, hq, -, h⟩ := mem_iUnion₂.1 hx
      exact (hZ q hq).1.ne h
    rw [hKs, image_union, ← hKp, image_sdiff hκ.injective, hK, hγB, hUL, union_sdiff_distrib,
      hR.sdiff_eq_left, prod_sdiff_prod, sdiff_self, union_prod, union_right_comm]
    simp
  · rintro _ ⟨x, hx, rfl⟩
    rcases hTs hx with hx | ⟨q, hq, rfl⟩
    · exact hTl ⟨x, hx, rfl⟩
    · exact ⟨mem_univ _, Or.inl (hlevel q hq)⟩

end FurtherTheorems.GraphLikeBasis
