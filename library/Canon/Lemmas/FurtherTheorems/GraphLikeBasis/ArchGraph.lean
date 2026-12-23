/-
A banded graph with an edge round a new hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchModel
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimChart
import Canon.Skein.StripGraph

/-!
# A banded graph with an edge round a new hole

A banded graph with a single univalent vertex, which ends there at the rim of its surface, is
continued beyond the rim: the vertex gets a loop round a point outside.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsArchSite`: the chart at the rim in which this is done.
* `FurtherTheorems.GraphLikeBasis.archGraph`: the new graph.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- The banded graph `G` has a single univalent vertex, that at the end `h` of an edge; without the
disc of this vertex it lies in the part `ρ ≥ 0` of the surface and meets the rim in the end `h`
only, which is the segment `|x - 3| ≤ 3/2` of the rim in the chart `X`. -/
structure IsArchSite (G : Skein.StripGraph F nV nE) (h : Fin nE × Bool) (ρ : F → ℝ)
    (X : ℝ × ℝ → F) : Prop where
  isRimChart : IsRimChart ρ X
  card_eq_one_iff : ∀ v, (G.halfEdges v).card = 1 ↔ v = G.ends h.1 h.2
  nonneg : ∀ x ∈ G.pointSurface, 0 ≤ ρ x
  end_eq : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    X (3 + 3 / 2 * t, 4) = G.strip h.1 (if h.2 then 1 else 0, ε * t)
  le_of_mem : ∀ x, X (x, 4) ∈ G.pointSurface → |x - 3| ≤ 3 / 2

/-- The number of ends at a vertex after a loop is added at the vertex `u`. -/
theorem card_filter_snoc (ends : Fin nE → Bool → Fin nV) (u v : Fin nV) :
    (Finset.univ.filter fun h : Fin (nE + 1) × Bool =>
      Fin.snoc (α := fun _ => Bool → Fin nV) ends (fun _ => u) h.1 h.2 = v).card =
      (Finset.univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card +
        if u = v then 2 else 0 := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  split_ifs <;> simp

theorem IsRimChart.isOpenEmbedding (hX : IsRimChart ρ X) : Topology.IsOpenEmbedding X :=
  .of_continuous_injective_isOpenMap hX.isLocalDiffeomorph.contMDiff.continuous hX.injective
    hX.isLocalDiffeomorph.isOpenMap

namespace IsArchSite

variable (hs : IsArchSite G h ρ X)
include hs

theorem halfEdges_eq : G.halfEdges (G.ends h.1 h.2) = {h} := by
  obtain ⟨h', hh⟩ := Finset.card_eq_one.1 ((hs.card_eq_one_iff _).2 rfl)
  have h1 : h ∈ G.halfEdges (G.ends h.1 h.2) := by simp [Skein.StripGraph.halfEdges]
  rw [hh, Finset.mem_singleton] at h1
  rw [hh, h1]

theorem eq_of_ends_eq {e : Fin nE} {b : Bool} (he : G.ends e b = G.ends h.1 h.2) : (e, b) = h := by
  have h1 : (e, b) ∈ G.halfEdges (G.ends h.1 h.2) := by simpa [Skein.StripGraph.halfEdges] using he
  rwa [hs.halfEdges_eq, Finset.mem_singleton] at h1

theorem disc_subset {v : Fin nV} (hv : v ≠ G.ends h.1 h.2) : G.disc v ⊆ G.pointSurface :=
  fun _ hx => Or.inl (mem_iUnion₂.2 ⟨v, fun h' => hv ((hs.card_eq_one_iff v).1 h'), hx⟩)

omit hs in
theorem strip_mem {e : Fin nE} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    G.strip e q ∈ G.pointSurface :=
  Or.inr (mem_iUnion.2 ⟨e, q, hq, rfl⟩)

omit hs in
theorem end_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ((if b then 1 else 0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨by cases b <;> simp, ht⟩

/-- The graph meets the lower half of the chart in the end of the edge. -/
theorem exists_eq_strip {p : ℝ × ℝ} (hp : p.2 ≤ 4) (hX : X p ∈ G.pointSurface) :
    ∃ t ∈ Icc (-1 : ℝ) 1, X p = G.strip h.1 (if h.2 then 1 else 0, t) := by
  obtain ⟨x, y⟩ := p
  obtain rfl : y = 4 := le_antisymm hp (hs.isRimChart.nonneg_iff.1 (hs.nonneg _ hX))
  have h1 := abs_le.1 (hs.le_of_mem x hX)
  obtain ⟨ε, hε, hε'⟩ := hs.end_eq
  have h2 : (x - 3) * (2 / 3) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨ε * ((x - 3) * (2 / 3)), ?_, ?_⟩
  · rcases hε with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · rw [← hε' _ h2]
    congr 2
    ring

/-- The segment of the rim lies in the graph. -/
theorem mem_of_abs_le {x : ℝ} (hx : |x - 3| ≤ 3 / 2) : X (x, 4) ∈ G.pointSurface := by
  obtain ⟨ε, hε, hε'⟩ := hs.end_eq
  have h1 := abs_le.1 hx
  have h2 : (x - 3) * (2 / 3) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h3 := hε' _ h2
  rw [show 3 + 3 / 2 * ((x - 3) * (2 / 3)) = x by ring] at h3
  rw [h3]
  refine strip_mem (end_mem h.2 ?_)
  rcases hε with rfl | rfl
  · rwa [one_mul]
  · exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- The end of the edge lies on the rim. -/
theorem exists_strip_eq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ x, |x - 3| ≤ 3 / 2 ∧ G.strip h.1 (if h.2 then 1 else 0, t) = X (x, 4) := by
  obtain ⟨ε, hε, hε'⟩ := hs.end_eq
  have h2 : ε * t ∈ Icc (-1 : ℝ) 1 := by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨3 + 3 / 2 * (ε * t), ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_le]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · rw [hε' _ h2, ← mul_assoc, mul_self_eq_one_iff.2 hε, one_mul]

/-- The new strip lies outside the old graph. -/
theorem archStrip_notMem {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    X (archStrip q) ∉ G.pointSurface := fun hX => by
  have h1 : 4 ≤ (archStrip q).2 := hs.isRimChart.nonneg_iff.1 (hs.nonneg _ hX)
  linarith [archStrip_snd_nonpos hq]

theorem archStrip_ne {e : Fin nE} {q q' : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : X (archStrip q) ≠ G.strip e q' := fun he =>
  hs.archStrip_notMem hq (he ▸ strip_mem hq')

end IsArchSite

open Classical in
/-- The graph with a loop round a new hole at the univalent vertex. -/
def archGraph (hs : IsArchSite G h ρ X) : Skein.StripGraph F nV (nE + 1) where
  ends := Fin.snoc (α := fun _ => Bool → Fin nV) G.ends fun _ => G.ends h.1 h.2
  disc := update G.disc (G.ends h.1 h.2) (X '' archDisc)
  strip := Fin.snoc (α := fun _ => ℝ × ℝ → F) G.strip (X ∘ archStrip)
  valence_le v := by
    rw [card_filter_snoc]
    split_ifs with hv
    · have := (hs.card_eq_one_iff v).2 hv.symm
      rw [Skein.StripGraph.halfEdges] at this
      omega
    · exact G.valence_le v
  disc_homeomorph v := by
    by_cases hv : v = G.ends h.1 h.2
    · subst hv
      rw [update_self]
      obtain ⟨e⟩ := nonempty_archDisc_homeomorph
      exact ⟨(hs.isRimChart.isOpenEmbedding.isEmbedding.homeomorphImage _).symm.trans e⟩
    · rw [update_of_ne hv]
      exact G.disc_homeomorph v
  disjoint_disc v w hvw := by
    have key : ∀ w ≠ G.ends h.1 h.2, Disjoint (X '' archDisc) (G.disc w) := fun w hw =>
      disjoint_left.2 <| by
        rintro _ ⟨p, hp, rfl⟩ hX
        obtain ⟨t, ht, hpt⟩ := hs.exists_eq_strip hp.1.2 (hs.disc_subset hw hX)
        obtain ⟨b, hb, s, hs', he⟩ := (G.strip_inter_disc h.1 w).subset
          ⟨⟨_, IsArchSite.end_mem h.2 ht, hpt.symm⟩, hX⟩
        have h1 := (G.strip_injective h.1 h.1 _ (IsArchSite.end_mem b hs') _
          (IsArchSite.end_mem h.2 ht) (he.trans hpt)).2
        have h2 : b = h.2 := by
          have := congrArg Prod.fst h1
          cases b <;> cases h.2 <;> simp_all
        exact hw (by rw [← hb, h2])
    by_cases hv : v = G.ends h.1 h.2
    · subst hv
      rw [update_self, update_of_ne hvw.symm]
      exact key w hvw.symm
    · by_cases hw : w = G.ends h.1 h.2
      · subst hw
        rw [update_self, update_of_ne hv]
        exact (key v hv).symm
      · rw [update_of_ne hv, update_of_ne hw]
        exact G.disjoint_disc v w hvw
  contMDiffOn_strip e := by
    induction e using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact (hs.isRimChart.isLocalDiffeomorph.contMDiff.comp
        contDiff_archStrip.contMDiff).contMDiffOn
    | cast e =>
      rw [Fin.snoc_castSucc]
      exact G.contMDiffOn_strip e
  mfderivWithin_strip_injective e q hq := by
    induction e using Fin.lastCases with
    | last =>
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
        ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
      have hd := hs.isRimChart.isLocalDiffeomorph (archStrip q)
      have ha : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) archStrip q :=
        (contDiff_archStrip.contMDiff (n := ∞)).mdifferentiable (by simp) q
      rw [Fin.snoc_last, mfderivWithin_eq_mfderiv hu ((hd.mdifferentiableAt (by simp)).comp q ha),
        mfderiv_comp q (hd.mdifferentiableAt (by simp)) ha, mfderiv_eq_fderiv]
      exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (injective_fderiv_archStrip hq.2)
    | cast e =>
      rw [Fin.snoc_castSucc]
      exact G.mfderivWithin_strip_injective e q hq
  strip_injective e e' q hq q' hq' hqq := by
    induction e using Fin.lastCases with
    | last =>
      induction e' using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hqq
        exact ⟨rfl, injOn_archStrip hq hq' (hs.isRimChart.injective hqq)⟩
      | cast e' =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hqq
        exact (hs.archStrip_ne hq hq' hqq).elim
    | cast e =>
      induction e' using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hqq
        exact (hs.archStrip_ne hq' hq hqq.symm).elim
      | cast e' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hqq
        exact (G.strip_injective e e' q hq q' hq' hqq).imp_left (congrArg _)
  strip_inter_disc e v := by
    by_cases hv : v = G.ends h.1 h.2
    · subst hv
      rw [update_self]
      induction e using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_last]
        ext x
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, p, hp, hpq⟩
          rw [hs.isRimChart.injective hpq] at hp
          obtain ⟨b, hb⟩ := (archStrip_mem_archDisc_iff hq).1 hp
          exact ⟨b, rfl, q.2, hq.2, by rw [← hb]⟩
        · rintro ⟨b, -, s, hs', rfl⟩
          have hq := IsArchSite.end_mem b hs'
          exact ⟨mem_image_of_mem _ hq, mem_image_of_mem X ((archStrip_mem_archDisc_iff hq).2
            ⟨b, rfl⟩)⟩
      | cast e =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        ext x
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, p, hp, hpq⟩
          obtain ⟨t, ht, hpt⟩ := hs.exists_eq_strip hp.1.2 (hpq ▸ IsArchSite.strip_mem hq)
          obtain ⟨rfl, rfl⟩ := G.strip_injective e h.1 q hq _ (IsArchSite.end_mem h.2 ht)
            (hpq.symm.trans hpt)
          exact ⟨h.2, rfl, t, ht, rfl⟩
        · rintro ⟨b, hb, s, hs', rfl⟩
          obtain rfl := hs.eq_of_ends_eq hb
          refine ⟨mem_image_of_mem _ (IsArchSite.end_mem b hs'), ?_⟩
          obtain ⟨x, hx, he⟩ := hs.exists_strip_eq hs'
          exact ⟨(x, 4), ⟨by simp, by show |x - 3| ≤ 11 / 8 + 4 / 32; linarith,
            by show 25 / 16 ≤ (x - 3) ^ 2 + 4 ^ 2; nlinarith [sq_nonneg (x - 3)]⟩, he.symm⟩
    · rw [update_of_ne hv]
      induction e using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_last]
        ext x
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, hx⟩
          exact (hs.archStrip_notMem hq (hs.disc_subset hv hx)).elim
        · rintro ⟨b, hb, -⟩
          exact (hv hb.symm).elim
      | cast e =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact G.strip_inter_disc e v

section

variable (hs : IsArchSite G h ρ X)

@[simp]
theorem archGraph_ends_last (b : Bool) :
    (archGraph hs).ends (Fin.last nE) b = G.ends h.1 h.2 :=
  congrFun (Fin.snoc_last (α := fun _ => Bool → Fin nV) _ _) b

@[simp]
theorem archGraph_ends_castSucc (e : Fin nE) : (archGraph hs).ends e.castSucc = G.ends e :=
  Fin.snoc_castSucc (α := fun _ => Bool → Fin nV) ..

@[simp]
theorem archGraph_strip_last : (archGraph hs).strip (Fin.last nE) = X ∘ archStrip :=
  Fin.snoc_last (α := fun _ => ℝ × ℝ → F) ..

@[simp]
theorem archGraph_strip_castSucc (e : Fin nE) : (archGraph hs).strip e.castSucc = G.strip e :=
  Fin.snoc_castSucc (α := fun _ => ℝ × ℝ → F) ..

@[simp]
theorem archGraph_disc_self : (archGraph hs).disc (G.ends h.1 h.2) = X '' archDisc :=
  update_self ..

theorem archGraph_disc_of_ne {v : Fin nV} (hv : v ≠ G.ends h.1 h.2) :
    (archGraph hs).disc v = G.disc v :=
  update_of_ne hv ..

end

/-- The graph is the old one without the disc of the univalent vertex, with the disc and the strip
of the chart. -/
theorem support_archGraph (hs : IsArchSite G h ρ X) : (archGraph hs).support =
    G.pointSurface ∪ X '' (archDisc ∪ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      by_cases hu : v = G.ends h.1 h.2
      · subst hu
        rw [archGraph_disc_self] at hv
        exact Or.inr (image_mono subset_union_left hv)
      · rw [archGraph_disc_of_ne hs hu] at hv
        exact Or.inl (hs.disc_subset hu hv)
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hx
      induction e using Fin.lastCases with
      | last =>
        rw [archGraph_strip_last]
        exact Or.inr (mem_image_of_mem X (Or.inr (mem_image_of_mem _ hq)))
      | cast e =>
        rw [archGraph_strip_castSucc]
        exact Or.inl (IsArchSite.strip_mem hq)
  · rintro ((hx | hx) | ⟨p, hp | ⟨q, hq, rfl⟩, rfl⟩)
    · obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
      refine Or.inl (mem_iUnion.2 ⟨v, ?_⟩)
      rwa [archGraph_disc_of_ne hs fun hu => hv ((hs.card_eq_one_iff v).2 hu)]
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨e.castSucc, q, hq, by rw [archGraph_strip_castSucc]⟩)
    · exact Or.inl (mem_iUnion.2 ⟨G.ends h.1 h.2, by
        rw [archGraph_disc_self]
        exact mem_image_of_mem X hp⟩)
    · exact Or.inr (mem_iUnion.2 ⟨Fin.last nE, q, hq, by rw [archGraph_strip_last]; rfl⟩)

/-- The new hole lies off the graph. -/
theorem support_archGraph_subset [T1Space F] (hs : IsArchSite G h ρ X) :
    (archGraph hs).support ⊆ punctured (X (3, 0)) := by
  rw [support_archGraph]
  rintro x (hx | ⟨p, hp, rfl⟩) hq
  · rw [show x = X (3, 0) from hq] at hx
    have h1 : (4 : ℝ) ≤ 0 := hs.isRimChart.nonneg_iff.1 (hs.nonneg _ hx)
    norm_num at h1
  · rw [hs.isRimChart.injective (show X p = X (3, 0) from hq)] at hp
    have h1 : ((3 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | (p.1 - 3) ^ 2 + p.2 ^ 2 = 25 / 16} :=
      archDisc_inter ▸ ⟨hp, by norm_num [holeDisc]⟩
    norm_num at h1

end FurtherTheorems.GraphLikeBasis
