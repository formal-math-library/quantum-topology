/-
The curves round a new hole, continued in the edge at the rim.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchCut
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchDiscPairs

/-!
# Curves round a hole, continued in the edge at the rim

The curves above the hole are continued in the edge at the rim up to its other end.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.joinsEnds_upper`: the pairs of a picture of curves.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.joinsEnds_archDisc`,
  `FurtherTheorems.GraphLikeBasis.IsArchSite.joinsEnds_archDisc_ring`: the pairs of a state of the new
  graph, and those of a ring in its loop.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

section

variable {n c : ℕ} {δ₀ : Fin n ⊕ Bool × Fin c → Fin n ⊕ Bool × Fin c}
  {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {M : Set (ℝ × ℝ)}
  (hM : IsArchPicture δ₀ δ₁ r M)
include hM

/-- Different gates are different points. -/
theorem IsArchPicture.archGate_injective : Injective (archGate r) := by
  have h1 := fun b i => (hM.mem_Icc b i).1
  rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij <;> have h2 := congrArg Prod.fst hij <;>
    simp only [archGate, if_true, if_false, Bool.false_eq_true] at h2
  · rw [hM.injective false (add_left_cancel h2)]
  · linarith [h1 false i, h1 true j]
  · linarith [h1 true i, h1 false j]
  · rw [hM.injective true (sub_right_injective h2)]

/-- Different ends of the upper cell are different points. -/
theorem IsArchPicture.archUpperEnd_injective : Injective (archUpperEnd (n := n) r) := by
  have h1 : ∀ q, (archGate r q).2 = 1 := fun q => rfl
  rintro (k | q) (k' | q') hkq
  · have h2 := congrArg Prod.fst hkq
    simp only [archUpperEnd, Sum.elim_inl, add_right_inj] at h2
    rw [(Skein.strictMono_cableCentre n).injective (mul_left_cancel₀ (by norm_num) h2)]
  · have h2 : (4 : ℝ) = 1 := congrArg Prod.snd hkq
    norm_num at h2
  · have h2 : (1 : ℝ) = 4 := congrArg Prod.snd hkq
    norm_num at h2
  · rw [hM.archGate_injective hkq]

end

namespace IsArchSite

variable (hs : IsArchSite G h ρ X) {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F} {c : ℕ}
  {δ₀ : Fin (colour h.1) ⊕ Bool × Fin c → Fin (colour h.1) ⊕ Bool × Fin c}
  {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {M : Set (ℝ × ℝ)}
include hs

/-- **The picture, continued in the edge at the rim**, joins the other end of the edge and the
gates. -/
theorem joinsEnds_upper (hC : G.IsTangleState colour D C) (hCc : IsCompact C)
    (hD : D h.1 = TemperleyLiebB.Diagram.id _) (hM : IsArchPicture δ₀ δ₁ r M)
    {τ : Equiv.Perm (Fin (colour h.1))}
    (hτ : ∀ k, X (3 + 3 / 2 * Skein.cableCentre _ k, 4) = G.endPoint colour h.1 h.2 (τ k)) :
    JoinsEnds ((C ∪ X '' M) ∩ (G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ X '' archUpper))
      (Sum.elim (fun k => G.endPoint colour h.1 (!h.2) (τ k)) fun q => X (archGate r q)) δ₀ := by
  have hX := hs.isRimChart.isOpenEmbedding.isEmbedding
  have hstrip : IsCompact (G.strip h.1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.contMDiffOn_strip h.1).continuousOn
  have hup : ∀ p ∈ M, X p ∈ G.pointSurface → p ∈ archUpper := fun p hp hpX =>
    (hM.subset hp).resolve_right fun h1 => hs.notMem_pointSurface
      (by linarith [h1.2.2, (archStep_mem p.1).2]) hpX
  have hset : (C ∪ X '' M) ∩ (G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ X '' archUpper) =
      X '' (M ∩ archUpper) ∪ C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    ext x
    constructor
    · rintro ⟨h1 | ⟨p, hp, rfl⟩, h2 | ⟨q, hq, hqp⟩⟩
      · exact Or.inr ⟨h1, h2⟩
      · obtain ⟨t, ht, hqt⟩ := hs.exists_eq_strip hq.2.2 (hqp ▸ hC.1 h1)
        exact Or.inr ⟨h1, _, IsArchSite.end_mem h.2 ht, hqt.symm.trans hqp⟩
      · refine Or.inl ⟨p, ⟨hp, hup p hp ?_⟩, rfl⟩
        exact Or.inr (mem_iUnion.2 ⟨h.1, h2⟩)
      · exact Or.inl ⟨p, ⟨hp, hX.injective hqp ▸ hq⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr ⟨p, hp.1, rfl⟩, Or.inr ⟨p, hp.2, rfl⟩⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
  rw [hset]
  have hend : ∀ b k, G.endPoint colour h.1 b k ∈ C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun b k => ⟨endPoint_mem hC _ _ _, G.endPoint_mem_strip colour h.1 b k⟩
  let m : Fin (colour h.1) ⊕ Bool × Fin c → F := X ∘ archUpperEnd r
  let w : Fin (colour h.1) ⊕ Bool × Fin c → F :=
    Sum.elim (fun k => G.endPoint colour h.1 (!h.2) (τ k)) fun q => X (archGate r q)
  have htop : ∀ k, m (Sum.inl k) = G.endPoint colour h.1 h.2 (τ k) := hτ
  have hgate : ∀ q, X (archGate r q) ∉ G.pointSurface := fun q =>
    hs.notMem_pointSurface (show (1 : ℝ) < 4 by norm_num)
  refine (hM.upper.image hX).union
    ((isCompact_archUpper.inter_left hM.isClosed).image hX.continuous).isClosed
    (hCc.inter hstrip).isClosed (hX.injective.comp hM.archUpperEnd_injective) ?_ ?_ ?_ ?_ ?_
  · rintro (k | q)
    · have h1 := Skein.cableCentre_mem_Ioo k
      refine mem_image_of_mem X ⟨(hM.rim.symm.subset ⟨k, rfl⟩).1, ?_, ?_, le_rfl⟩
      · show |3 + 3 / 2 * Skein.cableCentre _ k - 3| ≤ 3 / 2
        exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · show (1 + archStep _) / 2 ≤ 4
        linarith [(archStep_mem (archUpperEnd (c := c) r (.inl k)).1).2]
    · exact mem_image_of_mem X (hM.gate.symm.subset ⟨q, rfl⟩).1
  · intro x hx
    obtain ⟨a, ha⟩ := hC.2.2.1 h.1 x hx
    rw [hD] at ha
    have h1 : ∀ y ∈ C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1),
        y ∈ range m ∪ range w ↔ y ∈ range (G.diagramPoint colour h.1) := by
      have h2 : ∀ b k, G.endPoint colour h.1 b k ∈ range (G.diagramPoint colour h.1) := by
        rintro (_ | _) k
        exacts [⟨.inl k, rfl⟩, ⟨.inr k, rfl⟩]
      have h3 : ∀ b k, G.endPoint colour h.1 b k ∈ range m ∪ range w := fun b k => by
        by_cases hb : b = h.2
        · exact Or.inl ⟨.inl (τ.symm k), by rw [htop, τ.apply_symm_apply, hb]⟩
        · refine Or.inr ⟨.inl (τ.symm k), ?_⟩
          show G.endPoint colour h.1 (!h.2) (τ _) = _
          rw [τ.apply_symm_apply, Bool.eq_not_of_ne hb]
      rintro y ⟨hy, -⟩
      constructor
      · rintro (⟨k | q, rfl⟩ | ⟨k | q, rfl⟩)
        · exact htop k ▸ h2 _ _
        · exact (hgate q (hC.1 hy)).elim
        · exact h2 _ _
        · exact (hgate q (hC.1 hy)).elim
      · rintro ⟨k | k, rfl⟩
        exacts [h3 false k, h3 true k]
    have h2 : connectedComponentIn (C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
        (range m ∪ range w) =
        connectedComponentIn (C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1)) x ∩
          range (G.diagramPoint colour h.1) := by
      ext y
      exact and_congr_right fun hy => h1 y (connectedComponentIn_subset _ _ hy)
    refine ⟨.inl (τ.symm (Sum.elim id id a)), ?_, h2.trans (ha.trans ?_)⟩
    · show m _ ∈ _
      rw [htop]
      exact hend _ _
    · show ({_, G.diagramPoint colour h.1 (Sum.swap a)} : Set F) =
        {m _, G.endPoint colour h.1 (!h.2) (τ _)}
      rw [htop, τ.apply_symm_apply]
      rcases a with k | k <;> cases h.2
      · rfl
      · exact pair_comm _ _
      · exact pair_comm _ _
      · rfl
  · rintro (k | q) h1
    · have h2 : m (.inl k) ∈ C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
        (htop k).symm ▸ hend h.2 (τ k)
      exact (h1 h2).elim
    · rfl
  · rintro (k | q) h1
    · rintro ⟨p, hp, hpk⟩
      have h2 : X p = G.endPoint colour h.1 (!h.2) (τ k) := hpk
      obtain ⟨t, ht, h3⟩ := hs.exists_eq_strip hp.2.2.2 (h2 ▸ hC.1 (hend _ _).1)
      have h4 := (G.strip_injective h.1 h.1 _ (IsArchSite.end_mem (!h.2)
        (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo (τ k)))) _ (IsArchSite.end_mem h.2 ht)
          (h2.symm.trans h3)).2
      have h5 : (if !h.2 then (1 : ℝ) else 0) = if h.2 then 1 else 0 := congrArg Prod.fst h4
      cases hb : h.2 <;> simp [hb] at h5
    · exact (hgate q (hC.1 h1.1)).elim
  · rintro _ ⟨⟨p, hp, rfl⟩, h1⟩
    have h2 : p.2 = 4 := le_antisymm hp.2.2.2 (not_lt.1 fun h3 =>
      hs.notMem_pointSurface h3 (hC.1 h1.1))
    obtain ⟨k, rfl⟩ := hM.rim.subset ⟨hp.1, h2⟩
    exact ⟨.inl k, rfl⟩

end IsArchSite

/-- The ends of the edge at the rim, in the order of the chart: first the ends away from the rim,
then those at the rim. -/
def turnEnds {n : ℕ} (b : Bool) (τ : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n :=
  (τ.sumCongr τ).trans (if b then .refl _ else .sumComm _ _)

namespace IsArchSite

variable (hs : IsArchSite G h ρ X) {colour : Fin (nE + 1) → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
include hs

/-- **A state of the new graph, in the edge at the rim and the disc at its end**, joins the other
end of this edge and the ends of the loop as it joins the two ends of the edge. -/
theorem joinsEnds_archDisc (hC : (archGraph hs).IsTangleState colour D C) (hCc : IsCompact C)
    (hn : colour h.1.castSucc = colour (Fin.last nE) + colour (Fin.last nE))
    {τ : Equiv.Perm (Fin (colour h.1.castSucc))}
    (hτ : ∀ k, X (3 + 3 / 2 * Skein.cableCentre _ k, 4) =
      G.endPoint (fun e => colour e.castSucc) h.1 h.2 (τ k))
    {δ : Fin (colour h.1.castSucc) ⊕ Fin (colour h.1.castSucc) →
      Fin (colour h.1.castSucc) ⊕ Fin (colour h.1.castSucc)}
    (hδ : ∀ a, (D h.1.castSucc).1 (turnEnds h.2 τ a) = turnEnds h.2 τ (δ a)) :
    JoinsEnds (C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ C ∩ X '' archDisc)
      (Sum.elim (fun k => G.endPoint (fun e => colour e.castSucc) h.1 (!h.2) (τ k)) fun q =>
        (archGraph hs).endPoint colour (Fin.last nE) q.1 q.2) (archPairing hn δ) := by
  have hstrip : IsCompact (G.strip h.1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.contMDiffOn_strip h.1).continuousOn
  have hdisc : IsCompact (X '' archDisc) :=
    isCompact_archDisc.image hs.isRimChart.isOpenEmbedding.continuous
  set G' := archGraph hs with hG'
  have hl := hs.isLoopAdded_archGraph
  let m : Fin (colour h.1.castSucc) ⊕ Fin (colour h.1.castSucc) → F :=
    G'.diagramPoint colour h.1.castSucc ∘ turnEnds h.2 τ
  let w : Fin (colour h.1.castSucc) ⊕ Fin (colour h.1.castSucc) → F :=
    Sum.elim (fun k => G.endPoint (fun e => colour e.castSucc) h.1 (!h.2) (τ k)) fun k =>
      G'.endPoint colour (Fin.last nE) (archSide hn k).1 (archSide hn k).2
  have hml : ∀ k, m (.inl k) = G'.endPoint colour h.1.castSucc (!h.2) (τ k) := fun k => by
    show G'.diagramPoint _ _ (turnEnds h.2 τ _) = _
    cases h.2 <;> rfl
  have hmr : ∀ k, m (.inr k) = G'.endPoint colour h.1.castSucc h.2 (τ k) := fun k => by
    show G'.diagramPoint _ _ (turnEnds h.2 τ _) = _
    cases h.2 <;> rfl
  have hwl : ∀ k, w (.inl k) = m (.inl k) := fun k => by
    rw [hml, hs.endPoint_castSucc]
    rfl
  have htop : ∀ k, X (3 + 3 / 2 * Skein.cableCentre _ k, 4) = m (.inr k) := fun k => by
    rw [hmr, hs.endPoint_castSucc, hτ]
  have hdisc' : G'.disc (G.ends h.1 h.2) = X '' archDisc := archGraph_disc_self hs
  have hend : ∀ e b k, G'.endPoint colour e b k ∈ C := endPoint_mem hC
  have hmarks : range m ∪ range w ⊆ marks G' colour := by
    have hm : range m ⊆ marks G' colour := by
      rintro _ ⟨k | k, rfl⟩
      exacts [⟨_, _, _, hml k⟩, ⟨_, _, _, hmr k⟩]
    refine union_subset hm ?_
    rintro _ ⟨k | k, rfl⟩
    exacts [hwl k ▸ hm ⟨_, rfl⟩, ⟨_, _, _, rfl⟩]
  have hcase : ∀ a ∈ G'.halfEdges (G.ends h.1 h.2), ∀ k, ∃ j,
      G'.endPoint colour a.1 a.2 k = m (.inr j) ∨ G'.endPoint colour a.1 a.2 k = w (.inr j) := by
    have h1 : ∀ b k, ∃ j, G'.endPoint colour (Fin.last nE) b k = w (.inr j) := fun b k =>
      ⟨(archSide hn).symm (b, k), by
        show _ = G'.endPoint colour (Fin.last nE) (archSide hn _).1 (archSide hn _).2
        rw [Equiv.apply_symm_apply]⟩
    intro a ha k
    rw [hl.halfEdges_self, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨τ.symm k, Or.inl ((congrArg (G'.endPoint colour h.1.castSucc h.2)
        (τ.apply_symm_apply k)).symm.trans (hmr _).symm)⟩
    · exact (h1 _ k).imp fun _ => Or.inr
    · exact (h1 _ k).imp fun _ => Or.inr
  have hmem : ∀ y ∈ X '' archDisc,
      y ∈ range m ∪ range w ↔ y ∈ G'.vertexPoints colour (G.ends h.1 h.2) := fun y hy => by
    refine ⟨fun h1 => mem_cellMarks (hmarks h1) (c := .inl _) (hdisc'.superset hy), ?_⟩
    rintro ⟨a, ha, k, rfl⟩
    obtain ⟨j, hj | hj⟩ := hcase a ha k
    exacts [Or.inl ⟨_, hj.symm⟩, Or.inr ⟨_, hj.symm⟩]
  have hfar : ∀ k, m (.inl k) ∉ X '' archDisc := fun k hk => by
    obtain ⟨a, ha, k', hk'⟩ := (hmem _ hk).1 (Or.inl ⟨_, rfl⟩)
    rw [hml, G'.endPoint_eq_iff] at hk'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk'.1
    have h3 := (Finset.mem_filter.1 ha).2
    rw [show a.1 = _ from h1, show a.2 = _ from h2, hl.ends_castSucc] at h3
    simpa using congrArg Prod.snd (hs.eq_of_ends_eq h3)
  have hcomp : ∀ j, connectedComponentIn (C ∩ X '' archDisc) (m (.inr j)) ∩
      G'.vertexPoints colour (G.ends h.1 h.2) = {m (.inr j), w (.inr j)} := fun j => by
    have h1 := hs.component_inter_vertexPoints hn hC hCc j
    rwa [htop] at h1
  have hself : ∀ j, m (.inr j) ∈ connectedComponentIn (C ∩ X '' archDisc) (m (.inr j)) ∧
      w (.inr j) ∈ connectedComponentIn (C ∩ X '' archDisc) (m (.inr j)) := fun j =>
    ⟨((hcomp j).superset (mem_insert _ _)).1, ((hcomp j).superset (mem_insert_of_mem _ rfl)).1⟩
  refine joinsEnds_archPairing hn (JoinsEnds.union (m := m) (w := w) ?_ (hCc.inter hstrip).isClosed
    (hCc.inter hdisc).isClosed ((G'.diagramPoint_injective _ _).comp (turnEnds h.2 τ).injective)
    ?_ ?_ ?_ ?_ ?_)
  · have h1 : JoinsEnds (C ∩ G'.strip h.1.castSucc '' (Icc 0 1 ×ˢ Icc (-1) 1))
        (G'.diagramPoint colour h.1.castSucc) (D h.1.castSucc).1 := hC.2.2.1 h.1.castSucc
    rw [hG', archGraph_strip_castSucc] at h1
    exact h1.comp_equiv _ hδ
  · have h1 : ∀ b k, G'.endPoint colour h.1.castSucc b k ∈
        C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun b k => by
      refine ⟨hend _ _ _, ?_⟩
      rw [hs.endPoint_castSucc]
      exact G.endPoint_mem_strip _ _ _ _
    rintro (k | k)
    exacts [hml k ▸ h1 _ _, hmr k ▸ h1 _ _]
  · intro x hx
    have h1 := hC.2.2.2 (G.ends h.1 h.2) (hl.card_halfEdges_ne_one _)
    rw [hdisc'] at h1
    obtain ⟨a, ha, b, -, -, k, k', hk⟩ := h1 x hx
    have h2 := (hk.superset (mem_insert _ _)).1
    have h3 : ∃ j, m (.inr j) ∈ connectedComponentIn (C ∩ X '' archDisc) x := by
      obtain ⟨j, hj | hj⟩ := hcase a ha k
      · exact ⟨j, hj ▸ h2⟩
      · rw [hj] at h2
        refine ⟨j, ?_⟩
        rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq (hself j).2]
        exact (hself j).1
    obtain ⟨j, hj⟩ := h3
    refine ⟨.inr j, connectedComponentIn_subset _ _ hj, ?_⟩
    rw [connectedComponentIn_eq hj, ← hcomp j]
    ext y
    exact and_congr_right fun hy => hmem y (connectedComponentIn_subset _ _ hy).2
  · rintro (k | k) h1
    · exact hwl k
    · exact (h1 (connectedComponentIn_subset _ _ (hself k).1)).elim
  · rintro (k | k) h1
    · exact (hfar k h1.2).elim
    · rintro ⟨-, q, hq, he⟩
      refine hs.archStrip_ne (IsArchSite.end_mem (archSide hn k).1 (Ioo_subset_Icc_self
        (Skein.cableCentre_mem_Ioo (archSide hn k).2))) hq (he.trans ?_).symm
      exact congrFun (archGraph_strip_last hs) _
  · rintro x ⟨h1, h2⟩
    have h3 : x ∈ range (G'.diagramPoint colour h.1.castSucc) := by
      have h4 : x ∈ G'.strip h.1.castSucc '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
        rw [hG', archGraph_strip_castSucc]
        exact h1.2
      obtain ⟨b, -, s, hs', rfl⟩ := (G'.strip_inter_disc h.1.castSucc (G.ends h.1 h.2)).subset
        ⟨h4, hdisc'.superset h2.2⟩
      obtain ⟨k, hk⟩ := (hC.2.1 h.1.castSucc b).subset ⟨h1.1, s, hs', rfl⟩
      rw [← hk]
      cases b
      exacts [⟨.inl k, rfl⟩, ⟨.inr k, rfl⟩]
    rwa [← (turnEnds h.2 τ).surjective.range_comp] at h3

omit [T2Space F] in
/-- **A ring in the new loop**, in the disc at the ends of the loop, joins these ends. -/
theorem joinsEnds_archDisc_ring (hC : (archGraph hs).IsTangleState colour D C)
    (h0 : colour h.1.castSucc = 0) (h1 : colour (Fin.last nE) = 1)
    (τ : Equiv.Perm (Fin (colour h.1.castSucc))) :
    JoinsEnds (C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ C ∩ X '' archDisc)
      (Sum.elim (fun k => G.endPoint (fun e => colour e.castSucc) h.1 (!h.2) (τ k)) fun q =>
        (archGraph hs).endPoint colour (Fin.last nE) q.1 q.2) (Sum.map id (Prod.map not id)) := by
  have hl := hs.isLoopAdded_archGraph
  have hE : IsEmpty (Fin (colour h.1.castSucc)) := by
    rw [h0]
    infer_instance
  have h2 : C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h3 := hC.2.2.1 h.1.castSucc
    rw [archGraph_strip_castSucc] at h3
    obtain ⟨a | a, -⟩ := h3 x hx
    exacts [hE.elim a, hE.elim a]
  have hV : range (Sum.elim (fun k => G.endPoint (fun e => colour e.castSucc) h.1 (!h.2) (τ k))
      fun q : Bool × Fin _ => (archGraph hs).endPoint colour (Fin.last nE) q.1 q.2) =
      (archGraph hs).vertexPoints colour (G.ends h.1 h.2) := by
    ext y
    constructor
    · rintro ⟨k | ⟨b, i⟩, rfl⟩
      · exact hE.elim k
      · exact ⟨(Fin.last nE, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hl.ends_last b⟩, i, rfl⟩
    · rintro ⟨a, ha, k, rfl⟩
      rw [hl.halfEdges_self, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [hE.elim k, ⟨.inr (false, k), rfl⟩, ⟨.inr (true, k), rfl⟩]
  have hS : ∀ k k' : Fin (colour (Fin.last nE)), k = k' := by
    rw [h1]
    exact Subsingleton.elim
  rw [h2, empty_union]
  intro x hx
  have h3 := hC.2.2.2 (G.ends h.1 h.2) (hl.card_halfEdges_ne_one _)
  rw [archGraph_disc_self] at h3
  obtain ⟨a, ha, b, hb, hab, k, k', hk⟩ := h3 x hx
  rw [hV, hk]
  rw [hl.halfEdges_self, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl
  · exact hE.elim k
  · rcases hb with rfl | rfl | rfl
    · exact hE.elim k'
    · exact (hab rfl).elim
    · exact ⟨.inr (false, k), by rw [hS k' k]; rfl⟩
  · rcases hb with rfl | rfl | rfl
    · exact hE.elim k'
    · exact ⟨.inr (true, k), by rw [hS k' k]; rfl⟩
    · exact (hab rfl).elim

end IsArchSite

end FurtherTheorems.GraphLikeBasis
