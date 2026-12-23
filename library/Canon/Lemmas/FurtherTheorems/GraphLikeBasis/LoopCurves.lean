/-
The circles round the hole of a loop of a banded graph.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.EssentialLoops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopElements
import Canon.Lemmas.Skein.StripGraph.StateUnique

/-!
# Circles round the hole of a loop

A loop coloured one, the other edges coloured zero, has circles as its states: they run through the
strip of the loop from end to end and back in the disc of its vertex.  Near the loop all these
circles are freely homotopic and none is null-homotopic.

## Main results

* `FurtherTheorems.GraphLikeBasis.isState_single`, `isConnected_of_isState_single`: the pieces of a
  state of a loop.
* `FurtherTheorems.GraphLikeBasis.exists_isCutLoop_of_isState`: how a circle runs round the hole.
* `FurtherTheorems.GraphLikeBasis.exists_opens_of_loop`: the circles are homotopic and essential.
-/

open scoped Manifold ContDiff
open Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {e : Fin nE} {v : Fin nV}
  {D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e')
    ((Pi.single e 1 : Fin nE → ℕ) e')} {Z : Set F}

/-- The only strand of a loop coloured one ends in the middle of the ends of its strip. -/
theorem endPoint_single {e' : Fin nE} (b : Bool) (k : Fin ((Pi.single e 1 : Fin nE → ℕ) e')) :
    e' = e ∧ G.endPoint (Pi.single e 1) e' b k = G.strip e (if b then 1 else 0, 0) := by
  obtain rfl : e' = e := by
    by_contra h
    exact (Fin.cast (Pi.single_eq_of_ne h 1) k).elim0
  have h1 : (Pi.single e' 1 : Fin nE → ℕ) e' = 1 := Pi.single_eq_same _ _
  have h2 : (k : ℕ) = 0 := by have := k.2; omega
  refine ⟨rfl, ?_⟩
  rw [StripGraph.endPoint, cableCentre, h2, h1]
  norm_num

/-- A state with coloured points of a loop coloured one is a state. -/
theorem isState_of_isTangleState_single (hv : ∀ b, G.ends e b = v)
    (hZ : G.IsTangleState (Pi.single e 1) D Z) : G.IsState (Pi.single e 1) D Z := by
  obtain ⟨h1, h2, h3, h4⟩ := hZ
  refine ⟨h1.trans (union_subset_union_left _ (iUnion_mono fun w => iUnion_subset fun _ =>
    subset_rfl)), h2, h3, fun w x hx => ?_⟩
  by_cases hw : (G.halfEdges w).card = 1
  · exfalso
    have hvw : v ≠ w := fun h => card_halfEdges_ne_one hv (h ▸ hw)
    rcases h1 hx.1 with h | h
    · simp only [mem_iUnion] at h
      obtain ⟨u, hu, hxu⟩ := h
      exact disjoint_left.1 (G.disjoint_disc u w fun h => hu (h ▸ hw)) hxu hx.2
    · obtain ⟨e', he'⟩ := mem_iUnion.1 h
      obtain ⟨b, hb, s, hs, rfl⟩ := (G.strip_inter_disc e' w).subset ⟨he', hx.2⟩
      obtain ⟨k, -⟩ := (h2 e' b).subset ⟨hx.1, s, hs, rfl⟩
      rw [(endPoint_single (G := G) b k).1, hv] at hb
      exact hvw hb
  · exact h4 w hw x hx

/-- A state which has at most two marked points in a cell has one piece there. -/
theorem isPreconnected_inter_cell {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsState colour D C) {p q : F} (c : Fin nV ⊕ Fin nE)
    (h : c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) ⊆ {p, q}) :
    IsPreconnected (C ∩ c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  refine isPreconnected_of_forall p fun y hy => ?_
  obtain ⟨a, b, hab, he⟩ := StripGraph.exists_pair_of_isState hC c y hy
  refine ⟨_, connectedComponentIn_subset _ y, ?_, mem_connectedComponentIn hy,
    isPreconnected_connectedComponentIn⟩
  have ha : a ∈ ({a, b} : Set F) := mem_insert _ _
  have hb : b ∈ ({a, b} : Set F) := mem_insert_of_mem _ rfl
  rw [← he] at ha hb
  rcases h ha.2 with rfl | ha'
  · exact ha.1
  rcases h hb.2 with rfl | hb'
  · exact hb.1
  exact absurd (ha'.trans (mem_singleton_iff.1 hb').symm) hab

section Loop

variable (hv : ∀ b, G.ends e b = v) (hZ : G.IsState (Pi.single e 1) D Z)
include hv hZ

/-- A state of a loop has one piece in its strip and one in the disc of its vertex, which meet in
the middles of the two ends of the strip. -/
theorem isState_single : IsPreconnected (Z ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
    IsPreconnected (Z ∩ G.disc v) ∧
    Z ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc v = {G.strip e (0, 0), G.strip e (1, 0)} := by
  have hpq : ∀ b : Bool, G.strip e (if b then 1 else 0, 0) ∈
      ({G.strip e (0, 0), G.strip e (1, 0)} : Set F) := by simp
  have hcell := fun c => isPreconnected_inter_cell (p := G.strip e (0, 0)) (q := G.strip e (1, 0))
    hZ c
  refine ⟨hcell (.inr e) ?_, hcell (.inl v) ?_, ?_⟩
  · rintro _ ⟨k | k, rfl⟩
    · exact (endPoint_single (G := G) false k).2 ▸ hpq false
    · exact (endPoint_single (G := G) true k).2 ▸ hpq true
  · rintro _ ⟨h, -, k, rfl⟩
    exact (endPoint_single (G := G) h.2 k).2 ▸ hpq h.2
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨hxZ, hxS⟩, hxD⟩
      obtain ⟨b, k, -, rfl⟩ := G.eq_endPoint_of_mem_strip_inter_disc hZ hxZ hxS hxD
      exact (endPoint_single (G := G) b k).2 ▸ hpq b
    · have : ∀ b : Bool, G.strip e (if b then 1 else 0, 0) ∈
          Z ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc v := fun b => by
        have k : Fin ((Pi.single e 1 : Fin nE → ℕ) e) := ⟨0, by simp⟩
        have h1 := StripGraph.endPoint_mem_of_isState hZ e b k
        have h2 := G.endPoint_mem_strip (Pi.single e 1) e b k
        rw [(endPoint_single (G := G) b k).2] at h1 h2
        exact ⟨⟨h1.1, h2⟩, hv b ▸ h1.2⟩
      exact pair_subset (by simpa using this false) (by simpa using this true)

/-- The state of a loop is connected. -/
theorem isConnected_of_isState_single : IsConnected Z := by
  obtain ⟨h1, h2, h3⟩ := isState_single hv hZ
  have hp := h3.symm.subset (mem_insert _ _)
  refine ⟨⟨_, hp.1.1⟩, ?_⟩
  have h := IsPreconnected.union _ hp.1 (⟨hp.1.1, hp.2⟩ : _ ∈ Z ∩ G.disc v) h1 h2
  rwa [← inter_union_distrib_left, inter_eq_left.2 (subset_of_isState_single hv hZ)] at h

variable [T2Space F]

/-- **A circle round the hole of a loop**, a simple closed curve which is its state, runs through
the strip from end to end and back in the disc of the vertex. -/
theorem exists_isCutLoop_of_isState {γ : ℝ → F} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' = t + n) (hr : range γ = Z) :
    ∃ t₀ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ IsCutLoop (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.disc v)
      (G.strip e (0, 0)) (G.strip e (1, 0)) fun t => γ (t₀ + ε * t) := by
  obtain ⟨h1, h2, h3⟩ := isState_single hv hZ
  subst hr
  have hp := h3.symm.subset (mem_insert _ _)
  have hq := h3.symm.subset (mem_insert_of_mem _ rfl)
  have hne : G.strip e (0, 0) ≠ G.strip e (1, 0) := fun h => by
    simpa using (G.strip_injective e e (0, 0) (by simp) (1, 0) (by simp) h).2
  have hinf : ∀ {W : Set F}, IsPreconnected W → W ⊆ {G.strip e (0, 0), G.strip e (1, 0)} →
      G.strip e (0, 0) ∈ W → G.strip e (1, 0) ∈ W → False := fun hW hsub h0 h1 =>
    hW.infinite_of_nontrivial ⟨_, h0, _, h1, hne⟩ ((toFinite _).subset hsub)
  refine exists_isCutLoop hγ hper hinj ?_ ?_
    (fun t => subset_of_isState_single hv hZ (mem_range_self t))
    (fun t ht ht' => h3.subset ⟨⟨mem_range_self t, ht⟩, ht'⟩) hp.1.1 hq.1.1 ⟨hp.1.2, hp.2⟩
    ⟨hq.1.2, hq.2⟩ hne ?_ ?_
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (G.contMDiffOn_strip e).continuousOn).isClosed
  · obtain ⟨f⟩ := G.disc_homeomorph v
    have := f.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  · by_contra! h
    exact hinf h2 (fun x hx => h3.subset ⟨⟨hx.1, by obtain ⟨t, rfl⟩ := hx.1; exact h t⟩, hx.2⟩)
      ⟨hp.1.1, hp.2⟩ ⟨hq.1.1, hq.2⟩
  · by_contra! h
    exact hinf h1 (fun x hx => h3.subset ⟨hx, by obtain ⟨t, rfl⟩ := hx.1; exact h t⟩) hp.1 hq.1

end Loop

/-- **The circles round the hole of a loop** are freely homotopic near the loop, and none is
null-homotopic there. -/
theorem exists_opens_of_loop [T2Space F] [NormalSpace F] (e : Fin nE) (v : Fin nV) {U : Set F}
    (hU : IsOpen U) (hSU : G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) (hDU : G.disc v ⊆ U) :
    ∃ V : TopologicalSpace.Opens F, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ V ∧ G.disc v ⊆ V ∧
      (V : Set F) ⊆ U ∧ ∀ β : ℝ → V, IsCutLoop (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.disc v)
        (G.strip e (0, 0)) (G.strip e (1, 0)) (fun t => (β t : F)) →
        (∀ z, ¬ Surface.LoopHomotopic β fun _ => z) ∧ ∀ β' : ℝ → V,
          IsCutLoop (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.disc v) (G.strip e (0, 0))
            (G.strip e (1, 0)) (fun t => (β' t : F)) → Surface.LoopHomotopic β β' := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc := (G.contMDiffOn_strip e).continuousOn
  have hinj : InjOn (G.strip e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq q' hq' h =>
    (G.strip_injective e e q hq q' hq' h).2
  have hval : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      (invFunOn (G.strip e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (G.strip e (r, t))).1 = r :=
    fun r hr t ht => congrArg Prod.fst (hinj.leftInvOn_invFunOn ⟨hr, ht⟩)
  obtain ⟨f⟩ := G.disc_homeomorph v
  have hD : CompactSpace (G.disc v) := f.symm.compactSpace
  have hK' := isCompact_iff_compactSpace.1 hK
  have : ContractibleSpace (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace ⟨(0, 0), by simp⟩
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  refine exists_opens_loopHomotopic (hK.image_of_continuousOn hc).isClosed
    (isCompact_iff_compactSpace.2 hD).isClosed ?_ f.toHomotopyEquiv.simplyConnectedSpace
    (continuous_fst.comp_continuousOn (Jordan.continuousOn_invFunOn hK hc hinj))
    (fun x hx hxv => ?_) (hval 0 (by simp) 0 (by simp)) (hval 1 (by simp) 0 (by simp)) hU hSU hDU
  · rw [← range_domRestrict]
    exact (hc.domRestrict.isClosedEmbedding
      hinj.injective).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨b, -, s, hs, rfl⟩ := (G.strip_inter_disc e v).subset ⟨hx, hxv⟩
    rw [comp_apply, hval _ (by cases b <;> simp) s hs]
    cases b <;> simp

end FurtherTheorems.GraphLikeBasis
