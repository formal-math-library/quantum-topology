/-
The joined ends of graph-like tangles with two or three points on a sphere.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DiscTurnback
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HubStates
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Strands that run straight through an edge or a tripod

A tree with two or three ends is an edge or a tripod.  A state of it without turnbacks on its edges
joins the points of different ends.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_hub`: the trees with two or three ends.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.joinsApart_of_id`: the joined ends.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Manifold Skein TemperleyLiebB Checks.BandedGraph

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Image

variable {X Y ι ι' : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {S : ι → Set X}

/-- Curves are joined apart if and only if their images under an embedding are. -/
theorem joinsApart_image {f : X → Y} (hf : Topology.IsEmbedding f) :
    JoinsApart (f '' A) (fun i => f '' S i) ↔ JoinsApart A S := by
  have h1 : ∀ x p q, connectedComponentIn (f '' A) (f x) ∩ ⋃ i, f '' S i = {f p, f q} ↔
      connectedComponentIn A x ∩ ⋃ i, S i = {p, q} := fun x p q => by
    rw [← hf.image_connectedComponentIn_eq, ← image_iUnion, ← image_inter hf.injective,
      ← image_pair, hf.injective.image_injective.eq_iff]
  simp only [JoinsApart, forall_mem_image, exists_mem_image, h1]

/-- The sets may be numbered anew. -/
theorem JoinsApart.comp (h : JoinsApart A S) (e : ι' ≃ ι) : JoinsApart A (S ∘ e) := fun x hx => by
  obtain ⟨i, j, hij, p, hp, q, hq, hpq⟩ := h x hx
  exact ⟨e.symm i, e.symm j, e.symm.injective.ne hij, p, by simpa, q, by simpa, by
    rw [← hpq, ← e.surjective.iUnion_comp]; rfl⟩

end Image

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {loop : Fin 0 → Fin nE}

/-- The ends of a graph are as many as its univalent vertices. -/
theorem card_pointEnds (G : Skein.StripGraph F nV nE) :
    G.pointEnds.card = (Finset.univ.filter fun v => (G.halfEdges v).card = 1).card := by
  refine ((Finset.card_eq_sum_card_fiberwise (f := fun h : Fin nE × Bool => G.ends h.1 h.2)
    (s := G.pointEnds) (t := Finset.univ.filter fun v => (G.halfEdges v).card = 1) fun h hh =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hh).2⟩).trans
      (Finset.sum_congr rfl fun v hv => ?_)).trans (Finset.card_eq_sum_ones _).symm
  have h1 := (Finset.mem_filter.1 hv).2
  refine Eq.trans (congrArg Finset.card (Finset.ext fun h => ?_)) h1
  refine Finset.mem_filter.trans
    ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2⟩, fun h => ?_⟩
  have h2 := (Finset.mem_filter.1 h).2
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h2, h1]⟩, h2⟩

/-- **A tree with two or three ends** is an edge or a tripod. -/
theorem exists_hub (hG : IsGraphLikeTree G loop) (h2 : 2 ≤ G.pointEnds.card)
    (h3 : G.pointEnds.card ≤ 3) :
    (∃ e : Fin nE, (∀ e', e' = e) ∧ ∀ v, (G.halfEdges v).card = 1) ∨
      ∃ v, (∀ w, (G.halfEdges w).card = 1 ↔ w ≠ v) ∧ ∀ e b, G.ends e b ≠ v ↔ G.ends e (!b) = v := by
  have hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)) ∧
      Topology.IsDeformationRetract G.support ∧
        ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1 := by
    rcases hG with ⟨h1, h2, -, -, h3, -⟩ | ⟨-, h4, h5, h6⟩
    · refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      exacts [absurd h3.1 (by norm_num), h3.2]
    · refine ⟨h4, h5, h6.resolve_left ?_⟩
      rintro ⟨-, rfl⟩
      simp [Skein.StripGraph.pointEnds] at h2
  obtain ⟨hF, hr, hv⟩ := hF
  have hE := card_edges_add_one hF hr
  have hsum := sum_card_halfEdges G
  have h1 := card_pointEnds G
  set U := Finset.univ.filter fun v => (G.halfEdges v).card = 1
  set W := Finset.univ.filter fun v => ¬(G.halfEdges v).card = 1
  have h4 : ∑ v, (G.halfEdges v).card = U.card + W.card * 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ fun v => (G.halfEdges v).card = 1]
    refine congrArg₂ _ ((Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2).trans
      (Finset.card_eq_sum_ones _).symm) (Finset.sum_const_nat fun v hv' => ?_)
    exact (hv v).resolve_right (Finset.mem_filter.1 hv').2
  have h5 : U.card + W.card = nV := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos W.card with h0 | h0
  · obtain rfl : nE = 1 := by omega
    refine Or.inl ⟨0, fun _ => Subsingleton.elim _ _, fun v => by_contra fun h => ?_⟩
    exact Finset.notMem_empty v (Finset.card_eq_zero.1 h0 ▸
      Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
  obtain ⟨v, hv1⟩ := Finset.card_eq_one.1 (show W.card = 1 by omega)
  have hv3 : ∀ w, w ≠ v → (G.halfEdges w).card = 1 := fun w hw => by_contra fun h => hw
    (Finset.mem_singleton.1 (hv1 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩))
  have hv2 : (G.halfEdges v).card ≠ 1 :=
    (Finset.mem_filter.1 (hv1.superset (Finset.mem_singleton_self v))).2
  refine Or.inr ⟨v, fun w => ⟨fun h hw => hv2 (hw ▸ h), hv3 w⟩, fun e b => ⟨fun h => ?_, ?_⟩⟩
  · by_contra h'
    have := eq_of_ends_univalent hF hr (e := e) fun b' => hv3 _ (by
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [h, h'])
    have h7 : Fintype.card (Fin nE) ≤ 1 := Fintype.card_le_one_iff.2 fun a b =>
      (this a).trans (this b).symm
    rw [Fintype.card_fin] at h7
    omega
  · rintro rfl
    have := ends_ne_ends hF hr e
    cases b
    exacts [this, this.symm]

variable {σ : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} {C : Set F}

/-- Strands that run straight through a single edge join its ends apart. -/
theorem joinsApart_edge (hC : G.IsTangleState σ D C) {e : Fin nE} (he : ∀ e', e' = e)
    (hv : ∀ v, (G.halfEdges v).card = 1) (hD : D e = Diagram.id _) :
    JoinsApart C fun h : G.pointEnds => range (G.endPoint σ h.1.1 h.1.2) := by
  have hCe : C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) = C := by
    refine inter_eq_left.2 fun x hx => ?_
    rcases hC.1 hx with h | h
    · obtain ⟨v, h, -⟩ := mem_iUnion₂.1 h
      exact absurd (hv v) h
    · obtain ⟨e', h⟩ := mem_iUnion.1 h
      exact he e' ▸ h
  have hm : ∀ b, (e, b) ∈ G.pointEnds := fun b => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv _⟩
  have hu : ⋃ h : G.pointEnds, range (G.endPoint σ h.1.1 h.1.2) =
      range (G.endPoint σ e false) ∪ range (G.endPoint σ e !false) := by
    refine Subset.antisymm (iUnion_subset fun h => ?_) (union_subset
      (subset_iUnion (fun h : G.pointEnds => range (G.endPoint σ h.1.1 h.1.2)) ⟨_, hm _⟩)
      (subset_iUnion (fun h : G.pointEnds => range (G.endPoint σ h.1.1 h.1.2)) ⟨_, hm _⟩))
    obtain ⟨⟨e', b⟩, h⟩ := h
    obtain rfl := he e'
    cases b
    exacts [subset_union_left, subset_union_right]
  intro x hx
  rw [← hCe] at hx
  obtain ⟨j, hj⟩ := exists_endPoint_of_id hC hD hx false
  rw [hCe] at hj
  exact ⟨⟨(e, false), hm _⟩, ⟨(e, !false), hm _⟩, by simp, _, ⟨j, rfl⟩, _, ⟨j, rfl⟩, hu ▸ hj⟩

variable [IsManifold (𝓡 2) ∞ F]
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}

/-- The banded points of a planar handlebody are the ends of its graph, each once. -/
theorem IsFlatPresentation.exists_equiv_pointEnds (hκ : IsFlatPresentation G o point P H κ) :
    ∃ e : Fin P.count ≃ G.pointEnds, ∀ i,
      point (G.ends (e i).1.1 (e i).1.2) = P.colour i ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) =
          (G.strip (e i).1.1 (if (e i).1.2 then 1 else 0, ε * t), 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hb : ∀ b : Bool, ((if b then 1 else 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    simp
  choose h hh hc ε hε heq using hκ.ends
  refine ⟨Equiv.ofBijective (fun i => ⟨h i, hh i⟩) ⟨fun i j hij => ?_, fun x => ?_⟩,
    fun i => ⟨hc i, ε i, hε i, heq i⟩⟩
  · have h1 := heq i 0 h0
    have h2 := heq j 0 h0
    rw [mul_zero] at h1 h2
    rw [show h i = h j from congrArg Subtype.val hij, ← h2] at h1
    exact (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
      (H.toBordismB.isCollarMap_outCollar.injective (hκ.injective h1)))).1
  · obtain ⟨i, hi⟩ := hκ.points x x.2
    refine ⟨i, Subtype.ext ?_⟩
    rw [heq i 0 h0, mul_zero] at hi
    obtain ⟨h2, h3⟩ := G.strip_injective _ _ _ (hb _) _ (hb _) (Prod.mk.inj hi).1
    refine Prod.ext h2 ?_
    have h4 := (Prod.mk.inj h3).1
    cases hx : (h i).2 <;> cases hy : x.1.2 <;> simp_all

omit [IsManifold (𝓡 2) ∞ F] in
/-- The centres of the strands at a banded point are those of the cable of the end of the graph. -/
theorem image_centres {i : Fin P.count} {h : Fin nE × Bool} {σ : Fin nE → ℕ}
    (hσ : σ h.1 = P.colour i) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (heq : ∀ t ∈ Icc (-1 : ℝ) 1, κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) =
      (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)) :
    κ '' range (fun k => H.toBordismB.outCollar (halfLineMk 0,
      P.interval i (cableCentre (P.colour i) k))) =
        (fun x => (x, (0 : ℝ))) '' range (G.endPoint σ h.1 h.2) := by
  rw [← range_comp, ← range_comp]
  have h1 := fun k => heq _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo (n := P.colour i) k))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := exists_sign_mul_cableCentre hε hσ.symm k
    exact ⟨l, by rw [comp_apply, comp_apply, h1, hl]; rfl⟩
  · rintro _ ⟨l, rfl⟩
    obtain ⟨k, hk⟩ := exists_sign_mul_cableCentre hε hσ l
    refine ⟨k, ?_⟩
    rw [comp_apply, comp_apply, h1, ← hk, ← mul_assoc,
      show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
    rfl

/-- **The joined ends of a graph-like tangle** with two or three points on a sphere. -/
theorem IsFlatPresentation.joinsApart_of_id [T2Space F] (hG : IsGraphLikeTree G loop)
    (hκ : IsFlatPresentation G o point P H κ) (h2 : 2 ≤ P.count) (h3 : P.count ≤ 3)
    (hσ : ∀ h ∈ G.pointEnds, σ h.1 = point (G.ends h.1 h.2)) (hC : G.IsTangleState σ D C)
    (hD : ∀ e, D e = Diagram.id _) {K : Set H.toBordismB.carrier} (hK : κ '' K = C ×ˢ {0}) :
    JoinsApart K fun i : Fin P.count => strandCentres P H ∩ pointArc P H i := by
  obtain ⟨e, he⟩ := hκ.exists_equiv_pointEnds
  have hcard : G.pointEnds.card = P.count := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hF : JoinsApart C fun h : G.pointEnds => range (G.endPoint σ h.1.1 h.1.2) := by
    rcases exists_hub hG (hcard ▸ h2) (hcard ▸ h3) with ⟨e, he, hv⟩ | ⟨v, hv, hb⟩
    · exact joinsApart_edge hC he hv (hD e)
    · have hm : ∀ h, h ∈ G.halfEdges v ↔ G.ends h.1 h.2 = v := fun h => by
        simp [StripGraph.halfEdges]
      let φ : G.pointEnds ≃ G.halfEdges v :=
        ((Equiv.refl (Fin nE)).prodCongr Equiv.boolNot).subtypeEquiv fun h => by
          rw [hm, StripGraph.pointEnds, Finset.mem_filter, and_iff_right (Finset.mem_univ _), hv,
            hb]
          rfl
      have h4 := (joinsApart_hub hC (fun h => (hv v).1 h rfl) Finset.univ
        (fun h _ => (hb _ _).2 (by rw [Bool.not_not, ← hm]; exact h.2)) fun h _ => hD _).comp φ
      rw [inter_eq_left.2 fun x hx => ?_] at h4
      · convert h4 using 2 with h
        rw [comp_apply, if_pos (Finset.mem_univ _)]
        exact congrArg (fun b => range (G.endPoint σ h.1.1 b)) (Bool.not_not _).symm
      · refine (hC.1 hx).imp (fun h => ?_) fun h => ?_
        · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 h
          rwa [by_contra fun h => hw ((hv w).2 h)] at hx
        · obtain ⟨e, h⟩ := mem_iUnion.1 h
          have h5 : ∃ b, (e, b) ∈ G.halfEdges v := by
            by_cases h6 : G.ends e false = v
            exacts [⟨_, (hm _).2 h6⟩, ⟨_, (hm _).2 ((hb _ _).1 h6)⟩]
          exact mem_iUnion₂.2 ⟨⟨_, h5.choose_spec⟩, Finset.mem_univ _, h⟩
  have h0 : Topology.IsEmbedding fun x : F => (x, (0 : ℝ)) :=
    Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop)
  refine (joinsApart_image
    (hκ.contMDiff.continuous.isClosedEmbedding hκ.injective).isEmbedding).1 ?_
  have h5 := (joinsApart_image h0).2 (hF.comp e)
  rw [hK, prod_singleton]
  convert h5 using 2 with i
  obtain ⟨h6, ε, hε, heq⟩ := he i
  rw [strandCentres_inter_pointArc]
  exact image_centres ((hσ _ (e i).2).trans h6) hε heq

end FurtherTheorems.GraphLikeBasis
