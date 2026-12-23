/-
Graph claspers whose leaves lie at nodes split into Y-graphs.
-/
import Canon.Lemmas.FurtherTheory.ClasperFission.Surfaces

/-!
# The fission of a graph clasper

Each edge between two nodes is cut in a ball round its middle, and the two nodes get arms there with
leaves that are linked.

## Main results

* `FurtherTheory.ClasperFission.exists_isFissionFamily`: a graph clasper without disk leaves, in
  which no edge joins two leaves, splits into Y-graphs.
* `FurtherTheory.ClasperFission.exists_isFissionFamily_of_isRealisationAtlas`: so does a topological
  realisation of a Jacobi diagram.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

/-- **A graph clasper without disk leaves, in which no edge joins two leaves, splits into
Y-graphs.** -/
theorem exists_isFissionFamily {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {C : GraphClasper o γ}
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {twist : Fin C.numEdges → Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ C.leaf C.diskLeaf C.node C.edge ends twist χ) (h0 : C.numDiskLeaves = 0)
    (hl : ∀ l l', (ends (.inl l)).1 = (ends (.inl l')).1 → l = l') {n : ℕ}
    (node : Fin n ≃ Fin C.numNodes) :
    ∃ S : Fin n → GraphClasper o γ, IsFissionFamily C node ends twist χ S := by
  have : IsEmpty (Fin C.numDiskLeaves) := h0 ▸ Fin.isEmpty
  have hpart : ∀ {x y}, ends (.inr (.inr y)) =
      ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2) → partner ends x = .inr (.inr y) :=
    fun {x y} hxy => by rw [partner, Equiv.symm_apply_eq, hxy]
  -- the charts miss `γ`
  have hγ : Disjoint (⋃ c, χ c '' chartDomain c) γ := disjoint_iUnion_left.2 fun c =>
    disjoint_left.2 <| by
      rintro _ ⟨p, hp, rfl⟩
      rcases c with l | d | v
      exacts [h.2.2.2.2.2.2.2.1 l p hp, isEmptyElim d, h.2.2.2.2.2.2.2.2.1 v p hp]
  obtain ⟨S, ends', twist', ψ, leafAt, hY, hdis, hψ, hslot, htw, hcore, hnode, hcar⟩ :=
    (isYSurface_fissionArm h).exists_family h.isOpen_iUnion_image hγ fun v => union_subset
      ((image_mono stdDisc_subset_nodeDomain).trans (subset_iUnion (fun c => χ c '' chartDomain c)
        (.inr (.inr v)))) (iUnion_subset fun i => image_fissionArm_subset_charts _)
  have hU : ⋃ v, (S (node v)).carrier = (⋃ v, χ (.inr (.inr v)) '' stdDisc) ∪
      ⋃ z, fissionArm ends twist χ z '' (stdAnnulus ∪ stdBand) :=
    (node.surjective.iUnion_comp fun v => (S v).carrier).trans
      (by simp only [hcar, iUnion_union_distrib, iUnion_prod'])
  -- the slots at the two ends of an edge between nodes
  let A : Set (Fin C.numEdges) := {e | ∀ b, ∃ x, ends (.inr (.inr x)) = (e, b)}
  have hx : ∀ e, ∃ x, e ∈ A → ends (.inr (.inr x)) = (e, false) := fun e => by
    by_cases he : e ∈ A
    · exact (he false).imp fun x hx _ => hx
    · obtain ⟨x, -⟩ := exists_slot hl (ends.symm (e, false))
      exact ⟨x, fun h => absurd h he⟩
  choose x hx using hx
  have hy : ∀ e ∈ A, ∃ y, ends (.inr (.inr y)) = (e, true) ∧ partner ends (x e) = .inr (.inr y) :=
    fun e he => (he true).imp fun y hy => ⟨hy, hpart (by rw [hx e he, hy]; rfl)⟩
  refine ⟨fun v => S (node v), h0, h, fun v => hY _, fun v w hvw => hdis (node.injective.ne hvw),
    fun v => ends' (node v), fun v => twist' (node v), fun v => ψ (node v),
    fun v => leafAt (node v), fun e => slotBall ends twist χ (x e), fun v => hψ _,
    fun v => hslot _, fun v => hnode _, fun v i l hvl => ?_,
    fun e he e' he' hne => disjoint_range_slotBall h ?_, ?_, fun e he => ?_⟩
  · have hp : partner ends (node v, i) = .inl l := partner_eq Sum.inl_ne_inr hvl.symm
    exact ⟨fissionArm_of_leaf (χ := χ) hp ▸ hcore _ i,
      (htw _ i).trans ((slotTwist_of_leaf hp).trans (congrArg twist hvl))⟩
  · rwa [hx e he, hx e' he']
  · rw [hU]
    refine carrier_diff_eq h hl fun z y hzy hz => ?_
    have hz' : ends (.inr (.inr z)) = ((ends (.inr (.inr z))).1, false) := Prod.ext rfl hz
    have he : (ends (.inr (.inr z))).1 ∈ A := fun b => by
      cases b
      · exact ⟨z, hz'⟩
      · exact ⟨y, (ends_of_partner hzy).trans (by rw [hz]; rfl)⟩
    have hzx : x (ends (.inr (.inr z))).1 = z :=
      Sum.inr_injective (Sum.inr_injective (ends.injective ((hx _ he).trans hz'.symm)))
    intro m hm
    refine mem_iUnion₂.2 ⟨_, he, ?_⟩
    show m ∈ range (slotBall ends twist χ (x _))
    rwa [hzx]
  · obtain ⟨y, hy', hy⟩ := hy e he
    obtain ⟨h1, h2, h3⟩ := slotBall_spec h (x e)
    have hE : slotBall ends twist χ (x e) '' fissionBand ⊆ C.edge e := by
      rintro _ ⟨p, hp, rfl⟩
      have := slotBall_mem_edge h (x e) hp
      rwa [hx e he] at this
    have hsx : (ends (.inr (.inr (x e)))).2 = false := congrArg Prod.snd (hx e he)
    have hsy : (ends (.inr (.inr y))).2 = true := congrArg Prod.snd hy'
    -- the slots at the two ends of the edge
    have hends : ∀ {v i b}, ends (.inr (.inr (node v, i))) = (e, b) →
        (node v, i) = if b then y else x e := fun {v i b} hb => by
      cases b
      exacts [Sum.inr_injective (Sum.inr_injective (ends.injective (hb.trans (hx e he).symm))),
        Sum.inr_injective (Sum.inr_injective (ends.injective (hb.trans hy'.symm)))]
    refine ⟨h1, h2, h3, hγ.mono_left (range_subset_iff.2 fun p =>
      slotBox_mem_charts (edgeBall_mem_stdOverlap _)), subset_antisymm ?_ fun m hm =>
      ⟨.inr (mem_iUnion.2 ⟨e, hE hm⟩), image_subset_range _ _ hm⟩, hE, ?_,
      fun v i b hb => ⟨?_, ?_, fun t => ?_⟩⟩
    · rintro _ ⟨hm, p, rfl⟩
      exact ⟨p, (slotBall_mem_carrier_iff h hy p).1 hm, rfl⟩
    · rintro _ ⟨hm, p, rfl⟩
      rw [hU] at hm
      obtain ⟨b, hb⟩ := mem_fissionLoop_of_mem h hy hm
      exact mem_iUnion.2 ⟨b, p, hb, rfl⟩
    · refine (htw _ i).trans ?_
      obtain ⟨w, hw⟩ : ∃ w, partner ends (node v, i) = .inr (.inr w) := by
        rw [hends hb]
        cases b
        exacts [⟨y, hy⟩, ⟨x e, partner_symm hy⟩]
      rw [slotTwist_of_partner hw, hb]
    · show (S (node v)).leaf (leafAt (node v) i) ⊆ _
      rw [(hψ _).2.2.1, (hcore _ i).image_eq]
      rintro _ ⟨q, hq, rfl⟩
      refine fissionArm_mem_range h hy ?_ hq
      rw [hends hb]
      cases b
      exacts [.inl rfl, .inr rfl]
    · have hcirc : ∀ r ∈ Icc (1 : ℝ) (3 / 2),
          ψ (node v) (.inl (leafAt (node v) i)) (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
            slotBall ends twist χ (x e) (hopfCircle b (4 / 5 + r / 5) t) := fun r hr => by
        rw [hcore _ _ (mem_stdAnnulus hr t), hends hb]
        cases b
        exacts [fissionArm_false_circle hy hsx hr t, fissionArm_true_circle h hy hsy hr t]
      have e1 := hcirc 1 (by norm_num)
      have e2 := hcirc (3 / 2) (by norm_num)
      rw [Complex.ofReal_one, one_mul, show (4 / 5 + 1 / 5 : ℝ) = 1 by norm_num] at e1
      rw [show (4 / 5 + 3 / 2 / 5 : ℝ) = 11 / 10 by norm_num] at e2
      exact ⟨e1, e2⟩

/-- **A topological realisation of a diagram splits into Y-graphs.** -/
theorem exists_isFissionFamily_of_isRealisationAtlas {g f n m : ℕ} {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {node : Fin n ≃ Fin C.numNodes}
    {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier}
    (hC : IsRealisationAtlas D col P C node ends χ) :
    ∃ S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier),
      IsFissionFamily C node ends (fun _ => false) χ S := by
  obtain ⟨hD, h0, h, leaf, -, -, hpair, -⟩ := hC
  refine exists_isFissionFamily h h0 (fun l l' e => ?_) node
  obtain ⟨k, rfl⟩ := leaf.surjective l
  obtain ⟨a, ha⟩ := hD k
  have h1 := hpair (.inr k)
  rw [ha] at h1
  rcases eq_or_eq_of_ends_fst_eq (ends := ends) Sum.inl_ne_inr h1.symm e.symm with h2 | h2
  · exact (Sum.inl_injective h2).symm
  · exact absurd h2 Sum.inl_ne_inr

end FurtherTheory.ClasperFission

end
