/-
A topological realisation of a Jacobi diagram splits into Y-graphs linked as the diagram.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Split
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.ComponentBracket
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionAtlas
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedFamily

/-!
# Fission, component by component

A topological realisation of a Jacobi diagram need not be connected.  Each of its components is cut
at the edges between its nodes, beside the surgeries along the others.  The Y-graphs of all
components together are linked as the diagram, and the surgery bracket of the realisation is up to a
sign that of the family of these Y-graphs.

## Main results

* `FurtherTheorems.LMOFunctor.isAllowable_of_isTopologicalRealisation`: a realisation is allowable.
* `FurtherTheorems.LMOFunctor.isLinkedFamily_of_isCutAtlas`: the Y-graphs are linked as the diagram.
* `FurtherTheorems.LMOFunctor.exists_isLinkedFamily`: the Y-graphs and the bracket.
-/

open Set Metric Topology Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

open ClasperComponents

section Places

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- An edge at a node in a union of components that ends at a leaf ends at a leaf of it. -/
theorem exists_leaf_of_part (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S K : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
    (hK : IsComponentUnion S K)
    {ends' : Fin (Nat.card {l // leaf l ⊆ K}) ⊕ Fin (Nat.card {d // diskLeaf d ⊆ K}) ⊕
        Fin (Nat.card {v // node v ⊆ K}) × Fin 3 ≃ Fin (Nat.card {e // edge e ⊆ K}) × Bool}
    (he : ∀ x, ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x) =
      (inside edge K (ends' x).1, (ends' x).2))
    {a : Fin (Nat.card {v // node v ⊆ K})} {i : Fin 3} {l : Fin nl}
    (hl : (ends (.inr (.inr (inside node K a, i)))).1 = (ends (.inl l)).1) :
    ∃ l', inside leaf K l' = l ∧ (ends' (.inr (.inr (a, i)))).1 = (ends' (.inl l')).1 := by
  have hx := he (.inr (.inr (a, i)))
  have hY : edge (ends (.inl l)).1 ⊆ K := by
    rw [← hl]
    exact (congrArg edge (congrArg Prod.fst hx)).trans_subset (inside_subset edge K _)
  obtain ⟨l', rfl⟩ := exists_inside (s := leaf) ((edge_subset_iff h hS hK _).1 hY)
  exact ⟨l', rfl, inside_injective _ _ ((congrArg Prod.fst hx).symm.trans
    (hl.trans (congrArg Prod.fst (he (.inl l')))))⟩

/-- An edge at a node in a union of components that ends at a node ends at a node of it. -/
theorem exists_node_of_part (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S K : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)
    (hK : IsComponentUnion S K)
    {ends' : Fin (Nat.card {l // leaf l ⊆ K}) ⊕ Fin (Nat.card {d // diskLeaf d ⊆ K}) ⊕
        Fin (Nat.card {v // node v ⊆ K}) × Fin 3 ≃ Fin (Nat.card {e // edge e ⊆ K}) × Bool}
    (he : ∀ x, ends (partPlace (inside leaf K) (inside diskLeaf K) (inside node K) x) =
      (inside edge K (ends' x).1, (ends' x).2))
    {a : Fin (Nat.card {v // node v ⊆ K})} {i j : Fin 3} {v : Fin nn}
    (hv : (ends (.inr (.inr (inside node K a, i)))).1 = (ends (.inr (.inr (v, j)))).1) :
    ∃ b, inside node K b = v ∧
      (ends' (.inr (.inr (a, i)))).1 = (ends' (.inr (.inr (b, j)))).1 := by
  have hx := he (.inr (.inr (a, i)))
  have hY : edge (ends (.inr (.inr (v, j)))).1 ⊆ K := by
    rw [← hv]
    exact (congrArg edge (congrArg Prod.fst hx)).trans_subset (inside_subset edge K _)
  obtain ⟨b, rfl⟩ := exists_inside (s := node) ((edge_subset_iff h hS hK _).1 hY)
  exact ⟨b, rfl, inside_injective _ _ ((congrArg Prod.fst hx).symm.trans
    (hv.trans (congrArg Prod.fst (he (.inr (.inr (b, j)))))))⟩

end Places

variable {g f n m : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}
  {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- A topological realisation of a diagram without struts is allowable. -/
theorem isAllowable_of_isTopologicalRealisation (h : IsTopologicalRealisation D col P C) :
    C.IsAllowable := by
  obtain ⟨node, ends, χ, hD, h0, hχ, leaf, c, d, hpair, -⟩ := h
  have : IsEmpty (Fin C.numDiskLeaves) := h0 ▸ Fin.isEmpty
  -- every edge ends at a node
  have key : ∀ x, ∃ v k, (ends (.inr (.inr (v, k)))).1 = (ends x).1 := by
    rintro (l | d | ⟨v, k⟩)
    · obtain ⟨l, rfl⟩ := leaf.surjective l
      obtain ⟨a, ha⟩ := hD l
      have := hpair (.inr l)
      rw [ha] at this
      exact ⟨_, _, this.symm⟩
    · exact isEmptyElim d
    · exact ⟨v, k, rfl⟩
  have hnode : ∀ x, ∀ z ∈ C.edge (ends x).1, ∃ v, C.node v ⊆ connectedComponentIn C.carrier z := by
    intro x z hz
    obtain ⟨v, k, e⟩ := key x
    obtain ⟨w, hw, hw'⟩ := piece_inter_edge hχ (.inr (.inr (v, k)))
    rw [e] at hw'
    refine ⟨v, ?_⟩
    rw [connectedComponentIn_eq (C.edge_subset_connectedComponentIn _ hz hw')]
    exact C.node_subset_connectedComponentIn v hw
  refine ⟨h0, fun z hz => ?_⟩
  rcases hz with ((hz | hz) | hz) | hz <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  · obtain ⟨w, hw, hw'⟩ := piece_inter_edge hχ (.inl i)
    rw [connectedComponentIn_eq (C.leaf_subset_connectedComponentIn i hi hw)]
    exact hnode _ _ hw'
  · exact isEmptyElim i
  · exact ⟨i, C.node_subset_connectedComponentIn i hi⟩
  · have := hnode (ends.symm (i, false)) z
    rw [Equiv.apply_symm_apply] at this
    exact this hi

/-- The core of a leaf lies in it. -/
theorem core_mem_leaf {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃
      Fin C.numEdges × Bool} {twist : Fin C.numEdges → Bool}
    {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier}
    (h : IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends twist χ)
    (l : Fin C.numLeaves) (z : Circle) : χ (.inl l) (0, (z : ℂ)) ∈ C.leaf l := by
  rw [h.2.2.1 l]
  refine ⟨_, ⟨⟨rfl, ?_, fun i => (Complex.re_le_norm _).trans ?_⟩, ?_⟩, rfl⟩ <;>
    norm_num [norm_slotDir, Circle.norm_coe]

/-- The star charts of the part of a clasper in a union of components. -/
def partChart (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (K : Set P.space.carrier)
    (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier) :
    Fin (Nat.card {l // C.leaf l ⊆ K}) ⊕ Fin (Nat.card {d // C.diskLeaf d ⊆ K}) ⊕
      Fin (Nat.card {v // C.node v ⊆ K}) → ℝ × ℂ → P.space.carrier :=
  χ ∘ partConstituent (inside C.leaf K) (inside C.diskLeaf K) (inside C.node K)

section Slots

variable {node : Fin n ≃ Fin C.numNodes} {leaf : Fin m ≃ Fin C.numLeaves}
  {ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool}
  {χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier}
  {c : ℕ} {K : Fin c → Set P.space.carrier}
  {ends₁ : ∀ i, Fin (Nat.card {l // C.leaf l ⊆ K i}) ⊕ Fin (Nat.card {d // C.diskLeaf d ⊆ K i}) ⊕
    Fin (Nat.card {v // C.node v ⊆ K i}) × Fin 3 ≃ Fin (Nat.card {e // C.edge e ⊆ K i}) × Bool}
  {e : Fin n ≃ Σ i, Fin (Nat.card {v // C.node v ⊆ K i})}

/-- The edge of a leg of the diagram lies in the component of its vertex. -/
theorem exists_leaf_of_pair
    (hχ : IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ)
    (hpair : ∀ x, (ends (halfEdgePlace node leaf x)).1 =
      (ends (halfEdgePlace node leaf (D.pair x))).1) (hK : AreComponents C.carrier K)
    (he : ∀ i x, ends (partPlace (inside C.leaf (K i)) (inside C.diskLeaf (K i))
      (inside C.node (K i)) x) = (inside C.edge (K i) (ends₁ i x).1, (ends₁ i x).2))
    (hnode : ∀ v, inside C.node (K (e v).1) (e v).2 = node v) {v : Fin n} {i : Fin 3} {l : Fin m}
    (h : D.pair (.inl (v, i)) = .inr l) : ∃ l', inside C.leaf (K (e v).1) l' = leaf l ∧
      (ends₁ (e v).1 (.inr (.inr ((e v).2, i)))).1 = (ends₁ (e v).1 (.inl l')).1 := by
  have h1 := hpair (.inl (v, i))
  rw [h] at h1
  refine exists_leaf_of_part hχ rfl (hK.isComponentUnion _) (he _) ?_
  rw [hnode]
  exact h1

/-- The two vertices of an edge of the diagram lie in one component. -/
theorem exists_node_of_pair
    (hχ : IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ)
    (hpair : ∀ x, (ends (halfEdgePlace node leaf x)).1 =
      (ends (halfEdgePlace node leaf (D.pair x))).1) (hK : AreComponents C.carrier K)
    (he : ∀ i x, ends (partPlace (inside C.leaf (K i)) (inside C.diskLeaf (K i))
      (inside C.node (K i)) x) = (inside C.edge (K i) (ends₁ i x).1, (ends₁ i x).2))
    (hnode : ∀ v, inside C.node (K (e v).1) (e v).2 = node v) {a b : Fin n × Fin 3}
    (h : D.pair (.inl a) = .inl b) : ∃ b', e b.1 = ⟨(e a.1).1, b'⟩ ∧ ((e a.1).2, a.2) ≠ (b', b.2) ∧
      (ends₁ (e a.1).1 (.inr (.inr ((e a.1).2, a.2)))).1 =
        (ends₁ (e a.1).1 (.inr (.inr (b', b.2)))).1 := by
  have h1 := hpair (.inl a)
  rw [h] at h1
  have h2 : (ends (.inr (.inr (inside C.node (K (e a.1).1) (e a.1).2, a.2)))).1 =
      (ends (.inr (.inr (node b.1, b.2)))).1 := by
    rw [hnode]
    exact h1
  obtain ⟨b', hb, hb'⟩ := exists_node_of_part hχ rfl (hK.isComponentUnion _) (he _) h2
  have hb : e b.1 = ⟨(e a.1).1, b'⟩ := (e.symm_apply_eq.1 (node.injective (by
    rw [← hnode, Equiv.apply_symm_apply]
    exact hb))).symm
  refine ⟨b', hb, fun h2 => D.pair_ne (.inl a) (h.trans (congrArg Sum.inl ?_)), hb'⟩
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  exact Prod.ext (e.injective (hb.trans (Sigma.ext rfl (heq_of_eq h3.symm)))) h4.symm

variable {S : ∀ i, Fin (Nat.card {v // C.node v ⊆ K i}) →
    GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
  {ends₂ : ∀ i a, Fin (S i a).numLeaves ⊕ Fin (S i a).numDiskLeaves ⊕
    Fin (S i a).numNodes × Fin 3 ≃ Fin (S i a).numEdges × Bool}
  {χ₂ : ∀ i a, Fin (S i a).numLeaves ⊕ Fin (S i a).numDiskLeaves ⊕ Fin (S i a).numNodes →
    ℝ × ℂ → P.space.carrier} {leafAt : ∀ i a, Fin 3 → Fin (S i a).numLeaves}
  {k : Bool → Circle → Space}

/-- The leaf at an edge of the diagram bounds a disc off the cores of the leaves at other edges. -/
theorem exists_disc_of_pair
    (hχ : IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ)
    (hpair : ∀ x, (ends (halfEdgePlace node leaf x)).1 =
      (ends (halfEdgePlace node leaf (D.pair x))).1) (hK : AreComponents C.carrier K)
    (he : ∀ i x, ends (partPlace (inside C.leaf (K i)) (inside C.diskLeaf (K i))
      (inside C.node (K i)) x) = (inside C.edge (K i) (ends₁ i x).1, (ends₁ i x).2))
    (hS : ∀ i a, (S i a).carrier ⊆ ⋃ c, partChart C (K i) χ c '' chartDomain c)
    (h : ∀ i, IsCutAtlas k (ends₁ i) (partChart C (K i) χ) (S i) (ends₂ i) (χ₂ i) (leafAt i))
    (hnode : ∀ v, inside C.node (K (e v).1) (e v).2 = node v) {a b : Fin n × Fin 3}
    (hab : D.pair (.inl a) = .inl b) : ∃ d : C(closedBall (0 : ℂ) 1, P.space.carrier),
      (∀ z : Circle, d ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ =
        χ₂ (e a.1).1 (e a.1).2 (.inl (leafAt (e a.1).1 (e a.1).2 a.2)) (0, (z : ℂ))) ∧
      ∀ s : Fin n × Fin 3, s ≠ a → s ≠ b → ∀ w (z : Circle), d w ≠
        χ₂ (e s.1).1 (e s.1).2 (.inl (leafAt (e s.1).1 (e s.1).2 s.2)) (0, (z : ℂ)) := by
  obtain ⟨b', hb, hne, e2⟩ := exists_node_of_pair hχ hpair hK he hnode hab
  obtain ⟨d, h1, h2, h3⟩ := (h _).disc_edge _ (b', b.2) hne e2
  refine ⟨d, h1, fun s hsa hsb w z => ?_⟩
  have key : ∀ y : Σ i, Fin (Nat.card {v // C.node v ⊆ K i}), (y, s.2) ≠ (e a.1, a.2) →
      (y, s.2) ≠ (e b.1, b.2) → d w ≠ χ₂ y.1 y.2 (.inl (leafAt y.1 y.2 s.2)) (0, (z : ℂ)) := by
    rintro ⟨j, c⟩ hya hyb
    rcases eq_or_ne j (e a.1).1 with rfl | hj
    · refine h3 (c, s.2) (fun e1 => hya ?_) (fun e1 => hyb ?_) w z
      · obtain ⟨rfl, e3⟩ := Prod.ext_iff.1 e1
        exact Prod.ext rfl e3
      · obtain ⟨rfl, e3⟩ := Prod.ext_iff.1 e1
        exact Prod.ext hb.symm e3
    · exact fun e1 => disjoint_left.1 (disjoint_charts hχ rfl (hK.isComponentUnion j)
        (hK.isComponentUnion _) (disjoint_left.2 fun z hz hz' => hj (hK.eq_of_mem hz hz')))
        (hS j c ((S j c).leaf_subset_carrier _ (core_mem_leaf ((h j).isAtlas c) _ z))) (e1 ▸ h2 w)
  exact key (e s.1) (fun e1 => hsa (Prod.ext (e.injective (congrArg Prod.fst e1))
    (Prod.ext_iff.1 e1).2)) fun e1 => hsb (Prod.ext (e.injective (congrArg Prod.fst e1))
      (Prod.ext_iff.1 e1).2)

/-- **The Y-graphs into which the components of a topological realisation are cut are linked as the
diagram.** -/
theorem isLinkedFamily_of_isCutAtlas (hD : D.LegsOnVertices)
    (hχ : IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ)
    (hpair : ∀ x, (ends (halfEdgePlace node leaf x)).1 =
      (ends (halfEdgePlace node leaf (D.pair x))).1)
    (hpush : ∃ (c : modelSurface g f × ℝ → M.carrier) (d : Fin m → ℝ),
      IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ (∀ x, c (x, 0) = M.param x) ∧
      Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
      ∀ l, IsPushOff P c (d l) (colourCurve (col l)) (χ (.inl (leaf l))))
    (hK : AreComponents C.carrier K)
    (he : ∀ i x, ends (partPlace (inside C.leaf (K i)) (inside C.diskLeaf (K i))
      (inside C.node (K i)) x) = (inside C.edge (K i) (ends₁ i x).1, (ends₁ i x).2))
    (hY : ∀ i a, (S i a).IsYGraph)
    (hS : ∀ i a, (S i a).carrier ⊆ ⋃ c, partChart C (K i) χ c '' chartDomain c)
    (hd : Pairwise fun y z : Σ i, Fin (Nat.card {v // C.node v ⊆ K i}) =>
      Disjoint (S y.1 y.2).carrier (S z.1 z.2).carrier)
    (h : ∀ i, IsCutAtlas k (ends₁ i) (partChart C (K i) χ) (S i) (ends₂ i) (χ₂ i) (leafAt i))
    (hnode : ∀ v, inside C.node (K (e v).1) (e v).2 = node v) :
    IsLinkedFamily k D col P (fun v => S (e v).1 (e v).2) (fun v => ends₂ (e v).1 (e v).2)
      (fun v => χ₂ (e v).1 (e v).2) (fun v => leafAt (e v).1 (e v).2)
      fun l => χ (.inl (leaf l)) := by
  refine
    { legsOnVertices := hD
      isYGraph := fun v => hY _ _
      disjoint := fun v w hvw => hd (e.injective.ne hvw)
      isAtlas := fun v => (h _).isAtlas _
      bijective_leafAt := fun v => (h _).bijective_leafAt _
      ends_leafAt := fun v => (h _).ends_leafAt _
      exists_isPushOff := hpush
      continuousOn_leg := fun l => (hχ.1 (.inl (leaf l))).continuousOn.comp
        (by fun_prop) fun ζ hζ => mem_leafDomain hζ
      leg_inj := fun l l' ζ ζ' hζ hζ' h => ?_
      core_leg := fun v i l hl => ?_
      parallel_leg := fun v i l hl => ?_
      core_edge := fun a b hab => ?_
      disc_edge := fun a b hab => exists_disc_of_pair hχ hpair hK he hS h hnode hab }
  · obtain ⟨h1, h2⟩ := eq_of_leafChart_eq hχ (mem_leafDomain hζ) (mem_leafDomain hζ') hζ'.2 h
    exact ⟨leaf.injective h1, congrArg Prod.snd h2⟩
  · obtain ⟨l', e1, e2⟩ := exists_leaf_of_pair hχ hpair hK he hnode hl
    rw [← e1]
    exact (h _).core_leaf _ i l' e2
  · obtain ⟨l', e1, e2⟩ := exists_leaf_of_pair hχ hpair hK he hnode hl
    obtain ⟨H, hH, h1, h2, h3⟩ := (h _).parallel_leaf _ i l' e2
    refine ⟨H, hH, h1, by rw [← e1]; exact h2, fun t ht z l₀ z₀ e3 => ?_⟩
    obtain ⟨q, hq, hq', e4⟩ := h3 t ht z
    have hz : ‖(z₀ : ℂ)‖ ∈ Icc (1 : ℝ) (3 / 2) := by norm_num [Circle.norm_coe]
    obtain ⟨-, rfl⟩ := eq_of_leafChart_eq hχ hq (mem_leafDomain hz) hz.2 (e4.symm.trans e3)
    exact hq' ⟨rfl, Circle.norm_coe _⟩
  · obtain ⟨b', hb, hne, e2⟩ := exists_node_of_pair hχ hpair hK he hnode hab
    rw [hb]
    exact (h _).core_edge _ (b', b.2) hne e2

end Slots

/-- **Fission of a topological realisation, component by component**: if every connected clasper can
be cut with the loops `k`, beside all surgeries made away from it, then a topological realisation of
a diagram has a bracket, and up to a sign it is that of Y-graphs linked as the diagram. -/
theorem exists_isLinkedFamily {k : Bool → Circle → Space}
    (hcut : ∀ (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier)
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier),
      IsConnected G.carrier → G.IsAllowable →
      IsAtlas P.space.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ →
      (∀ x t w, ‖w‖ ≤ 1 →
        κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) →
      ∃ S V θ ends' χ' leafAt, IsFissionBeside P (⋃ c, χ c '' chartDomain c) κ S V θ ∧
        IsCutAtlas k ends χ S ends' χ' leafAt)
    (hC : IsTopologicalRealisation D col P C) (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) :
    ∃ S ends χ leafAt leg x, IsLinkedFamily k D col P S ends χ leafAt leg ∧
      IsClasperBracket M₀ P C x ∧
      IsSurgeryBracket M₀ P S ((-1 : ℚ) ^ (n + Nat.card (ConnectedComponents C.carrier)) • x) := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hA := isAllowable_of_isTopologicalRealisation hC
  have := finite_components hA
  obtain ⟨K, hK⟩ := exists_areComponents C.carrier
  obtain ⟨node, ends, χ, hD, h0, hχ, leaf, c', d, hpair, hpush⟩ := hC
  let κ : Fin C.numEdges × Bool → ℝ × ℂ → P.space.carrier := fun z p =>
    χ (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := fun x t w _ => by
    simp only [κ, Equiv.symm_apply_apply]
  choose ends₁ he using fun i => exists_partEnds hχ rfl (hK.isComponentUnion i)
  let G := fun i => part C (K i) (hK.isComponentUnion i)
  let κ₁ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier := fun i x =>
    κ (inside C.edge (K i) x.1, x.2)
  have hG : ∀ i, IsConnected (G i).carrier ∧ (G i).IsAllowable := isAllowable_part hA hK
  have hχ₁ : ∀ i, IsAtlas P.space.orientation ∅ (G i).leaf (G i).diskLeaf (G i).node (G i).edge
      (ends₁ i) (fun _ => false) (partChart C (K i) χ) := fun i =>
    ClasperComponents.IsAtlas.part hχ (inside_injective _ _) (inside_injective _ _)
      (inside_injective _ _) (inside_injective _ _) (he i)
  have hκ₁ : ∀ i x t w, ‖w‖ ≤ 1 → κ₁ i (ends₁ i x) (t, w) =
      partChart C (K i) χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := fun i =>
    (part_charts hκ (he i)).2
  choose S V θ ends₂ χ₂ leafAt hS hcutA using fun i =>
    hcut (G i) (ends₁ i) (partChart C (K i) χ) (κ₁ i) (hG i).1 (hG i).2 (hχ₁ i) (hκ₁ i)
  let U : Fin (Nat.card (ConnectedComponents C.carrier)) → Set P.space.carrier := fun i =>
    ⋃ c, partChart C (K i) χ c '' chartDomain c
  have hU : ∀ i, (G i).IsSurgeryTube (U i) (κ₁ i) := fun i => ⟨ends₁ i, _, _, hχ₁ i, rfl, hκ₁ i⟩
  have hUd : Pairwise fun i j => Disjoint (U i) (U j) := fun i j hij =>
    disjoint_charts hχ rfl (hK.isComponentUnion i) (hK.isComponentUnion j)
      (disjoint_left.2 fun z hz hz' => hij (hK.eq_of_mem hz hz'))
  have hV : Pairwise fun y z : Σ i, Fin (G i).numNodes => Disjoint (V y.1 y.2) (V z.1 z.2) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hyz
    rcases eq_or_ne i j with rfl | hij
    · exact (hS i).disjoint fun e => hyz (congrArg (Sigma.mk i) e)
    · exact (hUd hij).mono ((hS i).subset a) ((hS j).subset b)
  have hsub : ∀ i a, (S i a).carrier ⊆ V i a := fun i a =>
    ((hS i).isSurgeryTube a).carrier_subset_tube
  choose R W hR using exists_isSurgeryAlong_yGraphClass c hM (H := G)
    (fun i => ⟨(hG i).1, (hG i).2, hU i⟩) hUd
  refine ⟨_, _, _, _, _, _, isLinkedFamily_of_isCutAtlas hD hχ hpair ⟨c', d, hpush⟩ hK he
      (fun i => (hS i).isYGraph) (fun i a => (hsub i a).trans ((hS i).subset a))
      (fun y z hyz => (hV hyz).mono (hsub _ _) (hsub _ _)) hcutA
      (e := node.trans (partNode hK).symm) fun v => (partNode hK).apply_symm_apply (node v),
    (isClasperBracket_iff_part c hM hA hK).2
      ⟨U, κ₁, R, W, fun i => ⟨(hG i).1, (hG i).2, hU i⟩, hUd, hR, rfl⟩,
    isSurgeryBracket_of_blocks (fun i => (hG i).2.numNodes_pos (hG i).1.nonempty)
      (node.trans (partNode hK).symm) (S := fun y => S y.1 y.2) (V := fun y => V y.1 y.2)
      (θ := fun y => θ y.1 y.2) (fun y => ⟨(hS y.1).isYGraph y.2, (hS y.1).isSurgeryTube y.2⟩)
      hV (fun p => (hR p).1) fun q => isSurgeryAlong_split hUd (fun i => (hU i).isFramedTubes)
        (fun i x q hq => (hU i).apply_mem x q.1 (mem_closedBall_zero_iff.1 hq.2)) hS q (hR _).2⟩

end FurtherTheorems.LMOFunctor

end
