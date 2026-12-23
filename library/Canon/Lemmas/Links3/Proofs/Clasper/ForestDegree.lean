import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.TreeCompare
import Canon.Lemmas.Clasper.Forest
import Canon.Lemmas.Clasper.PieceComponents

/-!
# The degree of a forest clasper in the two chart models

A forest clasper of tree claspers and a graph clasper over boxes with the same constituents and
incidences have one degree: the least number of nodes of a component, plus one.  Only the clasper
without constituents is set apart, where the infimum of the empty family is `⊤` in one form and the
degree is `1` in the other.

## Main results

* `Published3.Links.ForestDegree.degree_eq_treeDegree`: corresponding claspers have one degree.
* `Published3.Links.ForestDegree.exists_treeDegree_eq`: every forest clasper has a corresponding
  clasper over boxes.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ForestDegree

section Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} (F : ForestClasper o γ)
  {ends : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes × Fin 3 ≃
    Fin F.numEdges × Bool}
  {twist : Fin F.numEdges → Bool}
  {χ : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes → ℝ × ℂ → M}

omit [T2Space M] in
/-- The surface of a forest clasper is the union of the surfaces of its components. -/
theorem carrier_eq_iUnion : F.carrier = ⋃ i, (F.tree i).carrier := by
  simp only [GraphClasper.carrier]
  rw [iUnion_eq_of_range_eq F.range_leaf, iUnion_eq_of_range_eq F.range_diskLeaf,
    iUnion_eq_of_range_eq F.range_node, iUnion_eq_of_range_eq F.range_edge]
  simp only [iUnion_union_distrib]

omit [T2Space M] in
/-- The surface of a component of a forest clasper lies in the surface of the forest clasper. -/
theorem carrier_tree_subset (i : Fin F.numTrees) : (F.tree i).carrier ⊆ F.carrier := by
  rw [carrier_eq_iUnion]
  exact subset_iUnion (fun i => (F.tree i).carrier) i

/-- The components of a forest clasper are the connected components of its surface. -/
theorem connectedComponentIn_eq (i : Fin F.numTrees) {x : M} (hx : x ∈ (F.tree i).carrier) :
    connectedComponentIn F.carrier x = (F.tree i).carrier := by
  have hcl : ∀ j, IsClosed (F.tree j).carrier := fun j =>
    (F.tree j).toGraphClasper.isCompact_carrier.isClosed
  refine Subset.antisymm (fun y hy => ?_)
    ((F.tree i).isTree.1.isPreconnected.subset_connectedComponentIn hx (carrier_tree_subset F i))
  have hcov : connectedComponentIn F.carrier x ⊆
      (F.tree i).carrier ∪ ⋃ j, ⋃ (_ : j ≠ i), (F.tree j).carrier := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1
      ((carrier_eq_iUnion F).subset (connectedComponentIn_subset _ _ hz))
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  by_contra hyA
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (hcl i) (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hcl j) hcov
    ⟨x, mem_connectedComponentIn (carrier_tree_subset F i hx), hx⟩
    ⟨y, hy, (hcov hy).resolve_left hyA⟩
  obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hzB
  exact disjoint_left.1 (F.pairwise_disjoint hji) hj hzA

omit [T2Space M] in
/-- The nodes of a component are the nodes of the forest clasper in its surface. -/
theorem mem_range_node_iff (i : Fin F.numTrees) {s : Set M} :
    s ∈ range (F.tree i).node ↔ s ∈ range F.node ∧ s ⊆ (F.tree i).carrier := by
  rw [F.range_node, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨i, n, rfl⟩, (F.tree i).toGraphClasper.node_subset_carrier n⟩
  · rintro ⟨⟨j, n, rfl⟩, h⟩
    obtain ⟨x, hx⟩ := (F.tree j).toGraphClasper.node_nonempty n
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (F.pairwise_disjoint hji)
        ((F.tree j).toGraphClasper.node_subset_carrier n hx) (h hx)
    exact ⟨n, rfl⟩

omit [T2Space M] in
/-- Different nodes of a graph clasper are different sets. -/
theorem injective_node (G : GraphClasper o γ) : Function.Injective G.node := fun v v' h => by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  have hx : χ (Sum.inr (Sum.inr v)) (0, 1) ∈ G.node v' := by
    rw [← h, hA.2.2.2.2.1]
    exact mem_image_of_mem _ zero_one_mem_stdDisc
  rw [hA.2.2.2.2.1] at hx
  obtain ⟨p, hp, e⟩ := hx
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ (zero_one_mem_chartDomain _)
    (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v')) hp)).1 e.symm with h' | ⟨x, -, -, -, -, -, q, hq, h', -⟩
  · exact Sum.inr.inj (Sum.inr.inj h'.1)
  · have h1 := congrArg (fun p : ℝ × ℂ => ‖p.2‖) h'
    simp only [slotRot, slotDir, norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    linarith [Complex.re_le_norm q.2, hq.2.1]

/-- The constituents that can be reached from `c` lie in the component through the centre of `c`. -/
theorem reachable_node_iff (h : IsAtlas o γ F.leaf F.diskLeaf F.node F.edge ends twist χ)
    {c : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes} {i : Fin F.numTrees}
    (hc : χ c (0, 1) ∈ (F.tree i).carrier) (n : Fin F.numNodes) :
    (incidenceGraph ends).Reachable c (Sum.inr (Sum.inr n)) ↔ F.node n ∈ range (F.tree i).node := by
  have h1 := h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inr n))
    (Or.inl (zero_one_mem_stdPiece c))
  rw [← h1, mem_range_node_iff, ← connectedComponentIn_eq F i hc]
  exact ⟨fun h => ⟨mem_range_self n, h⟩, fun h => h.2⟩

/-- The degree of a component is the number of nodes that can be reached from one of its
constituents, plus one. -/
theorem card_reachable (h : IsAtlas o γ F.leaf F.diskLeaf F.node F.edge ends twist χ)
    {c : Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes} {i : Fin F.numTrees}
    (hc : χ c (0, 1) ∈ (F.tree i).carrier) :
    Nat.card {n : Fin F.numNodes // (incidenceGraph ends).Reachable c (Sum.inr (Sum.inr n))} + 1 =
      (F.tree i).degree := by
  refine congrArg (· + 1) (Eq.trans (Nat.card_congr (Equiv.ofBijective (β := range (F.tree i).node)
    (fun n => ⟨F.node n.1, (reachable_node_iff F h hc n.1).1 n.2⟩)
    ⟨fun a b hab => ?_, fun s => ?_⟩)) ?_)
  rotate_left 2
  · rw [Nat.card_coe_set_eq, ← image_univ, ncard_image_of_injective _
      (injective_node (F.tree i).toGraphClasper), ncard_univ, Nat.card_fin]
  · exact Subtype.ext (injective_node F.toGraphClasper (congrArg Subtype.val hab))
  · obtain ⟨⟨n, hn⟩, -⟩ := (mem_range_node_iff F i).1 s.2
    exact ⟨⟨n, (reachable_node_iff F h hc n).2 (hn ▸ s.2)⟩, Subtype.ext hn⟩

/-- The degree of a forest clasper on the graph of its incidences. -/
theorem degree_eq_reachable (h : IsAtlas o γ F.leaf F.diskLeaf F.node F.edge ends twist χ) :
    F.degree = ⨅ c, ((Nat.card {n : Fin F.numNodes //
      (incidenceGraph ends).Reachable c (Sum.inr (Sum.inr n))} + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (le_iInf fun c => ?_) (le_iInf fun i => ?_)
  · have hc : χ c (0, 1) ∈ F.carrier := h.iUnion_image_stdStar.subset
      (mem_iUnion.2 ⟨c, mem_image_of_mem _ (Or.inl (zero_one_mem_stdPiece c))⟩)
    rw [carrier_eq_iUnion F] at hc
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    rw [card_reachable F h hi]
    exact iInf_le _ i
  · obtain ⟨x, hx⟩ := (F.tree i).isTree.1.nonempty
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1
      (h.iUnion_image_stdStar.superset (carrier_tree_subset F i hx))
    have hc : χ c (0, 1) ∈ (F.tree i).carrier := by
      rw [← connectedComponentIn_eq F i hx]
      refine (h.connectedComponentIn_eq c hp).superset (mem_iUnion₂.2 ⟨c, ?_,
        mem_image_of_mem _ (Or.inl (zero_one_mem_stdPiece c))⟩)
      exact SimpleGraph.Reachable.refl c
    rw [← card_reachable F h hc]
    exact iInf_le _ c

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o' : Canon.ManifoldOrientation J N} (P : Canon.GraphClasper o')
  {e : Fin P.numConstituents ≃ Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes}

/-- A forest clasper with a component has the degree of every clasper over boxes whose constituents
correspond to its own, with their kinds and incidences. -/
theorem degree_eq_treeDegree (h : IsAtlas o γ F.leaf F.diskLeaf F.node F.edge ends twist χ)
    (hn : ∀ v, P.kind v = .node ↔ ∃ n, e v = Sum.inr (Sum.inr n))
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1))
    (hF : F.numTrees ≠ 0) : F.degree = P.treeDegree := by
  have hcard : ∀ v, Nat.card {w // P.InSameComponent v w ∧ P.kind w = .node} =
      Nat.card {n : Fin F.numNodes //
        (incidenceGraph ends).Reachable (e v) (Sum.inr (Sum.inr n))} := fun v => by
    refine (Nat.card_congr (Equiv.ofBijective (fun n => ⟨e.symm (Sum.inr (Sum.inr n.1)),
      (F.inSameComponent_iff_reachable P hadj _ _).2 (by simpa using n.2),
      (hn _).2 ⟨n.1, e.apply_symm_apply _⟩⟩) ⟨fun a b hab => ?_, fun w => ?_⟩)).symm
    · simpa [Subtype.ext_iff] using hab
    · obtain ⟨n, hn'⟩ := (hn w.1).1 w.2.2
      have := (F.inSameComponent_iff_reachable P hadj _ _).1 w.2.1
      exact ⟨⟨n, hn' ▸ this⟩, Subtype.ext (by simp [← hn'])⟩
  have hne : Nonempty (Fin P.numConstituents) := by
    obtain ⟨x, hx⟩ := (F.tree ⟨0, Nat.pos_of_ne_zero hF⟩).isTree.1.nonempty
    obtain ⟨c, -⟩ := mem_iUnion.1 (h.iUnion_image_stdStar.superset (carrier_tree_subset F _ hx))
    exact ⟨e.symm c⟩
  rw [degree_eq_reachable F h, ← e.surjective.iInf_comp, Canon.GraphClasper.treeDegree]
  simp only [← hcard]
  obtain ⟨v, hv⟩ := Finite.exists_min fun v =>
    Nat.card {w // P.InSameComponent v w ∧ P.kind w = .node}
  have hmin : ⨅ v, Nat.card {w // P.InSameComponent v w ∧ P.kind w = .node} =
      Nat.card {w // P.InSameComponent v w ∧ P.kind w = .node} :=
    le_antisymm (ciInf_le (OrderBot.bddBelow _) v) (le_ciInf hv)
  rw [hmin]
  exact le_antisymm (iInf_le _ v) (le_iInf fun w => Nat.cast_le.2 (Nat.add_le_add_right (hv w) 1))

end Compare

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- Every forest clasper with a component has a corresponding clasper over boxes for the same set,
and this has its degree. -/
theorem exists_treeDegree_eq (F : ForestClasper o γ) (hF : F.numTrees ≠ 0) :
    ∃ (P : Canon.GraphClasper o.toOther)
      (e : Fin P.numConstituents ≃ Fin F.numLeaves ⊕ Fin F.numDiskLeaves ⊕ Fin F.numNodes),
      P.IsFor γ ∧ (∀ v, P.kind v = kindOf (e v)) ∧ P.numEdges = F.numEdges ∧
        F.degree = P.treeDegree := by
  obtain ⟨ends, twist, χ, h⟩ := F.exists_atlas'
  refine ⟨h.toOtherClasper ModelBridge.forthModel, constituentEquiv _ _ _,
    h.toOtherClasper_isFor _, fun _ => rfl, rfl, degree_eq_treeDegree F _ h (fun v => ?_)
      (fun v w _ => h.adjacent_toOtherClasper_iff _ v w) hF⟩
  show kindOf (constituentEquiv _ _ _ v) = _ ↔ _
  rcases constituentEquiv _ _ _ v with l | d | n <;> simp [kindOf]

end Published3.Links.ForestDegree
