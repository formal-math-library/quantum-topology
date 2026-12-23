/-
Configurations of a volume read on the graph of the nodes of two loops.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Neighbourhood
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection

/-!
# Configurations on the graph of two loops

A configuration of a volume that holds the sites of two plaquettes gives one of the graph on the
nodes of their loops: its labels on the edges of the lattice and its states at the nodes in the
first copy, the vacuum inside the second. Near either loop it is the configuration that the patch
of that plaquette shows.

## Main definitions

* `FurtherTheory.WalkerWang.TwoLoops.graphConfig`: the configuration on the graph.
* `FurtherTheory.WalkerWang.TwoLoops.IsAdmissibleOnNodes`: admissibility at all the nodes.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.dartLabel_graphConfig_loopDart`: it shows what a patch shows.
* `FurtherTheory.WalkerWang.TwoLoops.exists_graphConfig_eq`: configurations of the graph that keep
  the second copy come from the volume.
-/

open CombinatorialMapB LatticeConjectures

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang Quantum.Lattice

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {pl : Bool → Plaquette} {Λ : Finset Site}

open scoped Classical in
/-- The label of the edge of a dart: that of the edge of the lattice, and the vacuum inside the
second copy. -/
noncomputable def edgeValue (S : HalfSpaceLattice) (T : FusionTheory M) (pl : Bool → Plaquette)
    (c : ∀ y : Λ, Fin (localDim T y)) (d : NodeGraph.Dart (loopNodes S pl)) : M :=
  if d.1 = true ∧ ∃ q, q ≠ d.2 ∧ NodeGraph.latticeEdge S q = NodeGraph.latticeEdge S d.2 then T.one
  else flowLabel S T c (NodeGraph.latticeEdge S d.2)

/-- In the first copy it is the label of the edge of the lattice. -/
theorem edgeValue_false (c : ∀ y : Λ, Fin (localDim T y)) (p : loopNodes S pl × Fin 3) :
    edgeValue S T pl c (false, p) = flowLabel S T c (NodeGraph.latticeEdge S p) :=
  if_neg fun h => Bool.noConfusion h.1

/-- The two ends of an edge give one label. -/
theorem edgeValue_flipFun (c : ∀ y : Λ, Fin (localDim T y))
    (d : NodeGraph.Dart (loopNodes S pl)) :
    edgeValue S T pl c (NodeGraph.flipFun S d) = edgeValue S T pl c d := by
  obtain ⟨s, p⟩ := d
  rcases NodeGraph.flipFun_cases (S := S) (s, p) with ⟨q, hq, hq'⟩ | h
  · rw [NodeGraph.flipFun_of_eq hq' hq]
    cases s
    · rw [edgeValue_false, edgeValue_false, hq']
    · simp only [edgeValue]
      rw [if_pos ⟨trivial, p, hq.symm, hq'.symm⟩, if_pos ⟨trivial, q, hq, hq'⟩]
  · rw [NodeGraph.flipFun_of_forall_ne h]
    have hn : ∀ t, edgeValue S T pl c (t, p) = flowLabel S T c (NodeGraph.latticeEdge S p) :=
      fun t => if_neg fun ⟨_, q, hq, hq'⟩ => h q hq hq'
    rw [hn, hn]

/-- The label of a dart, read away from its vertex. -/
noncomputable def dartValue (S : HalfSpaceLattice) (T : FusionTheory M) (pl : Bool → Plaquette)
    (c : ∀ y : Λ, Fin (localDim T y)) (d : NodeGraph.Dart (loopNodes S pl)) : M :=
  if NodeGraph.isOut S d then edgeValue S T pl c d else T.dual (edgeValue S T pl c d)

/-- The labels of the two ends of an edge are dual. -/
theorem dartValue_flip (c : ∀ y : Λ, Fin (localDim T y)) (d : NodeGraph.Dart (loopNodes S pl)) :
    dartValue S T pl c ((NodeGraph.map S (loopNodes S pl)).flip d) =
      T.dual (dartValue S T pl c d) := by
  rw [NodeGraph.map_flip_apply, dartValue, dartValue, NodeGraph.isOut_flipFun, edgeValue_flipFun]
  cases NodeGraph.isOut S d <;> simp [T.dual_dual]

/-- A configuration of the volume on the graph of the two loops. -/
noncomputable def graphConfig (S : HalfSpaceLattice) (T : FusionTheory M) (pl : Bool → Plaquette)
    (c : ∀ y : Λ, Fin (localDim T y)) :
    (y : NodeGraph.Edge S (loopNodes S pl) ⊕ (Bool × loopNodes S pl)) →
      T.SiteBasis (NodeGraph.map S (loopNodes S pl)) y
  | Sum.inl _ =>
    ⟨fun d => dartValue S T pl c d.1, fun d => dartValue_flip c d.1⟩
  | Sum.inr (false, x) =>
    match nodeState T c x.1 with
    | some s => if h : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1) then some ⟨s, h⟩ else none
    | none => none
  | Sum.inr (true, _) => none

/-- The label of a dart on the graph. -/
theorem dartLabel_graphConfig (c : ∀ y : Λ, Fin (localDim T y))
    (d : NodeGraph.Dart (loopNodes S pl)) :
    T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c) d =
      if NodeGraph.isOut S d then edgeValue S T pl c d else T.dual (edgeValue S T pl c d) :=
  rfl

/-- The value at a node in the first copy. -/
theorem graphConfig_node (c : ∀ y : Λ, Fin (localDim T y)) (x : loopNodes S pl)
    {s : Σ a b c, T.V a b c} (hs : nodeState T c x.1 = some s) :
    graphConfig S T pl c (Sum.inr (false, x)) =
      if h : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1) then some ⟨s, h⟩ else none := by
  simp only [graphConfig, hs]
  rfl

/-- A site at a node of a loop is a site of its plaquette. -/
theorem nodeSites_subset_plaquetteSites (P : Plaquette) (i : Fin (loopLength S P)) :
    nodeSites S (visit S P i).node ⊆ plaquetteSites S P :=
  Finset.subset_biUnion_of_mem (fun i => nodeSites S (visit S P i).node) (Finset.mem_univ i)

/-- A site of a plaquette is a site at a node of its loop. -/
theorem exists_nodeSites_of_mem {P : Plaquette} {s : Site} (hs : s ∈ plaquetteSites S P) :
    ∃ i, s ∈ nodeSites S (visit S P i).node := by
  simpa [plaquetteSites] using hs

/-- The sites of both plaquettes lie in the volume. -/
abbrev Holds (S : HalfSpaceLattice) (pl : Bool → Plaquette) (Λ : Finset Site) : Prop :=
  ∀ ℓ, plaquetteSites S (pl ℓ) ⊆ Λ

/-- The configuration of the sites of one plaquette. -/
noncomputable def restrict (hΛ : Holds S pl Λ) (ℓ : Bool) (c : ∀ y : Λ, Fin (localDim T y)) :
    ∀ y : plaquetteSites S (pl ℓ), Fin (localDim T y) :=
  fun y => c ⟨y, hΛ ℓ y.2⟩

/-- A node of the loops is the node of a visit. -/
theorem exists_loopNode (x : loopNodes S pl) : ∃ ℓ i, loopNode S pl ℓ i = x := by
  obtain ⟨⟨ℓ, i⟩, hi⟩ := (Set.Finite.mem_toFinset _).1 x.2
  exact ⟨ℓ, i, Subtype.ext hi⟩

/-- The edges and the node of a node of the loops lie in the volume. -/
theorem nodeSites_subset (hΛ : Holds S pl Λ) (x : loopNodes S pl) :
    nodeSites S x.1 ⊆ Λ := by
  obtain ⟨ℓ, i, rfl⟩ := exists_loopNode x
  exact (nodeSites_subset_plaquetteSites (pl ℓ) i).trans (hΛ ℓ)

/-- The edge of a dart lies in the volume. -/
theorem latticeEdge_mem (hΛ : Holds S pl Λ) (p : loopNodes S pl × Fin 3) :
    Sum.inl (NodeGraph.latticeEdge S p) ∈ Λ :=
  nodeSites_subset hΛ p.1
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ccwEnd_mem S _ _)))

/-- The labels of the sites of one plaquette are those of the volume. -/
theorem flowLabel_restrict (hΛ : Holds S pl Λ) (ℓ : Bool) (c : ∀ y : Λ, Fin (localDim T y))
    {e : HigherFusion.WalkerWang.Edge} (he : Sum.inl e ∈ plaquetteSites S (pl ℓ)) :
    flowLabel S T (restrict hΛ ℓ c) e = flowLabel S T c e := by
  simp only [flowLabel, dif_pos he, dif_pos (hΛ ℓ he), stateOn, restrict]

/-- The states of the nodes of one plaquette are those of the volume. -/
theorem nodeState_restrict (hΛ : Holds S pl Λ) (ℓ : Bool) (c : ∀ y : Λ, Fin (localDim T y))
    {x : Node} (hx : Sum.inr x ∈ plaquetteSites S (pl ℓ)) :
    nodeState T (restrict hΛ ℓ c) x = nodeState T c x := by
  simp only [nodeState, dif_pos hx, dif_pos (hΛ ℓ hx), stateOn, restrict]

/-- **Near a loop the graph shows what its patch shows.** -/
theorem dartLabel_graphConfig_loopDart (hΛ : Holds S pl Λ) (ℓ : Bool)
    (c : ∀ y : Λ, Fin (localDim T y)) {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false) :
    T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c) (loopDart S pl ℓ d) =
      T.dartLabel (Patch.prism (visitOri S (pl ℓ)))
        (patchConfig S T (pl ℓ) (restrict hΛ ℓ c)) d := by
  obtain ⟨s, i, j⟩ := d
  obtain rfl : s = false := hd
  have he : NodeGraph.latticeEdge S (loopNode S pl ℓ i, visitSlot S (pl ℓ) i j) =
      endEdge (visit S (pl ℓ) i).node (slotEnd S (pl ℓ) i j) := by
    simp only [NodeGraph.latticeEdge, loopNode, ccwEnd_visitSlot]
  have ho : NodeGraph.isOut S (loopDart S pl ℓ (false, i, j)) =
      S.leaves (slotEnd S (pl ℓ) i j) := by
    simp [NodeGraph.isOut, NodeGraph.leavesAt, loopDart, loopNode, ccwEnd_visitSlot]
  rw [dartLabel_patchConfig, dartLabel_graphConfig, ho,
    flowLabel_restrict hΛ ℓ c (endEdge_mem_plaquetteSites _ _ (slotEnd_mem _ _ _))]
  simp only [loopDart, edgeValue_false, he]

/-- At a node of a loop the graph shows the value that its patch shows. -/
theorem graphConfig_loopNode (hΛ : Holds S pl Λ) (ℓ : Bool) (c : ∀ y : Λ, Fin (localDim T y))
    (i : Fin (loopLength S (pl ℓ))) :
    graphConfig S T pl c (Sum.inr (false, loopNode S pl ℓ i)) =
      patchConfig S T (pl ℓ) (restrict hΛ ℓ c) (Sum.inr (false, i)) := by
  have h := nodeState_restrict hΛ ℓ c (node_mem_plaquetteSites (pl ℓ) i)
  simp only [graphConfig, patchConfig, h]
  rfl

/-- Admissibility at every node of the loops. -/
def IsAdmissibleOnNodes (S : HalfSpaceLattice) (T : FusionTheory M) (pl : Bool → Plaquette)
    (c : ∀ y : Λ, Fin (localDim T y)) : Prop :=
  ∀ x : loopNodes S pl, HigherFusion.WalkerWang.IsAdmissibleAt S T c x.1

/-- Admissibility at the node of a visit is that of the sites of its plaquette. -/
theorem isAdmissibleAt_restrict (hΛ : Holds S pl Λ) (ℓ : Bool) (c : ∀ y : Λ, Fin (localDim T y))
    (i : Fin (loopLength S (pl ℓ))) :
    HigherFusion.WalkerWang.IsAdmissibleAt S T (restrict hΛ ℓ c) (visit S (pl ℓ) i).node ↔
      HigherFusion.WalkerWang.IsAdmissibleAt S T c (visit S (pl ℓ) i).node :=
  isAdmissibleAt_congr (nodeSites_subset_plaquetteSites (pl ℓ) i)
    (nodeSites_subset hΛ (loopNode S pl ℓ i)) fun _ _ => rfl

variable {corner : loopNodes S pl → Fin 3 → Bool}

/-- At the root of a visit the graph and the patch show the same three labels. -/
theorem stateLabels_graphConfig (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    (c : ∀ y : Λ, Fin (localDim T y)) {ℓ : Bool} {i : Fin (loopLength S (pl ℓ))} {j : Fin 3}
    (hmem : ∀ k, (Patch.prism (visitOri S (pl ℓ))).vert (false, i, k) ∈
      (plaquetteLoop S (pl ℓ)).plaquetteVertices ()) :
    T.stateLabels (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1
      (graphConfig S T pl c) (loopDart S pl ℓ (false, i, j)) =
        T.stateLabels (Patch.prism (visitOri S (pl ℓ))) (patchBranching S (pl ℓ)).1
          (patchConfig S T (pl ℓ) (restrict hΛ ℓ c)) (false, i, j) := by
  have hl := fun k => dartLabel_graphConfig_loopDart (T := T) hΛ ℓ c
    (d := (false, i, k)) rfl
  have hrot : ∀ k, (NodeGraph.map S (loopNodes S pl)).rot (loopDart S pl ℓ (false, i, k)) =
      loopDart S pl ℓ (false, i, Patch.succSlot (visitOri S (pl ℓ) i) k) := fun k =>
    rot_loopDart (d := (false, i, k)) rfl
  have hrot' : ∀ k, (Patch.prism (visitOri S (pl ℓ))).rot (false, i, k) =
      (false, i, Patch.succSlot (visitOri S (pl ℓ) i) k) := fun _ => rfl
  have hiso : (NodeGraph.map S (loopNodes S pl)).IsRoot NodeGraph.branching.1
        (loopDart S pl ℓ (false, i, j)) ↔
      (Patch.prism (visitOri S (pl ℓ))).IsRoot (patchBranching S (pl ℓ)).1 (false, i, j) :=
    (curveMap h ℓ).isRoot_iff (hmem j)
  simp only [FusionTheory.stateLabels, hrot, hrot', hiso,
    branching_loopDart (d := (false, i, j)) rfl, hl]

/-- **Admissibility at a node, read on the graph.** -/
theorem isAdmissibleAt_iff_graph (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    (c : ∀ y : Λ, Fin (localDim T y)) {x : loopNodes S pl} {r : NodeGraph.Dart (loopNodes S pl)}
    (hr : (NodeGraph.map S (loopNodes S pl)).vert r = (false, x))
    (hroot : (NodeGraph.map S (loopNodes S pl)).IsRoot NodeGraph.branching.1 r) :
    HigherFusion.WalkerWang.IsAdmissibleAt S T c x.1 ↔
      ∃ s, nodeState T c x.1 = some s ∧ (s.1, s.2.1, s.2.2.1) =
        T.stateLabels (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1
          (graphConfig S T pl c) r := by
  obtain ⟨ℓ, i, rfl⟩ := exists_loopNode x
  obtain ⟨j, hj, -⟩ := exists_root_slot (S := S) (pl ℓ) i
  have hmem : ∀ k, (Patch.prism (visitOri S (pl ℓ))).vert (false, i, k) ∈
      (plaquetteLoop S (pl ℓ)).plaquetteVertices () := fun k =>
    (plaquetteVertices_plaquetteLoop (pl ℓ) _).2 rfl
  have hrj : r = loopDart S pl ℓ (false, i, j) :=
    NodeGraph.branching.2.isRoot_unique NodeGraph.isTrivalent_map (hr.trans (by rfl)) hroot
      (((curveMap h ℓ).isRoot_iff (hmem j)).2 hj)
  subst hrj
  change HigherFusion.WalkerWang.IsAdmissibleAt S T c (visit S (pl ℓ) i).node ↔ _
  rw [← isAdmissibleAt_restrict hΛ ℓ c i, isAdmissibleAt_iff_stateLabels (pl ℓ) _ i hj,
    nodeState_restrict hΛ ℓ c (node_mem_plaquetteSites (pl ℓ) i)]
  have hsl := stateLabels_graphConfig (T := T) h hΛ c (j := j) hmem
  rw [hsl]
  rfl

/-- Two admissible configurations with one configuration on the graph have one state at a node. -/
theorem nodeState_eq_of_graphConfig (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    {c c' : ∀ y : Λ, Fin (localDim T y)} (hc : IsAdmissibleOnNodes S T pl c)
    (hc' : IsAdmissibleOnNodes S T pl c') {x : loopNodes S pl}
    (hlab : ∀ k, T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c)
        (false, x, k) =
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c') (false, x, k))
    (hsite : graphConfig S T pl c (Sum.inr (false, x)) =
      graphConfig S T pl c' (Sum.inr (false, x))) :
    c ⟨Sum.inr x.1, nodeSites_subset hΛ x (Finset.mem_insert_self _ _)⟩ =
      c' ⟨Sum.inr x.1, nodeSites_subset hΛ x (Finset.mem_insert_self _ _)⟩ := by
  obtain ⟨r, ⟨hr, hroot⟩, -⟩ :=
    NodeGraph.branching.2.existsUnique_isRoot NodeGraph.isTrivalent_map (false, x)
  obtain ⟨s, hs, hs'⟩ := (isAdmissibleAt_iff_graph h hΛ c hr hroot).1 (hc x)
  obtain ⟨t, ht, ht'⟩ := (isAdmissibleAt_iff_graph h hΛ c' hr hroot).1 (hc' x)
  have hv : ∀ d, (NodeGraph.map S (loopNodes S pl)).vert d = (false, x) →
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c) d =
        T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c') d := by
    rintro ⟨b, y, k⟩ hd
    obtain ⟨rfl, rfl⟩ : b = false ∧ y = x := ⟨congrArg Prod.fst hd, congrArg Prod.snd hd⟩
    exact hlab k
  have h₁ := (NodeGraph.map S (loopNodes S pl)).vert_rot_apply r
  have h₂ := ((NodeGraph.map S (loopNodes S pl)).vert_rot_apply _).trans h₁
  have hsl : T.stateLabels (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1
      (graphConfig S T pl c) r = T.stateLabels (NodeGraph.map S (loopNodes S pl))
        NodeGraph.branching.1 (graphConfig S T pl c') r := by
    simp only [FusionTheory.stateLabels, hv r hr, hv _ (h₁.trans hr), hv _ (h₂.trans hr)]
  rw [hsl, ← ht'] at hs'
  have hst : s = t := by
    rw [graphConfig_node c x hs, graphConfig_node c' x ht] at hsite
    obtain ⟨a, b, e, ψ⟩ := s
    obtain ⟨a', b', e', ψ'⟩ := t
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    by_cases h1 : 1 < Fintype.card (T.V a b e)
    · rw [dif_pos h1, dif_pos h1] at hsite
      exact congrArg Subtype.val (Option.some_injective _ hsite)
    · have : Subsingleton (T.V a b e) := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 h1)
      rw [Subsingleton.elim ψ ψ']
  have hx : Sum.inr x.1 ∈ Λ := nodeSites_subset hΛ x (Finset.mem_insert_self _ _)
  rw [nodeState, dif_pos hx] at hs ht
  exact (Fintype.equivFin _).symm.injective
    (Option.some_injective _ (hs.trans ((congrArg some hst).trans ht.symm)))

/-- Equal labels of a dart in the first copy are equal labels of its edge in the lattice. -/
theorem flowLabel_eq_of_dartLabel_eq {c c' : ∀ y : Λ, Fin (localDim T y)}
    {p : loopNodes S pl × Fin 3}
    (h : T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c) (false, p) =
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c') (false, p)) :
    flowLabel S T c (NodeGraph.latticeEdge S p) = flowLabel S T c' (NodeGraph.latticeEdge S p) := by
  simp only [dartLabel_graphConfig, edgeValue_false] at h
  split_ifs at h
  · exact h
  · simpa only [T.dual_dual] using congrArg T.dual h

/-- The sites of the nodes of the loops. -/
noncomputable def nodesSites (S : HalfSpaceLattice) (pl : Bool → Plaquette) : Finset Site :=
  Finset.univ.biUnion fun x : loopNodes S pl => nodeSites S x.1

/-- A site of the nodes is a site at one of them. -/
theorem mem_nodesSites {s : Site} :
    s ∈ nodesSites S pl ↔ ∃ x : loopNodes S pl, s ∈ nodeSites S x.1 := by
  simp only [nodesSites, Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- The sites of either plaquette are sites of the nodes. -/
theorem plaquetteSites_subset (ℓ : Bool) : plaquetteSites S (pl ℓ) ⊆ nodesSites S pl := by
  intro s hs
  obtain ⟨i, hi⟩ := exists_nodeSites_of_mem hs
  exact mem_nodesSites.2 ⟨loopNode S pl ℓ i, hi⟩

/-- A site of the nodes is a node of the loops or the edge of a dart. -/
theorem mem_nodesSites_cases {s : Site} (hs : s ∈ nodesSites S pl) :
    (∃ x : loopNodes S pl, s = Sum.inr x.1) ∨
      ∃ p : loopNodes S pl × Fin 3, s = Sum.inl (NodeGraph.latticeEdge S p) := by
  obtain ⟨x, hx⟩ := mem_nodesSites.1 hs
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Or.inl ⟨x, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, rfl⟩ := exists_ccwEnd S he
    exact Or.inr ⟨(x, k), rfl⟩

/-- **The graph tells admissible configurations apart.** -/
theorem graphConfig_injOn (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    {c c' : ∀ y : Λ, Fin (localDim T y)} (hc : IsAdmissibleOnNodes S T pl c)
    (hc' : IsAdmissibleOnNodes S T pl c')
    (hout : ∀ y : Λ, (y : Site) ∉ nodesSites S pl → c y = c' y)
    (heq : graphConfig S T pl c = graphConfig S T pl c') : c = c' := by
  funext ⟨s, hs⟩
  by_cases hmem : s ∈ nodesSites S pl
  · rcases mem_nodesSites_cases hmem with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact nodeState_eq_of_graphConfig h hΛ hc hc' (fun k => by rw [heq]) (by rw [heq])
    · exact apply_eq_of_flowLabel_eq (S := S) hs (flowLabel_eq_of_dartLabel_eq (by rw [heq]))
  · exact hout ⟨s, hs⟩ hmem

/-- The states at the sites: given labels on the edges at the nodes of the loops and given
states at these nodes. -/
noncomputable def relabelled (S : HalfSpaceLattice) (T : FusionTheory M) (pl : Bool → Plaquette)
    (lab : loopNodes S pl × Fin 3 → M) (x : loopNodes S pl → Σ a b c, T.V a b c) :
    ∀ y : Site, SiteState T y → SiteState T y
  | Sum.inl e, old =>
    open scoped Classical in
    if hp : ∃ p, e = NodeGraph.latticeEdge (N := loopNodes S pl) S p then
      (if S.forward e then lab hp.choose else T.dual (lab hp.choose))
    else old
  | Sum.inr y, old =>
    open scoped Classical in
    if hy : y ∈ loopNodes S pl then x ⟨y, hy⟩ else old

/-- A volume configuration with given labels and states on the nodes of the loops, the rest
unchanged. -/
theorem exists_relabelled (hΛ : Holds S pl Λ) (c : ∀ y : Λ, Fin (localDim T y))
    (lab : loopNodes S pl × Fin 3 → M)
    (hlab : ∀ p q, NodeGraph.latticeEdge S p = NodeGraph.latticeEdge S q → lab p = lab q)
    (x : loopNodes S pl → Σ a b c, T.V a b c) :
    ∃ m : ∀ y : Λ, Fin (localDim T y),
      (∀ p, flowLabel S T m (NodeGraph.latticeEdge S p) = lab p) ∧
      (∀ y : loopNodes S pl, nodeState T m y.1 = some (x y)) ∧
      ∀ y : Λ, (y : Site) ∉ nodesSites S pl → m y = c y := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ∀ y : Λ, Fin (localDim T y), ∀ (y : Site) (hy : y ∈ Λ),
      stateOn T m y hy = relabelled S T pl lab x y (stateOn T c y hy) :=
    ⟨fun y => Fintype.equivFin (SiteState T y) (relabelled S T pl lab x y (stateOn T c y y.2)),
      fun y hy => Equiv.symm_apply_apply _ _⟩
  refine ⟨m, fun p => ?_, fun y => ?_, ?_⟩
  · have he := latticeEdge_mem hΛ p
    have hex : ∃ q, NodeGraph.latticeEdge S p = NodeGraph.latticeEdge S q := ⟨p, rfl⟩
    rw [flowLabel_of_stateOn m he (hm _ he)]
    simp only [relabelled]
    rw [dif_pos hex, hlab _ p hex.choose_spec.symm]
    by_cases hf : S.forward (NodeGraph.latticeEdge S p) <;> simp [hf, T.dual_dual]
  · exact nodeState_of_stateOn m (nodeSites_subset hΛ y (Finset.mem_insert_self _ _))
      ((hm _ _).trans (dif_pos y.2))
  · rintro ⟨y, hy⟩ hout
    have h' : stateOn T m y hy = stateOn T c y hy := by
      rw [hm]
      rcases y with e | z
      · simp only [relabelled]
        refine dif_neg ?_
        rintro ⟨p, rfl⟩
        exact hout (mem_nodesSites.2 ⟨p.1,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ccwEnd_mem S _ _))⟩)
      · simp only [relabelled]
        refine dif_neg fun hz => ?_
        exact hout (mem_nodesSites.2 ⟨⟨z, hz⟩, Finset.mem_insert_self _ _⟩)
    exact (Fintype.equivFin _).symm.injective h'

/-- **Configurations that keep the second copy come from the volume**: a configuration of the
graph that agrees with the image of `c` in the second copy and is admissible at the nodes of the
loops is the image of an admissible configuration that agrees with `c` elsewhere. -/
theorem exists_graphConfig_eq (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    (c : ∀ y : Λ, Fin (localDim T y))
    (d : (y : NodeGraph.Edge S (loopNodes S pl) ⊕ (Bool × loopNodes S pl)) →
      T.SiteBasis (NodeGraph.map S (loopNodes S pl)) y)
    (hkeep : ∀ p q, q ≠ p → NodeGraph.latticeEdge S q = NodeGraph.latticeEdge S p →
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) d (true, p) =
        T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl c) (true, p))
    (hnone : ∀ x, d (Sum.inr (true, x)) = none)
    (hadm : ∀ x, T.IsAdmissibleAt (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1 d
      (false, x)) :
    ∃ m : ∀ y : Λ, Fin (localDim T y), IsAdmissibleOnNodes S T pl m ∧
      (∀ y : Λ, (y : Site) ∉ nodesSites S pl → m y = c y) ∧ graphConfig S T pl m = d := by
  classical
  have hstate : ∀ x : loopNodes S pl, ∃ (r : NodeGraph.Dart (loopNodes S pl))
      (s : Σ a b c, T.V a b c), (NodeGraph.map S (loopNodes S pl)).vert r = (false, x) ∧
        (NodeGraph.map S (loopNodes S pl)).IsRoot NodeGraph.branching.1 r ∧
          T.IsStateAt (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1 d r s := fun x => by
    obtain ⟨r, ⟨hr, hroot⟩, -⟩ :=
      NodeGraph.branching.2.existsUnique_isRoot NodeGraph.isTrivalent_map (false, x)
    obtain ⟨s, hs⟩ := hadm x r hr (Or.inl hroot)
    exact ⟨r, s, hr, hroot, hs⟩
  choose r s hr hroot hs using hstate
  let lab : loopNodes S pl × Fin 3 → M := fun p =>
    if NodeGraph.leavesAt S p then T.dartLabel (NodeGraph.map S (loopNodes S pl)) d (false, p)
    else T.dual (T.dartLabel (NodeGraph.map S (loopNodes S pl)) d (false, p))
  have hlab : ∀ p q, NodeGraph.latticeEdge S p = NodeGraph.latticeEdge S q → lab p = lab q := by
    intro p q hpq
    by_cases hne : q = p
    · rw [hne]
    · have hflip : (NodeGraph.map S (loopNodes S pl)).flip (false, p) = (false, q) :=
        (NodeGraph.map_flip_apply _).trans (NodeGraph.flipFun_of_eq hpq.symm hne)
      simp only [lab, ← hflip, FusionTheory.dartLabel_flip,
        NodeGraph.leavesAt_eq_not hpq (Ne.symm hne)]
      cases NodeGraph.leavesAt S p <;> simp [T.dual_dual]
  obtain ⟨m, hflow, hnode, hout⟩ := exists_relabelled hΛ c lab hlab s
  have hfirst : ∀ p, T.dartLabel (NodeGraph.map S (loopNodes S pl))
      (graphConfig S T pl m) (false, p) =
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) d (false, p) := fun p => by
    simp only [dartLabel_graphConfig, edgeValue_false, hflow, lab, NodeGraph.isOut,
      Bool.false_xor]
    cases NodeGraph.leavesAt S p <;> simp [T.dual_dual]
  have heq : graphConfig S T pl m = d := by
    funext y
    rcases y with e | ⟨_ | _, x⟩
    · refine Subtype.ext (funext ?_)
      rintro ⟨z, rfl⟩
      change T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl m) z =
        T.dartLabel (NodeGraph.map S (loopNodes S pl)) d z
      obtain ⟨t, p⟩ := z
      cases t
      · exact hfirst p
      · rcases NodeGraph.flipFun_cases (S := S) (true, p) with ⟨q, hq, hq'⟩ | hall
        · rw [hkeep p q hq hq', dartLabel_graphConfig, dartLabel_graphConfig]
          simp only [edgeValue, if_pos (show True ∧ ∃ q, q ≠ p ∧ NodeGraph.latticeEdge S q =
            NodeGraph.latticeEdge S p from ⟨trivial, q, hq, hq'⟩)]
        · have hflip : (NodeGraph.map S (loopNodes S pl)).flip (false, p) = (true, p) :=
            (NodeGraph.map_flip_apply _).trans (NodeGraph.flipFun_of_forall_ne hall)
          rw [← hflip, FusionTheory.dartLabel_flip, FusionTheory.dartLabel_flip, hfirst]
    · rw [graphConfig_node m x (hnode x)]
      have h2 := (FusionTheory.siteValue_iff (s x) _).1 (hs x).2
      rw [hr x] at h2
      exact h2.symm
    · exact (hnone x).symm
  refine ⟨m, fun x => (isAdmissibleAt_iff_graph h hΛ m (hr x) (hroot x)).2
    ⟨s x, hnode x, ?_⟩, hout, heq⟩
  rw [heq]
  exact (hs x).1

end FurtherTheory.WalkerWang.TwoLoops
