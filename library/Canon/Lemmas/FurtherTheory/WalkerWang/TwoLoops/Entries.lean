/-
The entries of a plaquette term on the graph of two loops.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Configurations

/-!
# The entries of a plaquette term on the graph of two loops

Between configurations of a volume that are admissible at the nodes of the two loops and agree
off them, a plaquette term has the entry of the plaquette operator of its curve on the graph, and
that operator does not lead out of these configurations.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.entries_plaquetteOp_curves`: the entry.
* `FurtherTheory.WalkerWang.TwoLoops.exists_of_entries_ne_zero`: the range.
-/

open CombinatorialMapB LatticeConjectures LatticeConjectures.Doubling

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang Quantum.Lattice LatticeConjectures.PlaquetteCurves

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {pl : Bool → Plaquette} {Λ : Finset Site}
  {corner : loopNodes S pl → Fin 3 → Bool}

/-- The two ends of an edge lie on one edge of the lattice. -/
theorem latticeEdge_flipFun {N : Finset Node} (d : NodeGraph.Dart N) :
    NodeGraph.latticeEdge S (NodeGraph.flipFun S d).2 = NodeGraph.latticeEdge S d.2 := by
  obtain ⟨s, p⟩ := d
  rcases NodeGraph.flipFun_cases (S := S) (s, p) with ⟨q, hq, hq'⟩ | h
  · rw [NodeGraph.flipFun_of_eq hq' hq]; exact hq'
  · rw [NodeGraph.flipFun_of_forall_ne h]

/-- A loop of a patch runs along every edge of the cycle. -/
theorem exists_mem_loop_edge (P : Plaquette) (i : Fin (loopLength S P)) :
    ∃ x ∈ (plaquetteLoop S P).loop (), x.2.1 = false ∧
      (Patch.prism (visitOri S P)).edge x.1 = Sum.inl (false, i) := by
  set L := plaquetteLoop S P
  have hpos : 0 < (Patch.prism (visitOri S P)).sidePoints L.mid L.corner (false, i, 1) false
      true := by
    change 0 < (Patch.prism (visitOri S P)).sidePoints Patch.midCount
      (Patch.cornerCount (visitOri S P) fun i => S.route (visit S P i)) (false, i, 1) false true
    rw [Patch.sidePoints_eq]
    simp [Patch.onSide]
  set y : (Patch.prism (visitOri S P)).SidePoint L.mid L.corner :=
    ⟨(false, i, 1), false, true, ⟨0, hpos⟩⟩
  have hy : (Patch.prism (visitOri S P)).edge y.1 = Sum.inl (false, i) := rfl
  obtain ⟨⟨⟩, ⟨n, hn | hn⟩, -⟩ := L.cover y
  · exact ⟨y, L.mem_loop_iff_iterate.2 ⟨n, hn⟩, rfl, hy⟩
  · refine ⟨joinPoint y, L.mem_loop_iff_iterate.2 ⟨n + 1, ?_⟩, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact (congrArg L.next hn).trans (congrArg joinPoint (L.chord_chord y))
    · exact (joinPoint_sides y).2.1
    · rw [(joinPoint_sides y).1]
      exact (((Patch.prism (visitOri S P)).edge_eq_iff y.1 _).2 (Or.inr rfl)).symm.trans hy

/-- The dart of a point in the middle of an edge is at one of the two ends of an edge ahead. -/
theorem exists_edge_eq (ℓ : Bool) {d : Patch.Dart (loopLength S (pl ℓ))} (hd : d.1 = false)
    (hj : d.2.2 ≠ 2) :
    ∃ i, (Patch.prism (visitOri S (pl ℓ))).edge d = Sum.inl (false, i) ∧
      (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ d) =
        (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) := by
  obtain ⟨s, i, j⟩ := d
  obtain rfl : s = false := hd
  fin_cases j
  · refine ⟨(finRotate _).symm i, rfl, ?_⟩
    refine ((NodeGraph.map S (loopNodes S pl)).edge_eq_iff _ _).2 (Or.inr ?_)
    rw [NodeGraph.map_flip_apply]
    exact (flipFun_loopDart (d := (false, i, 0)) rfl (by decide : (0 : Fin 3) ≠ 2)).symm
  · exact ⟨i, rfl, rfl⟩
  · exact absurd rfl hj

/-- **The edges that a loop runs along** are those ahead of its visits. -/
theorem forall_loop_edge_ne_iff (h : Compatible S pl corner) (ℓ : Bool)
    (e : NodeGraph.Edge S (loopNodes S pl)) :
    (∀ x ∈ (curves h).loop ℓ, x.2.1 = false →
        (NodeGraph.map S (loopNodes S pl)).edge x.1 ≠ e) ↔
      ∀ i, (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) ≠ e := by
  rw [loop_curves h]
  constructor
  · intro H i
    obtain ⟨x, hx, hc, hxe⟩ := exists_mem_loop_edge (S := S) (pl ℓ) i
    obtain ⟨k, hk, hk'⟩ := exists_edge_eq (pl := pl) ℓ (patchPoint_spec x).1
      ((patchPoint_spec x).2 hc).2
    obtain rfl : k = i := (Prod.mk.inj (Sum.inl_injective (hk.symm.trans hxe))).2
    have h' := H _ (List.mem_map.2 ⟨x, hx, rfl⟩) ((place_side _).trans hc)
    rwa [place_fst, hk'] at h'
  · intro H y hy hc
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    have hc' : x.2.1 = false := (place_side _).symm.trans hc
    obtain ⟨k, -, hk⟩ := exists_edge_eq (pl := pl) ℓ (patchPoint_spec x).1
      ((patchPoint_spec x).2 hc').2
    rw [place_fst, hk]
    exact H k

/-- The edge ahead of a visit, on the graph and in the lattice. -/
theorem latticeEdge_loopDart (ℓ : Bool) (i : Fin (loopLength S (pl ℓ))) (k : Fin 3) :
    NodeGraph.latticeEdge S (loopDart S pl ℓ (false, i, k)).2 =
      endEdge (visit S (pl ℓ) i).node (slotEnd S (pl ℓ) i k) := by
  simp only [NodeGraph.latticeEdge, loopDart, loopNode, ccwEnd_visitSlot]

/-- A dart on the edge of a visit ahead is on that edge of the lattice. -/
theorem latticeEdge_eq_of_edge_eq {ℓ : Bool} {i : Fin (loopLength S (pl ℓ))}
    {d : NodeGraph.Dart (loopNodes S pl)}
    (hd : (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) =
      (NodeGraph.map S (loopNodes S pl)).edge d) :
    NodeGraph.latticeEdge S d.2 = endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth := by
  have hl : NodeGraph.latticeEdge S (loopDart S pl ℓ (false, i, 1)).2 =
      endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth := latticeEdge_loopDart ℓ i 1
  rcases ((NodeGraph.map S (loopNodes S pl)).edge_eq_iff _ _).1 hd with e | e
  · rw [e, hl]
  · rw [e, NodeGraph.map_flip_apply, latticeEdge_flipFun, hl]

/-- Only the two ends of the edge ahead of a visit lie on it. -/
theorem edge_eq_of_latticeEdge_eq {ℓ : Bool} {i : Fin (loopLength S (pl ℓ))}
    {p : loopNodes S pl × Fin 3}
    (hp : NodeGraph.latticeEdge S p = endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth) :
    (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) =
        (NodeGraph.map S (loopNodes S pl)).edge (false, p) ∧
      ∃ q, q ≠ p ∧ NodeGraph.latticeEdge S q = NodeGraph.latticeEdge S p := by
  set q := (loopDart S pl ℓ (false, i, 1)).2 with hq
  have hd : loopDart S pl ℓ (false, i, 1) = (false, q) := rfl
  have hl : NodeGraph.latticeEdge S q = endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth :=
    latticeEdge_loopDart ℓ i 1
  obtain ⟨r, hr, hne⟩ : ∃ r, loopDart S pl ℓ (false, finRotate _ i, 0) = (false, r) ∧
      (false, r) = NodeGraph.flipFun S (loopDart S pl ℓ (false, i, 1)) :=
    ⟨_, rfl, (flipFun_loopDart (d := (false, i, 1)) rfl (by decide : (1 : Fin 3) ≠ 2)).symm⟩
  have hqr : q ≠ r := fun e => (NodeGraph.map S (loopNodes S pl)).flip_ne (false, q)
    ((NodeGraph.map_flip_apply _).trans ((congrArg _ hd.symm).trans (hne.symm.trans (by rw [e]))))
  have hlr : NodeGraph.latticeEdge S r = NodeGraph.latticeEdge S q := by
    have := latticeEdge_flipFun (S := S) (loopDart S pl ℓ (false, i, 1))
    rwa [← hne] at this
  have hpq : p = q ∨ p = r := or_iff_not_imp_left.2 fun h =>
    NodeGraph.not_three_on_edge (hl.trans hp.symm) hlr.symm (Ne.symm h) hqr
  rcases hpq with rfl | rfl
  · exact ⟨by rw [hd], r, hqr.symm, hlr⟩
  · refine ⟨?_, q, hqr, hlr.symm⟩
    rw [hne]
    exact ((NodeGraph.map S (loopNodes S pl)).edge_eq_iff _ _).2 (Or.inr rfl)

/-- In the second copy an edge of a loop is seen as inner. -/
theorem edgeValue_true_of_forth (c : ∀ y : Λ, Fin (localDim T y)) {ℓ : Bool}
    {i : Fin (loopLength S (pl ℓ))} {p : loopNodes S pl × Fin 3}
    (hp : NodeGraph.latticeEdge S p = endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth) :
    edgeValue S T pl c (true, p) = T.one :=
  if_pos ⟨rfl, (edge_eq_of_latticeEdge_eq hp).2⟩

/-- The edge of a leg is on no edge of its loop, on the graph. -/
theorem edge_leg_ne (ℓ : Bool) (i k : Fin (loopLength S (pl ℓ))) :
    (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, k, 1)) ≠
      (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 2)) := fun h =>
  endEdge_leg_ne_forth (pl ℓ) i k
    ((latticeEdge_loopDart ℓ i 2).symm.trans (latticeEdge_eq_of_edge_eq h))

/-- On the patch a configuration keeps off the loop when the legs keep their labels. -/
theorem keepsOff_patch_iff (P : Plaquette)
    (c' c : ∀ y : plaquetteSites S P, Fin (localDim T y)) :
    KeepsOff (plaquetteLoop S P) (patchBranching S P) () (patchConfig S T P c')
        (patchConfig S T P c) ↔
      ∀ i, flowLabel S T c' (endEdge (visit S P i).node (S.leg (visit S P i))) =
        flowLabel S T c (endEdge (visit S P i).node (S.leg (visit S P i))) := by
  constructor
  · rintro ⟨H, -⟩ i
    have h' := H (Sum.inr i) (edge_ne_of_mem_plaquetteLoop P _ fun _ e => nomatch e)
    rwa [dartLabel_patchConfig_tail, dartLabel_patchConfig_tail] at h'
  · intro H
    refine ⟨fun e he => ?_, ?_⟩
    · rw [dartLabel_patchConfig_tail, dartLabel_patchConfig_tail]
      rcases e with ⟨_ | _, i⟩ | i
      · obtain ⟨x, hx, hc, hxe⟩ := exists_mem_loop_edge (S := S) P i
        exact absurd hxe (he x hx hc)
      · rfl
      · exact H i
    · rintro ⟨_ | _, i⟩ hv
      · exact absurd ((plaquetteVertices_plaquetteLoop P _).2 rfl) hv
      · rfl

/-- The configurations agree off the sites of a plaquette and at the edges of its legs. -/
def AgreeOffLoop (hΛ : Holds S pl Λ) (T : FusionTheory M) (ℓ : Bool)
    (u v : ∀ y : Λ, Fin (localDim T y)) : Prop :=
  (∀ y : Λ, (y : Site) ∉ plaquetteSites S (pl ℓ) → u y = v y) ∧
    ∀ i, flowLabel S T (restrict hΛ ℓ u)
        (endEdge (visit S (pl ℓ) i).node (S.leg (visit S (pl ℓ) i))) =
      flowLabel S T (restrict hΛ ℓ v)
        (endEdge (visit S (pl ℓ) i).node (S.leg (visit S (pl ℓ) i)))

/-- An edge off a loop keeps its label. -/
theorem AgreeOffLoop.flowLabel_eq {hΛ : Holds S pl Λ} {ℓ : Bool}
    {u v : ∀ y : Λ, Fin (localDim T y)} (H : AgreeOffLoop hΛ T ℓ u v)
    {e : HigherFusion.WalkerWang.Edge} (he : Sum.inl e ∈ Λ)
    (hne : ∀ i, e ≠ endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth) :
    flowLabel S T u e = flowLabel S T v e := by
  by_cases hmem : Sum.inl e ∈ plaquetteSites S (pl ℓ)
  · rcases mem_plaquetteSites_cases hmem with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact nomatch hi
    · exact absurd (Sum.inl_injective hi) (hne i)
    · obtain rfl := Sum.inl_injective hi
      rw [← flowLabel_restrict hΛ ℓ u hmem, ← flowLabel_restrict hΛ ℓ v hmem]
      exact H.2 i
  · simp only [flowLabel, dif_pos he, stateOn, H.1 ⟨_, he⟩ hmem]

/-- A node that a loop does not pass is no site of its plaquette. -/
theorem node_notMem_plaquetteSites {P : Plaquette} {x : Node}
    (hx : ∀ i, (visit S P i).node ≠ x) : Sum.inr x ∉ plaquetteSites S P := fun h => by
  rcases mem_plaquetteSites_cases h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hx i (Sum.inr_injective hi).symm
  · exact nomatch hi
  · exact nomatch hi

/-- An edge at a node that a loop does not pass is no edge ahead of one of its visits. -/
theorem latticeEdge_ne_forth {ℓ : Bool} {x : loopNodes S pl}
    (hx : ∀ i, (visit S (pl ℓ) i).node ≠ x.1) (k : Fin 3) (i : Fin (loopLength S (pl ℓ))) :
    NodeGraph.latticeEdge S (x, k) ≠
      endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth := fun e => by
  rcases eq_visit_of_endEdge_eq (pl ℓ) (ccwEnd_mem S x.1 k) e with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
    exact hx _ hn.symm

/-- Configurations that look the same on the graph off a loop agree off the sites of its
plaquette. -/
theorem apply_eq_of_dartLabel_eq (h : Compatible S pl corner) (hΛ : Holds S pl Λ) (ℓ : Bool)
    {u v : ∀ y : Λ, Fin (localDim T y)} (hu : IsAdmissibleOnNodes S T pl u)
    (hv : IsAdmissibleOnNodes S T pl v)
    (huv : ∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = v y)
    (hlab : ∀ d : NodeGraph.Dart (loopNodes S pl),
      (∀ i, (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) ≠
        (NodeGraph.map S (loopNodes S pl)).edge d) →
      T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl u) d =
        T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl v) d)
    (Hv : ∀ w, w ∉ (curves h).plaquetteVertices ℓ →
      graphConfig S T pl u (Sum.inr w) = graphConfig S T pl v (Sum.inr w))
    (y : Λ) (hout : (y : Site) ∉ plaquetteSites S (pl ℓ)) : u y = v y := by
  obtain ⟨s, hs⟩ := y
  replace hout : s ∉ plaquetteSites S (pl ℓ) := hout
  by_cases hmem : s ∈ nodesSites S pl
  · rcases mem_nodesSites_cases hmem with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · have hx : ∀ i, (visit S (pl ℓ) i).node ≠ x.1 := fun i e => by
        rw [← e] at hout
        exact hout (node_mem_plaquetteSites (pl ℓ) i)
      refine nodeState_eq_of_graphConfig h hΛ hu hv (x := x)
        (fun k => hlab (false, x, k) fun i e => ?_) (Hv (false, x) fun hm => ?_)
      · have hl : NodeGraph.latticeEdge S ((false, x, k) : NodeGraph.Dart (loopNodes S pl)).2 =
            endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth := latticeEdge_eq_of_edge_eq e
        exact latticeEdge_ne_forth (ℓ := ℓ) hx k i hl
      · obtain ⟨-, i, hi⟩ := (mem_plaquetteVertices_curves h ℓ _).1 hm
        exact hx i (congrArg Subtype.val hi)
    · refine apply_eq_of_flowLabel_eq (S := S) hs
        (flowLabel_eq_of_dartLabel_eq (p := p) (hlab (false, p) fun i e => hout ?_))
      have hl : NodeGraph.latticeEdge S p =
          endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth :=
        latticeEdge_eq_of_edge_eq (d := (false, p)) e
      rw [hl]
      exact endEdge_mem_plaquetteSites (pl ℓ) i (visit_mem_ends (S := S) (pl ℓ) i).2.1
  · exact huv ⟨s, hs⟩ hmem

/-- **What keeps off a loop on the graph** is what agrees off the sites of its plaquette and at
the legs. -/
theorem keepsOff_curves_iff (h : Compatible S pl corner) (hΛ : Holds S pl Λ) (ℓ : Bool)
    {u v : ∀ y : Λ, Fin (localDim T y)} (hu : IsAdmissibleOnNodes S T pl u)
    (hv : IsAdmissibleOnNodes S T pl v)
    (huv : ∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = v y) :
    KeepsOff (curves h) NodeGraph.branching ℓ (graphConfig S T pl u) (graphConfig S T pl v) ↔
      AgreeOffLoop hΛ T ℓ u v := by
  constructor
  · rintro ⟨He, Hv⟩
    have hlab : ∀ d : NodeGraph.Dart (loopNodes S pl),
        (∀ i, (NodeGraph.map S (loopNodes S pl)).edge (loopDart S pl ℓ (false, i, 1)) ≠
          (NodeGraph.map S (loopNodes S pl)).edge d) →
        T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl u) d =
          T.dartLabel (NodeGraph.map S (loopNodes S pl)) (graphConfig S T pl v) d := fun d hd =>
      dartLabel_eq_of_dir T NodeGraph.branching d (He _ ((forall_loop_edge_ne_iff h ℓ _).2 hd))
    refine ⟨fun y hy => apply_eq_of_dartLabel_eq h hΛ ℓ hu hv huv hlab Hv y hy, fun i => ?_⟩
    · have hmem := endEdge_mem_plaquetteSites (pl ℓ) i (slotEnd_mem (S := S) (pl ℓ) i 2)
      have h' := flowLabel_eq_of_dartLabel_eq (T := T)
        (hlab (loopDart S pl ℓ (false, i, 2)) (edge_leg_ne ℓ i))
      simp only [NodeGraph.latticeEdge, loopNode, ccwEnd_visitSlot] at h'
      exact (flowLabel_restrict hΛ ℓ u hmem).trans (h'.trans (flowLabel_restrict hΛ ℓ v hmem).symm)
  · intro H
    refine ⟨fun e he => ?_, ?_⟩
    · rw [forall_loop_edge_ne_iff h ℓ] at he
      change T.dartLabel _ (graphConfig S T pl u) e.1 = T.dartLabel _ (graphConfig S T pl v) e.1
      rw [dartLabel_graphConfig, dartLabel_graphConfig]
      obtain ⟨⟨t, p⟩, ht⟩ := e
      by_cases hp : ∃ i, NodeGraph.latticeEdge S p =
          endEdge (visit S (pl ℓ) i).node (visit S (pl ℓ) i).forth
      · obtain ⟨i, hi⟩ := hp
        cases t
        · exact absurd ((edge_eq_of_latticeEdge_eq hi).1.trans
            ((NodeGraph.branching (S := S) (N := loopNodes S pl)).2.1 ⟨(false, p), ht⟩)) (he i)
        · simp only [edgeValue_true_of_forth _ hi]
      · push Not at hp
        have hf := H.flowLabel_eq (latticeEdge_mem hΛ p) hp
        simp only [edgeValue, hf]
    · rintro ⟨_ | _, x⟩ hx
      · have hx' : ∀ i, (visit S (pl ℓ) i).node ≠ x.1 := fun i e =>
          hx ((mem_plaquetteVertices_curves h ℓ _).2 ⟨rfl, i, Subtype.ext e⟩)
        have hn : nodeState T u x.1 = nodeState T v x.1 := by
          simp only [nodeState, dif_pos (nodeSites_subset hΛ x (Finset.mem_insert_self _ _)),
            stateOn, H.1 ⟨_, nodeSites_subset hΛ x (Finset.mem_insert_self _ _)⟩
              (node_notMem_plaquetteSites hx')]
        simp only [graphConfig, hn]
      · rfl

open scoped Classical in
/-- **An entry of a plaquette term is one of the operator of its curve on the graph.** -/
theorem entries_plaquetteOp_curves (h : Compatible S pl corner) (hΛ : Holds S pl Λ) (ℓ : Bool)
    {u v : ∀ y : Λ, Fin (localDim T y)} (hu : IsAdmissibleOnNodes S T pl u)
    (hv : IsAdmissibleOnNodes S T pl v)
    (huv : ∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = v y) :
    opMatrix (includeOp (hΛ ℓ) (plaquetteTerm S T B (pl ℓ))) u v =
      entries ((curves h).plaquetteOp T (mirrorBraiding B) NodeGraph.branching ℓ)
        (graphConfig S T pl u) (graphConfig S T pl v) := by
  rw [opMatrix_includeOp]
  by_cases hoff : ∀ y : Λ, (y : Site) ∉ plaquetteSites S (pl ℓ) → u y = v y
  · rw [if_pos hoff, opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
    have hadm : ∀ w : ∀ y : Λ, Fin (localDim T y), IsAdmissibleOnNodes S T pl w → ∀ i,
        HigherFusion.WalkerWang.IsAdmissibleAt S T (restrict hΛ ℓ w) (visit S (pl ℓ) i).node :=
      fun w hw i => (isAdmissibleAt_restrict hΛ ℓ w i).2 (hw (loopNode S pl ℓ i))
    refine (if_pos fun i => ⟨hadm u hu i, hadm v hv i⟩).trans ?_
    have hsite : ∀ (w : ∀ y : Λ, Fin (localDim T y))
        (z : (plaquetteLoop S (pl ℓ)).plaquetteVertices ()),
        graphConfig S T pl w (Sum.inr ((curveMap h ℓ).vert z).1) =
          patchConfig S T (pl ℓ) (restrict hΛ ℓ w) (Sum.inr z.1) := fun w z => by
      obtain ⟨⟨s, i⟩, hz⟩ := z
      obtain rfl : s = false := (plaquetteVertices_plaquetteLoop _ _).1 hz
      exact graphConfig_loopNode hΛ ℓ w i
    refine ((curveMap h ℓ).plaquetteOp_entry (mirrorBraiding B) ?_
      (fun d hd => dartLabel_graphConfig_loopDart hΛ ℓ u (fst_eq_false_of_mem hd))
      (fun d hd => dartLabel_graphConfig_loopDart hΛ ℓ v (fst_eq_false_of_mem hd))
      (hsite u) (hsite v)).symm
    rw [keepsOff_curves_iff h hΛ ℓ hu hv huv, keepsOff_patch_iff]
    exact ⟨And.right, fun hl => ⟨hoff, hl⟩⟩
  · rw [if_neg hoff]
    by_contra hne
    obtain ⟨he, hw, -⟩ :=
      conditions_of_plaquetteOp_ne_zero (curves h) (mirrorBraiding B) _ (Ne.symm hne)
    exact hoff ((keepsOff_curves_iff h hΛ ℓ hu hv huv).1 ⟨he, hw⟩).1

/-- An admissible node is admissible on the graph. -/
theorem isAdmissibleAt_graphConfig (h : Compatible S pl corner) (hΛ : Holds S pl Λ)
    {c : ∀ y : Λ, Fin (localDim T y)} {x : loopNodes S pl}
    (hc : HigherFusion.WalkerWang.IsAdmissibleAt S T c x.1) :
    T.IsAdmissibleAt (NodeGraph.map S (loopNodes S pl)) NodeGraph.branching.1
      (graphConfig S T pl c) (false, x) := by
  intro r hr hroot
  obtain ⟨r', ⟨hr', hroot'⟩, -⟩ :=
    NodeGraph.branching.2.existsUnique_isRoot NodeGraph.isTrivalent_map (false, x)
  have hrr := hroot.resolve_right fun H => H r' hr' hroot'
  obtain ⟨s, hs, hs'⟩ := (isAdmissibleAt_iff_graph h hΛ c hr hrr).1 hc
  refine ⟨s, hs', (FusionTheory.siteValue_iff s _).2 ?_⟩
  rw [hr, graphConfig_node c x hs]
  rfl

/-- **The operator of a curve stays among the configurations of the volume.** -/
theorem exists_of_entries_ne_zero (h : Compatible S pl corner) (hΛ : Holds S pl Λ) (ℓ : Bool)
    {c : ∀ y : Λ, Fin (localDim T y)} (hc : IsAdmissibleOnNodes S T pl c)
    {d : (y : NodeGraph.Edge S (loopNodes S pl) ⊕ (Bool × loopNodes S pl)) →
      T.SiteBasis (NodeGraph.map S (loopNodes S pl)) y}
    (hd : entries ((curves h).plaquetteOp T (mirrorBraiding B) NodeGraph.branching ℓ) d
      (graphConfig S T pl c) ≠ 0) :
    ∃ m : ∀ y : Λ, Fin (localDim T y), IsAdmissibleOnNodes S T pl m ∧
      (∀ y : Λ, (y : Site) ∉ nodesSites S pl → m y = c y) ∧ graphConfig S T pl m = d := by
  obtain ⟨he, hvert, -⟩ := conditions_of_plaquetteOp_ne_zero (curves h) (mirrorBraiding B) _ hd
  refine exists_graphConfig_eq h hΛ c d (fun p q hq hq' => ?_) (fun x => ?_) fun x =>
    (isAdmissibleAt_iff_of_plaquetteOp_ne_zero (curves h) (mirrorBraiding B) NodeGraph.branching
      hd _).2 (isAdmissibleAt_graphConfig h hΛ (hc x))
  · refine dartLabel_eq_of_dir T NodeGraph.branching _
      (he _ ((forall_loop_edge_ne_iff h ℓ _).2 fun i e => ?_))
    rcases ((NodeGraph.map S (loopNodes S pl)).edge_eq_iff _ _).1 e with e' | e'
    · exact Bool.noConfusion (congrArg Prod.fst e' : true = false)
    · rw [NodeGraph.map_flip_apply,
        flipFun_loopDart (d := (false, i, 1)) rfl (by decide : (1 : Fin 3) ≠ 2)] at e'
      exact Bool.noConfusion (congrArg Prod.fst e' : true = false)
  · exact (hvert (true, x) fun hm =>
      Bool.noConfusion ((mem_plaquetteVertices_curves h ℓ _).1 hm).1).trans rfl

end FurtherTheory.WalkerWang.TwoLoops
