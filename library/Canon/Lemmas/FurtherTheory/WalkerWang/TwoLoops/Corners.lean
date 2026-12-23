/-
Orders on the corners with which two loops do not cross.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Entries

/-!
# Orders with which two loops do not cross

Orders on the corners chosen at each shared node give compatible orders on the graph of two loops,
when at the two ends of each shared edge the orders on its middle are opposite.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.exists_compatible`: compatible orders exist.
-/

open CombinatorialMapB

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang

variable {S : HalfSpaceLattice} {pl : Bool → Plaquette}

/-- Two ends of a node are on different edges. -/
theorem endEdge_injOn {x : Node} {e e' : End} (he : e ∈ S.ends x) (he' : e' ∈ S.ends x)
    (h : endEdge x e = endEdge x e') : e = e' := by
  by_cases hs : End.sense e = End.sense e'
  · exact (endEdge_inj he he' h hs).2
  obtain ⟨⟨x₀, x₁, x₂⟩, k⟩ := x
  simp only [HalfSpaceLattice.ends, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  rcases e with ⟨i, s⟩ | s <;> rcases e' with ⟨i', s'⟩ | s'
  · simp only [endEdge, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, rfl⟩ := h
    obtain ⟨hx, -⟩ := he
    obtain ⟨hx', -⟩ := he'
    cases s <;> cases s' <;>
      first
      | exact absurd rfl hs
      | (exfalso
         fin_cases i <;> simp [HalfSpaceLattice.HasAxis] at hp hx hx' <;> omega)
  · simp [endEdge] at h
  · simp [endEdge] at h
  · simp only [endEdge, Sum.inr.injEq] at h
    obtain ⟨-, hk⟩ := Sigma.mk.inj_iff.1 h
    have hk := congrArg Fin.val (eq_of_heq hk)
    have := k.isLt
    have := two_lt_nodeCount (x₀, x₁, x₂)
    cases s <;> cases s' <;>
      first
      | rfl
      | (exfalso
         simp only [HalfSpaceLattice.IsEndAt] at he he'
         simp at hk
         omega)

/-- **Compatible orders** from orders at the shared nodes and the reversal along shared edges. -/
theorem exists_compatible
    (hdisj : ∀ (i : Fin (loopLength S (pl false))) (j : Fin (loopLength S (pl true))),
      (visit S (pl false) i).node = (visit S (pl true) j).node →
      ∃ c : Fin 3 → Bool, NodeLoop.Disjoint
        (nodeFirst S (visit S (pl false) i).node (visit S (pl false) i).inward
          (visit S (pl true) j).inward c)
        (visitLoop S (pl false) i) (visitLoop S (pl true) j))
    (hrev : ∀ (i i' : Fin (loopLength S (pl false))) (j j' : Fin (loopLength S (pl true))),
      (visit S (pl false) i).node = (visit S (pl true) j).node →
      (visit S (pl false) i').node = (visit S (pl true) j').node →
      (visit S (pl false) i).node ≠ (visit S (pl false) i').node → ∀ {e e' : End},
      (e = (visit S (pl false) i).back ∨ e = (visit S (pl false) i).forth) →
      (e = (visit S (pl true) j).back ∨ e = (visit S (pl true) j).forth) →
      e' ∈ S.ends (visit S (pl false) i').node →
      endEdge (visit S (pl false) i).node e = endEdge (visit S (pl false) i').node e' →
      edgeFirst S (S.endVec e') (visit S (pl false) i').inward (visit S (pl true) j').inward =
        !edgeFirst S (S.endVec e) (visit S (pl false) i).inward (visit S (pl true) j).inward) :
    ∃ corner, Compatible S pl corner := by
  have hex : ∀ x : loopNodes S pl, ∃ cx : Fin 3 → Bool,
      ∀ (i : Fin (loopLength S (pl false))) (j : Fin (loopLength S (pl true))),
        (visit S (pl false) i).node = x.1 → (visit S (pl true) j).node = x.1 →
          NodeLoop.Disjoint (nodeFirst S (visit S (pl false) i).node (visit S (pl false) i).inward
            (visit S (pl true) j).inward cx) (visitLoop S (pl false) i)
            (visitLoop S (pl true) j) := by
    intro x
    by_cases hx : ∃ i j, (visit S (pl false) i).node = x.1 ∧ (visit S (pl true) j).node = x.1
    · obtain ⟨i₀, j₀, h₁, h₂⟩ := hx
      obtain ⟨cx, hcx⟩ := hdisj i₀ j₀ (h₁.trans h₂.symm)
      refine ⟨cx, fun i j hi hj => ?_⟩
      obtain rfl : i = i₀ := visit_node_injective (S := S) (pl false) (hi.trans h₁.symm)
      obtain rfl : j = j₀ := visit_node_injective (S := S) (pl true) (hj.trans h₂.symm)
      exact hcx
    · exact ⟨fun _ => false, fun i j hi hj => absurd ⟨i, j, hi, hj⟩ hx⟩
  choose corner hcorner using hex
  refine ⟨corner, ?_, fun i j hij => hcorner (loopNode S pl false i) i j rfl hij.symm⟩
  · intro d hocc
    obtain ⟨x, hxd, hxc, -⟩ := occupied_iff.1 (hocc false)
    obtain ⟨y, hyd, hyc, -⟩ := occupied_iff.1 (hocc true)
    obtain ⟨hxs, hx2⟩ := patchPoint_spec x
    obtain ⟨hys, hy2⟩ := patchPoint_spec y
    have hxk := (hx2 hxc).2
    have hyk := (hy2 hyc).2
    set i := x.1.2.1
    set j := y.1.2.1
    set i' := (Patch.flipFun x.1).2.1
    set j' := (Patch.flipFun y.1).2.1
    set k := x.1.2.2
    set k' := (Patch.flipFun x.1).2.2
    have hd : d = (false, loopNode S pl false i, visitSlot S (pl false) i k) := by
      rw [← hxd, loopDart, hxs]
    have hf : NodeGraph.flipFun S d = loopDart S pl false (Patch.flipFun x.1) := by
      rw [← hxd]; exact flipFun_loopDart hxs hxk
    have hf' : NodeGraph.flipFun S d = loopDart S pl true (Patch.flipFun y.1) := by
      rw [← hyd]; exact flipFun_loopDart hys hyk
    have hnode : (visit S (pl false) i).node = (visit S (pl true) j).node :=
      congrArg (fun z : NodeGraph.Dart (loopNodes S pl) => z.2.1.1) (hxd.trans hyd.symm)
    have hnode' : (visit S (pl false) i').node = (visit S (pl true) j').node :=
      congrArg (fun z : NodeGraph.Dart (loopNodes S pl) => z.2.1.1) (hf.symm.trans hf')
    have he : slotEnd S (pl false) i k = slotEnd S (pl true) j y.1.2.2 := by
      have hs := congrArg (fun z : NodeGraph.Dart (loopNodes S pl) => z.2.2) (hxd.trans hyd.symm)
      simp only [loopDart] at hs
      rw [← ccwEnd_visitSlot, hs, hnode, ccwEnd_visitSlot]
    have hedge : endEdge (visit S (pl false) i).node (slotEnd S (pl false) i k) =
        endEdge (visit S (pl false) i').node (slotEnd S (pl false) i' k') := by
      have hl := latticeEdge_flipFun (S := S) d
      rw [hf, hd] at hl
      simp only [NodeGraph.latticeEdge, loopDart, loopNode, ccwEnd_visitSlot] at hl
      exact hl.symm
    have hne : (visit S (pl false) i).node ≠ (visit S (pl false) i').node := fun e => by
      have hi : i = i' := visit_node_injective (S := S) (pl false) e
      have hk := endEdge_injOn (slotEnd_mem (S := S) (pl false) i k)
        (e ▸ slotEnd_mem (S := S) (pl false) i' k') (hedge.trans (by rw [e]))
      refine (NodeGraph.map S (loopNodes S pl)).flip_ne d ?_
      rw [NodeGraph.map_flip_apply, hf, hd]
      have hfs : (Patch.flipFun x.1).1 = false := by
        have := (patchPoint_spec (joinPoint x)).1
        rwa [(joinPoint_sides x).1, hxc] at this
      simp only [loopDart, hfs]
      refine Prod.ext rfl (Prod.ext (congrArg (loopNode S pl false) hi.symm) ?_)
      change visitSlot S (pl false) i' k' = visitSlot S (pl false) i k
      simp only [visitSlot, e, hk]
    have hor : ∀ (P : Plaquette) (a : Fin (loopLength S P)) (b : Fin 3), b ≠ 2 →
        slotEnd S P a b = (visit S P a).back ∨ slotEnd S P a b = (visit S P a).forth := by
      intro P a b hb
      fin_cases b
      exacts [Or.inl rfl, Or.inr rfl, absurd rfl hb]
    have key := hrev i i' j j' hnode hnode' hne (hor _ i k hxk) (by rw [he]; exact hor _ j _ hyk)
      (slotEnd_mem (S := S) (pl false) i' k') hedge
    rw [hf, hd]
    simp only [isFirst, nodeFirst, loopDart, loopNode, cond_false, ccwEnd_visitSlot,
      inwardAt_node]
    rw [hnode, hnode', inwardAt_node, inwardAt_node]
    exact key

end FurtherTheory.WalkerWang.TwoLoops
