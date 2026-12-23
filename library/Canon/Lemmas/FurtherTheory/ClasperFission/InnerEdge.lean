/-
The edges of a graph clasper that meet no leaf.
-/
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Manifold3.FiniteType

/-!
# Edges that meet no leaf

## Main results

* `FurtherTheory.ClasperFission.disjoint_edge_leaf_iff`: an edge and a leaf are disjoint exactly
  when neither end of the edge is at the leaf.
* `FurtherTheory.ClasperFission.exists_leaf_of_isYGraph`: every edge of a Y-graph meets a leaf.
* `FurtherTheory.ClasperFission.bijective_leafAt`: a Y-graph has one leaf for each slot of its node.
* `FurtherTheory.ClasperFission.twist_eq_false`: a Y-graph without half twists in the edges of these
  leaves has no half twists.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- An edge and a leaf are disjoint exactly when neither end of the edge is at the leaf. -/
theorem disjoint_edge_leaf_iff {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (e : Fin ne) (l : Fin nl) :
    Disjoint (edge e) (leaf l) ↔ (ends (Sum.inl l)).1 ≠ e := by
  rw [← not_iff_not, not_disjoint_iff_nonempty_inter, not_not]
  refine (h.edge_inter_nonempty_iff_exists e (Sum.inl l)).trans ⟨?_, fun he => ?_⟩
  · rintro ⟨b, hb⟩
    rw [← endConstituent_eq_inl_iff.1 hb, Equiv.apply_symm_apply]
  · exact ⟨(ends (Sum.inl l)).2, by rw [← he, Prod.mk.eta, Equiv.symm_apply_apply]; rfl⟩

/-- Every edge of a Y-graph meets a leaf. -/
theorem exists_leaf_of_isYGraph [T2Space M] {C : GraphClasper o γ} (h : C.IsYGraph)
    (e : Fin C.numEdges) : ∃ l, ¬ Disjoint (C.edge e) (C.leaf l) := by
  obtain ⟨ends, twist, χ, hχ⟩ := C.exists_atlas'
  have hc := hχ.connected_incidenceGraph h.2.2.2
  have hpart : ∀ l, ∃ y, y ≠ Sum.inl l ∧ (ends y).1 = (ends (Sum.inl l)).1 := fun l =>
    ⟨ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2), fun he => by
      have := congrArg (fun z => (ends z).2) he
      simp at this, by simp⟩
  choose y hy hy' using hpart
  choose v k hk using fun l => exists_node_of_connected_incidenceGraph hc h.2.2.1
    (h.1.symm ▸ one_pos) l (hy' l) (hy l)
  by_contra! hd
  have hd' := fun l => (disjoint_edge_leaf_iff hχ e l).1 (hd l)
  have : Subsingleton (Fin C.numNodes) := by rw [h.1]; infer_instance
  have hinj : Function.Injective k := fun l l' hl => by
    have e1 : y l = y l' := by rw [hk, hk, hl, Subsingleton.elim (v l) (v l')]
    rcases eq_or_eq_of_ends_fst_eq (hy l).symm (hy' l)
      ((hy' l').symm.trans ((congrArg (fun z => (ends z).1) e1.symm).trans (hy' l))) with h | h
    · exact (Sum.inl_injective h).symm
    · exact absurd (h.trans (hk l)) Sum.inl_ne_inr
  have hbij : Function.Bijective k :=
    (Fintype.bijective_iff_injective_and_card k).2 ⟨hinj, by simp [h.2.1]⟩
  have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  rcases hz : ends.symm (e, false) with l | d | ⟨w, i⟩
  · exact hd' l (hz ▸ hx)
  · exact (Fin.cast h.2.2.1 d).elim0
  · obtain ⟨l, rfl⟩ := hbij.2 i
    rw [hz, Subsingleton.elim w (v l), ← hk l] at hx
    exact hd' l ((hy' l).symm.trans hx)

variable {G : GraphClasper o γ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
  {leafAt : Fin 3 → Fin G.numLeaves}

/-- The leaves at the three slots of its node are those of a Y-graph. -/
theorem bijective_leafAt (hG : G.IsYGraph)
    (hs : ∀ i u, (ends (.inl (leafAt i))).1 = (ends (.inr (.inr (u, i)))).1) :
    Function.Bijective leafAt := by
  obtain ⟨h1, h3, -⟩ := hG
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => ?_, by simp [h3]⟩
  let u : Fin G.numNodes := Fin.cast h1.symm 0
  have hi := hs i u
  have hj := hs j u
  rw [← hij] at hj
  rcases eq_or_eq_of_ends_fst_eq (ends := ends) Sum.inl_ne_inr hi.symm hj.symm with h | h
  · exact absurd h Sum.inr_ne_inl
  · exact (congrArg Prod.snd (Sum.inr_injective (Sum.inr_injective h))).symm

/-- A Y-graph has no half twists if the edges of its leaves have none. -/
theorem twist_eq_false [T2Space M] (hG : G.IsYGraph) {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hs : ∀ i u, (ends (.inl (leafAt i))).1 = (ends (.inr (.inr (u, i)))).1)
    (ht : ∀ i, twist (ends (.inl (leafAt i))).1 = false) : twist = fun _ => false := by
  funext e
  obtain ⟨l, hl⟩ := exists_leaf_of_isYGraph hG e
  obtain ⟨i, rfl⟩ := (bijective_leafAt hG hs).2 l
  rw [← not_not.1 ((disjoint_edge_leaf_iff h e _).not.1 hl), ht]

end FurtherTheory.ClasperFission

end
