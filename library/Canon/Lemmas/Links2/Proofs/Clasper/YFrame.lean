/-
The frames of Y-claspers are the atlases of official Y-graphs.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.FrameAtlas

/-!
# Frames of Y-claspers

The proofs on null claspers describe a Y-clasper by its *frame*, a chart of the node and charts of
the three leaves at its slots: `SkeinStructure.NullType.IsYFrame`.  The frames are the atlases of
star charts of the official Y-graphs `Clasper.GraphClasper.IsYGraph`, the leaves being numbered by
the slots to which they are joined, and the solid tori of a frame are official solid tori of the
Y-graph.

## Main definitions

* `Published2.Links.Clasper.frameGraph`: the graph clasper with a given frame.

## Main results

* `Published2.Links.Clasper.isYGraph_frameGraph`: it is a Y-graph.
* `Published2.Links.Clasper.isSurgeryTube_frameGraph`: its solid tori.
* `Published2.Links.Clasper.isYFrame_iff`: frames are made of the charts of Y-graphs.
* `Published2.Links.Clasper.exists_isYFrame_of_isYGraph`: every atlas of a Y-graph is a frame.
-/

open Clasper SkeinStructure.NullType Set

noncomputable section

namespace Published2.Links.Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

section Frame

variable {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M} {twist : Fin 3 → Bool}
  (h : IsYFrame o γ node leaf twist)

/-- The graph clasper with a given frame: its node and its leaves are the images of the standard
disc and annulus, and the bands of the node are its edges. -/
def frameGraph : GraphClasper o γ where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf k := leaf k '' stdAnnulus
  diskLeaf := Fin.elim0
  node _ := node '' stdDisc
  edge k := node '' (slotRot k '' stdBand)
  exists_atlas' := ⟨_, _, _, h.isAtlas⟩

/-- **A frame gives a Y-graph.** -/
theorem isYGraph_frameGraph : (frameGraph h).IsYGraph :=
  ⟨rfl, rfl, rfl, ((frameGraph h).node_nonempty (0 : Fin 1)).mono
      ((frameGraph h).node_subset_carrier (0 : Fin 1)),
    h.isAtlas.isPreconnected_carrier (Sum.inr (Sum.inr 0)) fun c => by
      rcases c with k | d | v
      · exact .single ⟨Sum.inr (Sum.inr (0, k)), Sum.inl k, rfl, rfl, rfl⟩
      · exact d.elim0
      · exact Subsingleton.elim 0 v ▸ .refl⟩

/-- The six solid tori of a frame, for surgery on the Y-clasper, are official solid tori around
the framed link of the Y-graph. -/
theorem isSurgeryTube_frameGraph :
    (frameGraph h).IsSurgeryTube (node '' nodeDomain ∪ ⋃ k, leaf k '' leafDomain)
      (stateTube node leaf true) := by
  refine ⟨_, _, _, h.isAtlas, ?_, ?_⟩
  · ext p
    simp only [mem_union, mem_iUnion, Sum.exists]
    constructor
    · rintro (hp | ⟨k, hp⟩)
      exacts [Or.inr (Or.inr ⟨(0 : Fin 1), hp⟩), Or.inl ⟨k, hp⟩]
    · rintro (⟨k, hp⟩ | ⟨d, -⟩ | ⟨_, hp⟩)
      exacts [Or.inr ⟨k, hp⟩, d.elim0, Or.inl hp]
  · rintro (k | d | ⟨v, k⟩) t w -
    · exact congrArg (leaf k) (slotRot_zero _).symm
    · exact d.elim0
    · rfl

end Frame

section Atlas

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- In an atlas of star charts, the chart of a node joined to three leaves, with the charts of these
leaves, is a frame. -/
theorem isYFrame_of_isAtlas (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn)
    (l : Fin 3 → Fin nl)
    (hl : ∀ k, (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) :
    IsYFrame o γ (χ (Sum.inr (Sum.inr v))) (fun k => χ (Sum.inl (l k)))
      fun k => twist (ends (Sum.inl (l k))).1 := by
  obtain ⟨hs, ho, -, -, -, -, hm, hγl, hγn, -⟩ := h
  -- the two ends of the edge at the slot `k`
  have hedge : ∀ k x, (ends x).1 = (ends (Sum.inl (l k))).1 →
      x = Sum.inl (l k) ∨ x = Sum.inr (Sum.inr (v, k)) := fun k x hx =>
    eq_or_eq_of_ends_fst_eq (by simp) (hl k).symm hx
  refine ⟨hs (Sum.inr (Sum.inr v)), fun k => hs (Sum.inl (l k)), ho (Sum.inr (Sum.inr v)),
    fun k => ho (Sum.inl (l k)), fun p hp p' hp' e => ?_, fun k k' p hp p' hp' e => ?_,
    fun k p hp q hq => ⟨fun e => ?_, ?_⟩, hγn v, fun k => hγl (l k)⟩
  · rcases (hm (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr v)) p p' hp hp').1 e with
      ⟨-, h⟩ | ⟨x, y, hxy, he, hx, hy, -⟩
    · exact h
    · rcases x with a | d | ⟨v', k⟩
      · simp [endConstituent] at hx
      · simp [endConstituent] at hx
      · obtain rfl : v' = v := by simpa [endConstituent] using hx
        rcases hedge k y (he.symm.trans (hl k).symm) with rfl | rfl
        · simp [endConstituent] at hy
        · exact absurd rfl hxy
  · rcases (hm (Sum.inl (l k)) (Sum.inl (l k')) p p' hp hp').1 e with
      ⟨h1, h⟩ | ⟨x, y, hxy, he, hx, hy, -⟩
    · refine ⟨?_, h⟩
      have := hedge k (Sum.inr (Sum.inr (v, k'))) (by rw [← hl, Sum.inl_injective h1])
      simpa [eq_comm] using this
    · rw [endConstituent_eq_inl_iff] at hx hy
      subst hx hy
      rcases hedge k _ he.symm with h | h
      exacts [absurd h.symm hxy, absurd h (by simp)]
  · rcases (hm (Sum.inr (Sum.inr v)) (Sum.inl (l k)) p q hp hq).1 e with
      ⟨h1, -⟩ | ⟨x, y, hxy, he, hx, hy, r, hr, rfl, rfl⟩
    · exact absurd h1 (by simp)
    · obtain rfl := endConstituent_eq_inl_iff.1 hy
      obtain rfl := (hedge k x he).resolve_left hxy
      exact ⟨r, hr, rfl, by rw [he]; exact slotRot_zero _⟩
  · rintro ⟨r, hr, rfl, rfl⟩
    exact (hm (Sum.inr (Sum.inr v)) (Sum.inl (l k)) _ _ hp hq).2
      (Or.inr ⟨Sum.inr (Sum.inr (v, k)), Sum.inl (l k), by simp, (hl k).symm, rfl, rfl, r, hr, rfl,
        by rw [hl k]; exact (slotRot_zero _).symm⟩)

end Atlas

/-- **Frames are made of the charts of Y-graphs.**  Charts of a node and of three leaves, with three
signs, are a frame exactly when they belong to an atlas of star charts of a Y-graph in which the
edge at each slot of the node runs to the leaf of that slot, with the sign as its twist. -/
theorem isYFrame_iff {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M} {twist : Fin 3 → Bool} :
    IsYFrame o γ node leaf twist ↔ ∃ (G : GraphClasper o γ) (ends : _) (τ : _) (χ : _)
      (v : Fin G.numNodes) (l : Fin 3 → Fin G.numLeaves), G.IsYGraph ∧
        IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends τ χ ∧ χ (Sum.inr (Sum.inr v)) = node ∧
        ∀ k, χ (Sum.inl (l k)) = leaf k ∧ τ (ends (Sum.inl (l k))).1 = twist k ∧
          (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 := by
  constructor
  · exact fun h => ⟨frameGraph h, _, _, _, (0 : Fin 1), id, isYGraph_frameGraph h, h.isAtlas, rfl,
      fun k => ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨G, ends, τ, χ, v, l, -, h, rfl, hl⟩
    obtain rfl : (fun k => χ (Sum.inl (l k))) = leaf := funext fun k => (hl k).1
    obtain rfl : (fun k => τ (ends (Sum.inl (l k))).1) = twist := funext fun k => (hl k).2.1
    exact isYFrame_of_isAtlas h v l fun k => (hl k).2.2

/-- **Every atlas of a Y-graph is a frame.**  In an atlas of star charts of a Y-graph in a Hausdorff
manifold the three leaves are joined to the slots of the node, so the charts are those of a frame
when the leaves are numbered by the slots. -/
theorem exists_isYFrame_of_isYGraph [T2Space M] {G : GraphClasper o γ} (hG : G.IsYGraph)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    ∃ (v : Fin G.numNodes) (l : Fin 3 ≃ Fin G.numLeaves),
      (∀ k, (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) ∧
      IsYFrame o γ (χ (Sum.inr (Sum.inr v))) (fun k => χ (Sum.inl (l k)))
        fun k => twist (ends (Sum.inl (l k))).1 := by
  obtain ⟨hn, hl, hd, hc⟩ := hG
  have hc' := h.connected_incidenceGraph hc
  let v : Fin G.numNodes := ⟨0, by omega⟩
  have hv : ∀ v', v' = v := fun v' => Fin.ext (by have := v'.2; omega)
  have key : ∀ l, ∃ k, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 := fun l => by
    have hy : (ends (ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2))).1 =
      (ends (Sum.inl l)).1 := by simp
    obtain ⟨v', k, e⟩ := exists_node_of_connected_incidenceGraph hc' hd (by omega) l hy fun e => by
      simpa using congrArg (fun x => (ends x).2) e
    exact ⟨k, by rw [← hy, e, hv v']⟩
  choose slot hslot using key
  have hinj : Function.Injective slot := fun a b e => by
    have h1 := hslot b
    rw [← e] at h1
    simpa [eq_comm] using eq_or_eq_of_ends_fst_eq (x := Sum.inl b)
      (a := Sum.inl a) (b := Sum.inr (Sum.inr (v, slot a))) (by simp) (hslot a).symm
      (h1.trans (hslot a).symm)
  let l := (Equiv.ofBijective slot
    ((Fintype.bijective_iff_injective_and_card slot).2 ⟨hinj, by simp [hl]⟩)).symm
  have hl' : ∀ k, (ends (Sum.inl (l k))).1 = (ends (Sum.inr (Sum.inr (v, k)))).1 := fun k => by
    have := hslot (l k)
    rwa [show slot (l k) = k from l.symm_apply_apply k] at this
  exact ⟨v, l, hl', isYFrame_of_isAtlas h v l hl'⟩

end Published2.Links.Clasper
