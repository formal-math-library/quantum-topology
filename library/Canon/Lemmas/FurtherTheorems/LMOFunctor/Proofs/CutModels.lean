/-
Short facts about claspers in the box models and about their cut edges.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceLink

/-!
# Cut claspers in the box models

The maps that join the boxes of a clasper, the ends of its pieces, and where the piece at an end of
an edge lies when edges are cut.

## Main results

* `FurtherTheorems.LMOFunctor.isPieceKind_of_isAllowable`: the pieces of an allowable clasper may have
  leaves at all ends.
* `FurtherTheorems.LMOFunctor.endSet_subset`: the part of a piece at a cut end lies in the edge.
* `FurtherTheorems.LMOFunctor.disjoint_endSet`: parts of pieces at ends of different edges do not meet.
-/

open Set Function Topology FiniteTypeFoundations
open Canon.Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-! ### The maps between the boxes -/

/-- Turning a joint over twice does nothing. -/
theorem involutive_joinMap (s : Bool) : Involutive (joinMap s) := fun p => by
  ext i
  fin_cases i <;> cases s <;> simp [joinMap]

/-- A joint is turned over to itself. -/
theorem mapsTo_joinMap (s : Bool) : MapsTo (joinMap s) joint joint := by
  rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> cases s <;> simp [joinMap] <;> linarith

/-- The box at an end of an edge is turned without folding. -/
theorem injective_edgeTurn (b : Bool) : Injective (edgeTurn b) := fun p q h => by
  have e := fun i => congrArg (fun x : Space => x i) h
  ext i
  cases b <;> fin_cases i <;> first
    | simpa [edgeTurn] using e 0
    | simpa [edgeTurn] using e 1
    | simpa [edgeTurn] using e 2

/-- The box of a new leaf at a cut edge is placed by a smooth map. -/
theorem contDiff_leafPlace (b : Bool) : ContDiff ℝ ∞ (leafPlace b) := by
  refine contDiff_euclidean.2 fun i => ?_
  cases b <;> fin_cases i <;> simp [leafPlace, edgeTurn, joinMap] <;> fun_prop

/-- The box of a new leaf at a cut edge is placed by a homeomorphism of space. -/
theorem isOpenEmbedding_leafPlace (b : Bool) : IsOpenEmbedding (leafPlace b) := by
  let g : Space → Space := fun p =>
    if b then !₂[p 0 + 10, -p 1, -p 2] else !₂[10 - p 0, -p 2, -p 1]
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    cases b <;> fin_cases i <;> simp <;> fun_prop)
  exact (Homeomorph.mk ⟨leafPlace b, g,
    fun p => by ext i; cases b <;> fin_cases i <;> simp [g, leafPlace, edgeTurn, joinMap],
    fun p => by ext i; cases b <;> fin_cases i <;> simp [g, leafPlace, edgeTurn, joinMap]⟩
    (contDiff_leafPlace b).continuous hg).isOpenEmbedding

/-! ### Constituents -/

/-- A constituent which is no node has one end. -/
theorem numEnds_of_ne_node {k : Constituent} (hk : k ≠ .node) : k.numEnds = 1 := by
  cases k
  · exact absurd rfl hk
  · rfl
  · rfl

/-- The box of a constituent which is no node is the standard one. -/
theorem turn_of_ne_node {k : Constituent} (hk : k ≠ .node) (j : Fin k.numEnds) (p : Space) :
    k.turn j p = p := by
  have hj : j = ⟨0, (numEnds_of_ne_node hk).symm ▸ Nat.one_pos⟩ :=
    Fin.ext (Nat.lt_one_iff.1 (j.isLt.trans_eq (numEnds_of_ne_node hk)))
  subst hj
  ext i
  exact congrArg (fun m : Fin 3 => p m) (sub_zero i)

/-- A constituent which is no node lies in one box. -/
theorem region_subset_slab {k : Constituent} (hk : k ≠ .node) : k.region ⊆ slab := by
  cases k
  · exact absurd rfl hk
  · exact inter_subset_left
  · exact subset_rfl

/-- The edges of a piece at its node, and whether the node is at their second ends. -/
theorem boxEnds_node (k : Fin 3 → Constituent) (hk : ∀ j, k j ≠ .node) (b : Fin 3 → Bool)
    (j : Fin 3) : pieceEnds k hk b ⟨0, j⟩ = (j, b j) := by
  refine Prod.ext rfl ?_
  show (bif b j then Involutive.toPerm not Bool.involutive_not else Equiv.refl Bool) false = b j
  cases b j <;> rfl

/-- The edges of a piece at its leaves, and whether the leaves are at their second ends. -/
theorem boxEnds_leaf (k : Fin 3 → Constituent) (hk : ∀ j, k j ≠ .node) (b : Fin 3 → Bool)
    (j : Fin 3) (a : Fin (Canon.ClasperModels.starKind k j.succ).numEnds) :
    pieceEnds k hk b ⟨j.succ, a⟩ = (j, !b j) := by
  refine Prod.ext rfl ?_
  show (bif b j then Involutive.toPerm not Bool.involutive_not else Equiv.refl Bool) true = !b j
  cases b j <;> rfl

/-! ### The pieces of a cut clasper -/

section Pieces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Canon.ManifoldOrientation (𝓡 3) M} {G : Canon.GraphClasper o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A chart of the whole space is an open embedding. -/
theorem isOpenEmbedding_of_isPositiveEmbeddingOn [IsManifold (𝓡 3) 1 M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {g : Space → M} (h : IsPositiveEmbeddingOn o univ g) :
    IsOpenEmbedding g :=
  h.1.comp (Homeomorph.Set.univ Space).symm.isOpenEmbedding

/-- The pieces of an allowable clasper may have leaves at all ends. -/
theorem isPieceKind_of_isAllowable (ha : G.IsAllowable) {v : Fin G.numConstituents}
    (hv : G.kind v = .node) : G.IsPieceKind hv fun _ => .leaf := fun j =>
  ⟨⟨Constituent.noConfusion, fun hc => by
    have hd := ha.1 (G.attach (G.farEnd (G.nodeEnd hv j))).1
    have hn : G.kind (G.attach (G.farEnd (G.nodeEnd hv j))).1 ≠ .node := hc
    cases h : G.kind (G.attach (G.farEnd (G.nodeEnd hv j))).1
    · exact absurd h hn
    · rfl
    · exact absurd h hd⟩, fun _ _ _ => rfl⟩

variable {K : Bool → Space → Space} (hK : IsEdgeCut K)
include hK

/-- The part of a piece at a cut end lies in the edge. -/
theorem endSet_subset {i : Fin G.numEdges × Bool} {k : Constituent} (hc : G.IsCutEnd i)
    (hk : k ≠ .node) : G.endSet K i k ⊆ G.edgeChart i.1 '' edgeRegion := by
  have h := hK.mapsTo i.2
  have he : G.pieceEdge K i = G.edgeChart i.1 ∘ K i.2 := if_pos hc
  have hl : G.pieceLeaf K i = G.edgeChart i.1 ∘ K i.2 ∘ leafPlace i.2 := if_pos hc
  rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact ⟨_, h (.inl hp), (congrFun he p).symm⟩
  · exact ⟨_, h (.inr ⟨p, region_subset_slab hk hp, rfl⟩), (congrFun hl p).symm⟩

/-- Parts of pieces at ends of different edges are disjoint, if one of the ends is cut. -/
theorem disjoint_endSet {i i' : Fin G.numEdges × Bool} {k k' : Constituent} (hi : i.1 ≠ i'.1)
    (hc : G.IsCutEnd i) (hk : k ≠ .node) (hk' : G.IsEndKind i' k') :
    Disjoint (G.endSet K i k) (G.endSet K i' k') := by
  by_cases hc' : G.IsCutEnd i'
  · exact (G.edges_disjoint hi).mono (endSet_subset hK hc hk) (endSet_subset hK hc' hk'.1)
  refine (disjoint_union_right.2 ⟨?_, ?_⟩).mono_left (endSet_subset hK hc hk)
  · rw [show G.pieceEdge K i' = G.edgeChart i'.1 from if_neg hc']
    exact G.edges_disjoint hi
  · rw [show G.pieceLeaf K i' = G.constituentChart (G.attach (G.farEnd i')).1 from if_neg hc',
      hk'.2 hc']
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (G.inter_subset _ _ ⟨hx', hx⟩)
    obtain ⟨hj, -⟩ := mem_iUnion.1 hj
    have h1 : ∀ a : Fin (G.kind (G.attach (G.farEnd i')).1).numEnds, (a : ℕ) = 0 := fun a =>
      Nat.lt_one_iff.1 (a.isLt.trans_eq (numEnds_of_ne_node (hk'.2 hc' ▸ hk'.1)))
    have e : (⟨(G.attach (G.farEnd i')).1, j⟩ : Σ v, Fin (G.kind v).numEnds) =
        G.attach (G.farEnd i') := Sigma.ext rfl (heq_of_eq (Fin.ext ((h1 _).trans (h1 _).symm)))
    rw [e, show G.endEquiv (G.attach (G.farEnd i')) = G.farEnd i' from
      G.endEquiv.apply_symm_apply _] at hj
    exact hi hj.symm

end Pieces

end FurtherTheorems.LMOFunctor

end
