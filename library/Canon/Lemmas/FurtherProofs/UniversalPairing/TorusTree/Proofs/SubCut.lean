/-
The cut along a part of a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Leaves
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolSides

/-!
# The cut along a part of a surface

A space is cut along a collared surface, and an invariant subgraph of the tree of this cut is given.
The components of the surface whose edges do not belong to the subgraph form a surface, too.  Two
lifted pieces lie in one lifted piece of the cut along this smaller surface if and only if they are
joined in the subgraph.

## Main definitions

* `UniversalPairing.subCut`: the cut along an open and closed part of the surface.
* `UniversalPairing.cutPart`: the part that is given by a subgraph of the tree.

## Main results

* `UniversalPairing.reachable_iff_ofSubset_eq`: the pieces of the smaller cut.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- The cut along an open and closed part of the surface. -/
def subCut {N : Set M} (hN : N ⊆ C.surface) (hN' : IsClopen (Subtype.val ⁻¹' N : Set C.surface)) :
    TwoSidedCut M where
  surface := N
  collar := C.collar ∘ Prod.map (inclusion hN) id
  isCompact := by
    have := isCompact_iff_compactSpace.1 C.isCompact
    have h := hN'.isClosed.isCompact.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hN] at h
  isOpenEmbedding := C.isOpenEmbedding.comp (IsOpenEmbedding.prodMap
    ⟨.inclusion hN, by rw [range_inclusion]; exact hN'.isOpen⟩ .id)
  collar_zero _ := C.collar_zero _

/-- The part of the surface whose edges do not belong to a subgraph. -/
def cutPart (F : SimpleGraph (Piece x₀ C.surfaceᶜ)) : Set M :=
  {y | ∃ (hy : y ∈ C.surface) (p : Quotient x₀ y),
    ¬ F.Adj (C.minus (Piece.of hy p)) (C.plus (Piece.of hy p))}

variable {C} {F : SimpleGraph (Piece x₀ C.surfaceᶜ)}

/-- It is a part of the surface. -/
theorem cutPart_subset : cutPart C F ⊆ C.surface := fun _ h => h.1

/-- A path in a component of the surface gives an edge over this component. -/
theorem mem_cutPart_iff
    (hF : ∀ (g : FundamentalGroup M x₀) {a b}, F.Adj a b → F.Adj (g • a) (g • b)) {y z : M}
    (h : JoinedIn C.surface y z) (hy : y ∈ C.surface) (p : Quotient x₀ y) :
    z ∈ cutPart C F ↔ ¬ F.Adj (C.minus (Piece.of hy p)) (C.plus (Piece.of hy p)) := by
  constructor
  · rintro ⟨hz, q, hq⟩ h1
    obtain ⟨g, hg⟩ := exists_smul_of_joinedIn h hy hz p q
    rw [← hg, C.minus_smul, C.plus_smul] at hq
    exact hq (hF g h1)
  · obtain ⟨η, hη⟩ := h
    refine fun h1 => ⟨η.target ▸ hη 1, p.trans (qmk η), ?_⟩
    rwa [Piece.of_trans hy _ p η hη]

/-- It consists of components of the surface. -/
theorem isClopen_cutPart [LocallyPathConnectedSpace M] [PathConnectedSpace M]
    (hF : ∀ (g : FundamentalGroup M x₀) {a b}, F.Adj a b → F.Adj (g • a) (g • b)) :
    IsClopen (Subtype.val ⁻¹' cutPart C F : Set C.surface) := by
  have := C.locallyPathConnectedSpace_surface
  have key {y z : C.surface} (h : Joined y z) : (y : M) ∈ cutPart C F ↔ (z : M) ∈ cutPart C F := by
    obtain ⟨η⟩ := h
    have hj : JoinedIn C.surface (y : M) z := ⟨η.map continuous_subtype_val, fun t => (η t).2⟩
    have p := qmk (PathConnectedSpace.somePath x₀ (y : M))
    rw [mem_cutPart_iff hF hj y.2 p, mem_cutPart_iff hF (.refl y.2) y.2 p]
  constructor
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    exact Filter.mem_of_superset ((IsOpen.pathComponent y).mem_nhds (mem_pathComponent_self y))
      fun z hz h => hy ((key hz).2 h)
  · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    exact Filter.mem_of_superset ((IsOpen.pathComponent y).mem_nhds (mem_pathComponent_self y))
      fun z hz => (key hz).1 hy

/-- The two sides of an edge of the subgraph lie in one piece of the smaller cut. -/
theorem ofSubset_minus_eq {N : Set M} (hN : N ⊆ C.surface) {y : M} (hy : y ∈ C.surface)
    (hyN : y ∉ N) (p : Quotient x₀ y) :
    Piece.ofSubset (compl_subset_compl.2 hN) (C.minus (Piece.of hy p)) =
      Piece.ofSubset (compl_subset_compl.2 hN) (C.plus (Piece.of hy p)) := by
  have key (u : I) : C.fibrePath ⟨y, hy⟩ (-1) 1 u ∈ Nᶜ := fun hu => by
    have h0 := hN hu
    rw [C.fibrePath_apply, C.collar_mem_surface_iff] at h0
    rw [C.fibrePath_apply, h0, C.collar_zero] at hu
    exact hyN hu
  change Piece.of _ (p.trans (C.out ⟨y, hy⟩ (-1))) = Piece.of _ (p.trans (C.out ⟨y, hy⟩ 1))
  rw [← C.out_trans ⟨y, hy⟩ (-1) 1, ← Path.Homotopic.Quotient.trans_assoc]
  exact (Piece.of_trans _ _ _ _ key).symm

section Tree

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc

/-- **The pieces of the smaller cut.** Two lifted pieces lie in one lifted piece of the cut along
the part of the surface that is given by a subgraph if and only if the subgraph joins them. -/
theorem reachable_iff_ofSubset_eq (hFC : F ≤ C.graph x₀)
    (hF : ∀ (g : FundamentalGroup M x₀) {a b}, F.Adj a b → F.Adj (g • a) (g • b))
    {u v : Piece x₀ C.surfaceᶜ} : F.Reachable u v ↔
      Piece.ofSubset (compl_subset_compl.2 (cutPart_subset (F := F))) u =
        Piece.ofSubset (compl_subset_compl.2 cutPart_subset) v := by
  let D := subCut C cutPart_subset (isClopen_cutPart hF)
  let f : Piece x₀ C.surfaceᶜ → Piece x₀ D.surfaceᶜ :=
    Piece.ofSubset (compl_subset_compl.2 cutPart_subset)
  change _ ↔ f u = f v
  -- edges of the subgraph collapse
  have h0 {a b} (h : F.Adj a b) : f a = f b := by
    have key {y : M} (hy : y ∈ C.surface) (p : Quotient x₀ y)
        (h : F.Adj (C.minus (Piece.of hy p)) (C.plus (Piece.of hy p))) :
        f (C.minus (Piece.of hy p)) = f (C.plus (Piece.of hy p)) :=
      ofSubset_minus_eq cutPart_subset hy
        (fun hyN => (mem_cutPart_iff hF (.refl hy) hy p).1 hyN h) p
    rcases (C.graph_adj_iff hloc).1 (hFC h) with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      obtain ⟨y, hy, p, rfl⟩ := e.exists_of
    exacts [key hy p h, (key hy p h.symm).symm]
  -- the other edges are those of the smaller cut
  have h1 {a b} (h : (C.graph x₀).Adj a b) (hF' : ¬ F.Adj a b) : ∃ e : Piece x₀ D.surface,
      s(C.minus (Piece.ofSubset cutPart_subset e), C.plus (Piece.ofSubset cutPart_subset e)) =
        s(a, b) := by
    rcases (C.graph_adj_iff hloc).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      obtain ⟨y, hy, p, rfl⟩ := e.exists_of
    · exact ⟨Piece.of ((mem_cutPart_iff hF (.refl hy) hy p).2 hF') p, rfl⟩
    · exact ⟨Piece.of ((mem_cutPart_iff hF (.refl hy) hy p).2 fun h => hF' h.symm) p,
        Sym2.eq_swap⟩
  have h2 (e : Piece x₀ D.surface) : f (C.minus (Piece.ofSubset cutPart_subset e)) = D.minus e ∧
      f (C.plus (Piece.ofSubset cutPart_subset e)) = D.plus e := by
    obtain ⟨y, hy, p, rfl⟩ := e.exists_of
    exact ⟨rfl, rfl⟩
  have h3 {a b} (h : (C.graph x₀).Adj a b) (hF' : ¬ F.Adj a b) : (D.graph x₀).Adj (f a) (f b) := by
    obtain ⟨e, he⟩ := h1 h hF'
    have h4 := D.adj_ends hloc e
    rw [← (h2 e).1, ← (h2 e).2] at h4
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h4, h4.symm]
  constructor
  · rintro ⟨W⟩
    induction W with
    | nil => rfl
    | cons h _ ih => exact (h0 h).trans ih
  intro h
  obtain ⟨W, hW⟩ := (C.isTree_graph hloc).connected.exists_isPath u v
  induction W with
  | nil => exact .refl _
  | @cons a c b hac W ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hW
    by_cases hF' : F.Adj a c
    · exact hF'.reachable.trans (ih ((h0 hF').symm.trans h) hW.1)
    · refine (SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1
        (D.isTree_graph hloc).isAcyclic (h3 hac hF')) ?_).elim
      have h4 : s(a, c) ∉ W.edges := fun h => hW.2 (W.fst_mem_support_of_mem_edges h)
      have h5 := reachable_of_collapse f (K := (D.graph x₀).deleteEdges {s(f a, f c)})
        (fun x y hxy => ?_) (W.toDeleteEdge _ h4).reachable
      · exact h.symm ▸ h5.symm
      · rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
        by_cases hxy' : F.Adj x y
        · exact .inl (h0 hxy')
        · refine .inr ⟨h3 hxy.1 hxy', fun h6 => hxy.2 ?_⟩
          obtain ⟨e, he⟩ := h1 hxy.1 hxy'
          obtain ⟨e', he'⟩ := h1 hac hF'
          have h7 : s(D.minus e, D.plus e) = s(D.minus e', D.plus e') := by
            rw [← (h2 e).1, ← (h2 e).2, ← (h2 e').1, ← (h2 e').2]
            exact (congrArg (Sym2.map f) he).trans (h6.trans (congrArg (Sym2.map f) he').symm)
          obtain rfl : e = e' := by
            rcases Sym2.eq_iff.1 h7 with h | h
            exacts [D.ends_injective hloc h.1 h.2, (D.minus_ne_plus hloc e e' h).elim]
          exact he.symm.trans he'

end Tree

end UniversalPairing
