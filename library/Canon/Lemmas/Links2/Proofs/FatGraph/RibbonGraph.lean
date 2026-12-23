/-
The fat graphs of the proofs and the official ribbon graphs.
-/
import Canon.Lemmas.Links2.CombinatorialMap.Edge
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.Collapse.Chart

/-!
# Fat graphs and ribbon graphs

A fat graph `Surface.FatGraph` of the proofs is an official ribbon graph `CombinatorialMap` in which
some vertices are marked. The darts and the reversal are the same, and the rotation is reversed: it
is clockwise in a fat graph.

## Main definitions

* `Published2.Links.FatGraph.toRibbonGraph`: the ribbon graph of a fat graph.
* `Published2.Links.FatGraph.ofRibbonGraph`: the fat graph of a ribbon graph with marked vertices.

## Main results

* `Published2.Links.FatGraph.ofRibbonGraph_toRibbonGraph`,
  `Published2.Links.FatGraph.toRibbonGraph_ofRibbonGraph`: the two are inverse to each other.
* `Published2.Links.FatGraph.isOnEdge_iff`: a dart is on the edge of another one exactly when the
  two darts have the same edge in the ribbon graph.
* `Published2.Links.FatGraph.nextPerm_eq_facePerm`, `Published2.Links.FatGraph.face_eq_face_iff`:
  the boundary cycles of a fat graph are the cycles of the face permutation.
-/

noncomputable section

namespace Published2.Links.FatGraph

/-- The official ribbon graph of a fat graph: the same darts with the same reversal, and the
rotation turned round. The marks of the vertices are forgotten. -/
def toRibbonGraph (G : Surface.FatGraph) : CombinatorialMap where
  H := G.Dart
  decEq := Classical.decEq _
  rot := G.σ.symm
  opp := Function.Involutive.toPerm G.τ G.τ_τ
  opp_opp := G.τ_τ
  opp_ne := G.τ_ne

/-- A ribbon graph with marked vertices as a fat graph. The marked vertices are given by the set `s`
of the darts at them. -/
def ofRibbonGraph (Γ : CombinatorialMap) (s : Set Γ.H) (hs : ∀ h, Γ.rot h ∈ s ↔ h ∈ s) :
    Surface.FatGraph where
  Dart := Γ.H
  σ := Γ.rot.symm
  τ := Γ.opp
  τ_τ := Γ.opp_opp
  τ_ne := Γ.opp_ne
  marked := s
  σ_mem_marked h := by rw [← hs, Equiv.apply_symm_apply]

/-- The marked vertices of a fat graph are a set of vertices of its ribbon graph. -/
theorem symm_mem_marked (G : Surface.FatGraph) (d : G.Dart) :
    G.σ.symm d ∈ G.marked ↔ d ∈ G.marked := by
  rw [← G.σ_mem_marked, G.σ.apply_symm_apply]

/-- A fat graph is given by its ribbon graph and its marked vertices. -/
theorem ofRibbonGraph_toRibbonGraph (G : Surface.FatGraph) :
    ofRibbonGraph (toRibbonGraph G) G.marked (symm_mem_marked G) = G :=
  rfl

/-- Two ribbon graphs with the same darts, rotation and involution are equal. -/
theorem ribbonGraph_ext {H : Type} {i i' : Fintype H} {j j' : DecidableEq H}
    {rot opp opp' : Equiv.Perm H} {h₁ : ∀ h, opp (opp h) = h} {h₂ : ∀ h, opp h ≠ h}
    {h₁' : ∀ h, opp' (opp' h) = h} {h₂' : ∀ h, opp' h ≠ h} (h : opp = opp') :
    @CombinatorialMap.mk H i j rot opp h₁ h₂ = @CombinatorialMap.mk H i' j' rot opp' h₁' h₂' := by
  subst h
  obtain rfl := Subsingleton.elim i i'
  obtain rfl := Subsingleton.elim j j'
  rfl

/-- Every ribbon graph with any marked vertices comes from a fat graph. -/
theorem toRibbonGraph_ofRibbonGraph (Γ : CombinatorialMap) (s : Set Γ.H)
    (hs : ∀ h, Γ.rot h ∈ s ↔ h ∈ s) : toRibbonGraph (ofRibbonGraph Γ s hs) = Γ :=
  ribbonGraph_ext (Equiv.ext fun _ => rfl)

variable (G : Surface.FatGraph)

/-- **The edge of a dart**: a dart `d` is on the edge of the dart `e` of a fat graph exactly when
`d` and `e` have the same edge in the official ribbon graph. -/
theorem isOnEdge_iff (e d : G.Dart) :
    Surface.FatGraph.IsOnEdge e d ↔ (toRibbonGraph G).edge d = (toRibbonGraph G).edge e :=
  ((CombinatorialMap.edge_eq_edge_iff (toRibbonGraph G) e d).symm).trans eq_comm

/-- The same for a ribbon graph: two darts have the same edge exactly when, in the fat graph with
any marked vertices, one is on the edge of the other. -/
theorem edge_eq_edge_iff_isOnEdge (Γ : CombinatorialMap) (s : Set Γ.H)
    (hs : ∀ h, Γ.rot h ∈ s ↔ h ∈ s) (e d : Γ.H) :
    Γ.edge d = Γ.edge e ↔ Surface.FatGraph.IsOnEdge (G := ofRibbonGraph Γ s hs) e d :=
  eq_comm.trans (CombinatorialMap.edge_eq_edge_iff Γ e d)

/-- The step along the boundary cycles of a fat graph is the face permutation of its ribbon
graph. -/
theorem nextPerm_eq_facePerm : G.nextPerm = (toRibbonGraph G).facePerm :=
  rfl

/-- Two darts of a fat graph have the same boundary cycle exactly when they are in one cycle of the
face permutation of its ribbon graph. -/
theorem face_eq_face_iff (d e : G.Dart) :
    G.face d = G.face e ↔ (toRibbonGraph G).facePerm.SameCycle d e :=
  Quotient.eq

end Published2.Links.FatGraph

end
