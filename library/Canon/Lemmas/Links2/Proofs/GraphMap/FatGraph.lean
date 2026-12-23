/-
The maps of fat graphs in the proofs and the official maps of graphs.
-/
import Canon.Lemmas.Links2.Graph.Edge
import Canon.Lemmas.Links2.Graph.Subdivision
import Canon.Lemmas.Surface.FatGraph.Defs
import Canon.Published2.GraphMap.TransitionMatrix
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Maps of fat graphs in the proofs and the official maps of graphs

The proofs on mapping classes work with the darts of a fat graph: a vertex is a cycle of the
rotation, and a map sends every dart to an edge path and marks the image of its tail by a dart
there.  Forgetting the cyclic orders, these are the official graphs and the official maps of
graphs, with the same edge paths, strands and subdivisions.

## Main statements

* `Published2.Links.FatGraphMap.graph`: the graph of a fat graph of the proofs.
* `Published2.Links.FatGraphMap.isEdgePath_iff`: the edge paths agree.
* `Published2.Links.FatGraphMap.graphMap`: the official map of graphs, with
  `graphMap_surjective` and `graphMap_eq_iff`.
* `Published2.Links.FatGraphMap.strandEquiv`: the strands agree, with what lies under them
  (`over_strandEquiv`), their reversal (`reverse_strandEquiv_eq_iff`) and the vertices at which
  they start (`source_strandEquiv_eq_iff`).
* `Published2.Links.FatGraphMap.transitionMatrix_graphMap`: the transition matrices.
* `Published2.Links.FatGraphMap.facePerm_combinatorialMap`: the boundary cycles agree.
-/

open Equiv.Perm

namespace Published2.Links.FatGraphMap

variable {G H : Surface.FatGraph}

/-- The graph of a fat graph of the proofs.  Its vertices are the cycles of the rotation, and its
oriented edges are the darts, each of which starts at its own cycle. -/
def graph (G : Surface.FatGraph) : LinkGraph (Quotient (SameCycle.setoid G.σ)) G.Dart where
  reverse := G.τ
  reverse_reverse := G.τ_τ
  reverse_ne := G.τ_ne
  target d := Quotient.mk _ (G.τ d)

/-- A dart starts at its own cycle. -/
theorem source_graph (d : G.Dart) : (graph G).source d = Quotient.mk _ d :=
  congrArg (Quotient.mk _) (G.τ_τ d)

/-- **Darts at one vertex**: in the proofs two darts leave the same vertex exactly if they lie in
one cycle of the rotation. -/
theorem sameVertex_iff_sameCycle {a b : G.Dart} : G.SameVertex a b ↔ G.σ.SameCycle a b :=
  Iff.rfl

/-- Two darts leave the same vertex in the proofs exactly if they have the same source as oriented
edges of the graph. -/
theorem sameVertex_iff_source_eq {a b : G.Dart} :
    G.SameVertex a b ↔ (graph G).source a = (graph G).source b := by
  rw [source_graph, source_graph]
  exact (Quotient.eq (r := SameCycle.setoid G.σ)).symm

/-- **Edge paths agree**: a list of darts is an edge path of the proofs exactly if it is one of the
graph. -/
theorem isEdgePath_iff {u v : G.Dart} {l : List G.Dart} :
    Graph.IsEdgePath (graph G) (Quotient.mk _ u) l (Quotient.mk _ v) ↔ G.IsWalk u l v := by
  induction l generalizing u with
  | nil => exact Quotient.eq
  | cons a l ih =>
    refine and_congr ?_ ih
    rw [source_graph, eq_comm]
    exact Quotient.eq

/-- The inverse of an edge path is the reversed path of the proofs. -/
theorem inverse_eq_revWalk (l : List G.Dart) : Graph.inverse (graph G) l = G.revWalk l :=
  List.map_reverse.symm

/-! ### Maps -/

/-- The official map of graphs of a map of fat graphs of the proofs.  It forgets which dart marks
the image of a vertex. -/
def graphMap (g : Surface.FatGraph.WalkMap G H) : GraphMap (graph G) (graph H) where
  onVertex := Quotient.lift (fun d => Quotient.mk _ (g.base d)) fun a b hab => by
    obtain ⟨n, rfl⟩ : SameCycle G.σ a b := hab
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, mul_apply, ← ih]
      exact Quotient.sound (g.base_σ a)
    | pred n ih =>
      rw [zpow_sub_one, mul_apply, ← ih]
      refine (Quotient.sound ?_).symm
      have h := g.base_σ (G.σ⁻¹ a)
      rwa [← mul_apply, mul_inv_cancel, one_apply] at h
  onEdge := g.word
  isEdgePath_onEdge d := by
    rw [source_graph]
    exact isEdgePath_iff.2 (g.isWalk d)
  onEdge_reverse d := (g.word_τ d).trans (inverse_eq_revWalk _).symm

/-- **Every official map of graphs arises** from a map of fat graphs of the proofs. -/
theorem graphMap_surjective :
    Function.Surjective fun g : Surface.FatGraph.WalkMap G H => graphMap g := by
  intro f
  have hf : ∀ d : G.Dart, Quotient.mk _ (f.onVertex (Quotient.mk _ d)).out =
      f.onVertex (Quotient.mk _ d) := fun d => Quotient.out_eq _
  refine ⟨{ base := fun d => (f.onVertex (Quotient.mk _ d)).out
            word := f.onEdge
            base_σ := fun d => ?_
            word_τ := fun d => (f.onEdge_reverse d).trans (inverse_eq_revWalk _)
            isWalk := fun d => ?_ }, GraphMap.ext (funext fun v => ?_) rfl⟩
  · refine Quotient.exact ((hf d).trans (Eq.trans ?_ (hf (G.σ d)).symm))
    exact congrArg f.onVertex (Quotient.sound (sameCycle_apply_right.2 (SameCycle.refl _ _)))
  · refine isEdgePath_iff.1 ?_
    rw [hf, hf]
    have h := f.isEdgePath_onEdge d
    rwa [source_graph] at h
  · obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
    exact hf d

/-- Two maps of the proofs give the same official map exactly if they send the darts to the same
edge paths and the vertices to the same vertices. -/
theorem graphMap_eq_iff {g g' : Surface.FatGraph.WalkMap G H} :
    graphMap g = graphMap g' ↔ g.word = g'.word ∧ ∀ d, H.SameVertex (g.base d) (g'.base d) := by
  refine ⟨fun h => ⟨congrArg GraphMap.onEdge h, fun d => ?_⟩, fun h =>
    GraphMap.ext (funext fun v => ?_) h.1⟩
  · exact (Quotient.eq (r := SameCycle.setoid H.σ)).1
      (congrFun (congrArg GraphMap.onVertex h) (Quotient.mk _ d))
  · obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
    exact Quotient.sound (h.2 d)

/-- **Images of edge paths agree.** -/
theorem mapPath_graphMap (g : Surface.FatGraph.WalkMap G H) (l : List G.Dart) :
    (graphMap g).mapPath l = g.wordImage l := rfl

/-! ### Strands -/

/-- **The strands agree**: a strand of the proofs is a dart with a number less than the length of
its image, and so is an official strand. -/
def strandEquiv (g : Surface.FatGraph.WalkMap G H) :
    Surface.FatGraph.Strand g.word ≃ (graphMap g).Strand where
  toFun s := ⟨s.1, s.2, s.2.2⟩
  invFun s := ⟨s.edge, s.index, s.index_lt⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {g : Surface.FatGraph.WalkMap G H}

/-- A strand lies over the same dart of the target in both senses. -/
theorem over_strandEquiv (s : Surface.FatGraph.Strand g.word) :
    (graphMap g).over (strandEquiv g s) = s.over := rfl

/-- One strand is the reverse of another in the proofs exactly if it is its reverse in the
subdivided graph. -/
theorem reverse_strandEquiv_eq_iff {s t : Surface.FatGraph.Strand g.word} :
    (graphMap g).subdivision.reverse (strandEquiv g s) = strandEquiv g t ↔ s.IsRev t := by
  have hs := s.2.2
  rw [GraphMap.Strand.ext_iff, eq_comm]
  refine and_congr Iff.rfl ?_
  change (g.word s.1).length - 1 - (s.2 : ℕ) = t.2 ↔ _
  omega

/-- Two strands start at one vertex in the proofs exactly if they have the same source in the
subdivided graph. -/
theorem source_strandEquiv_eq_iff {s t : Surface.FatGraph.Strand g.word} :
    (graphMap g).subdivision.source (strandEquiv g s) =
      (graphMap g).subdivision.source (strandEquiv g t) ↔ s.SameVertex t := by
  have hs := s.2.2
  rw [GraphMap.source_subdivision_eq_iff]
  refine or_congr (and_congr Iff.rfl (and_congr Iff.rfl sameVertex_iff_source_eq.symm))
    (and_congr Nat.pos_iff_ne_zero (or_congr ?_ (and_congr Iff.rfl ?_)))
  · rw [(strandEquiv g).injective.eq_iff, eq_comm]
  · change (t.2 : ℕ) = (g.word s.1).length - s.2 ↔ _
    omega

/-! ### The transition matrix and the boundary cycles -/

/-- **The transition matrices**: the official matrix counts how often the image of an edge runs
over another edge in either direction, the matrix of the proofs counts the two directions
separately. -/
theorem transitionMatrix_graphMap (g : Surface.FatGraph.FatMap G H) (d : G.Dart) (e : H.Dart) :
    ((graphMap g.toWalkMap).transitionMatrix (Graph.edge _ e) (Graph.edge _ d) : ℝ) =
      g.matrix d e + g.matrix d (H.τ e) := by
  classical
  have key : ∀ l : List H.Dart, (l.countP fun k => Graph.edge (graph H) k = Graph.edge _ e) =
      l.count e + l.count (H.τ e) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.countP_cons, List.count_cons, List.count_cons, ih]
      have hne := H.τ_ne e
      have hk : Graph.edge (graph H) k = Graph.edge _ e ↔ k = e ∨ k = H.τ e := by
        rw [eq_comm, Graph.edge_eq_edge_iff]
        rfl
      simp only [hk, decide_eq_true_eq, beq_iff_eq]
      by_cases h : k = e
      · subst h
        simp [hne.symm]
        omega
      · by_cases h' : k = H.τ e
        · subst h'
          simp [hne]
          omega
        · simp [h, h']
  change (((g.word d).countP _ : ℕ) : ℝ) = ((g.word d).count e : ℕ) + ((g.word d).count _ : ℕ)
  rw [← Nat.cast_add]
  congr 1
  convert key (g.word d)

/-- The official combinatorial map of a fat graph of the proofs.  The rotation of the proofs is
clockwise, so the official one is its inverse. -/
noncomputable def combinatorialMap (G : Surface.FatGraph) : CombinatorialMap where
  H := G.Dart
  fintype := inferInstance
  decEq := Classical.decEq _
  rot := G.σ⁻¹
  opp := Function.Involutive.toPerm G.τ G.τ_τ
  opp_opp := G.τ_τ
  opp_ne := G.τ_ne

/-- **The boundary cycles agree**: the dart after a dart along the boundary is the same in the
proofs and in the official sense. -/
theorem facePerm_combinatorialMap (d : G.Dart) :
    (combinatorialMap G).facePerm d = G.next d := rfl

/-- Every official combinatorial map is that of a fat graph of the proofs. -/
theorem exists_combinatorialMap_eq (Γ : CombinatorialMap) :
    ∃ G : Surface.FatGraph, combinatorialMap G = Γ := by
  refine ⟨{ Dart := Γ.H, σ := Γ.rot⁻¹, τ := Γ.opp, τ_τ := Γ.opp_opp, τ_ne := Γ.opp_ne, marked := ∅
            σ_mem_marked := fun _ => Iff.rfl }, ?_⟩
  simp only [combinatorialMap, inv_inv]
  obtain ⟨H, rot, opp, h, h'⟩ := Γ
  congr 1
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · exact Equiv.ext fun _ => rfl

end Published2.Links.FatGraphMap
