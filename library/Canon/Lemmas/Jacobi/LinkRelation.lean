import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# The generalised link relation

In every space of Jacobi diagrams on a skeleton, the sum of the diagrams in which a leg `ℓ` is
merged into the other legs of a union of connected components of the graph vanishes. This is the
Kirchhoff law for the edge of `ℓ`, carried from the space of graphs modulo AS and IHX to the space
of diagrams on a skeleton by the linear map that replaces the graph of a given diagram.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- Every trivalent vertex is joined to a leg by a chain of edges. -/
def LegLinked (G : Diagram V L) : Prop :=
  ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l)

theorem LegLinked.map_equiv {G : Diagram V L} (h : G.LegLinked) (f : V ≃ W) (e : L ≃ M) :
    (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) e)).LegLinked := by
  intro w
  obtain ⟨l, hl⟩ := h (f.symm w)
  refine ⟨e l, ?_⟩
  have := hl.map_equiv f e
  simpa using this

theorem legLinked_relabel_iff {G : Diagram V L} (f : V ≃ W) :
    (G.relabel f).LegLinked ↔ G.LegLinked := by
  refine ⟨fun h => ?_, fun h => h.map_equiv f (Equiv.refl L)⟩
  have h' : ((G.relabel f).relabel f.symm).LegLinked := h.map_equiv f.symm (Equiv.refl L)
  rwa [relabel_relabel, Equiv.self_trans_symm, relabel_refl] at h'

variable [DecidableEq V] [DecidableEq L]

theorem legLinked_conj_swap_slots_iff {G : Diagram V L} (v : V) (i j : Fin 3) :
    (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).LegLinked ↔ G.LegLinked := by
  refine ⟨fun h u => ?_, fun h u => (h u).imp fun _ hl => hl.conj_swap_slots v i j⟩
  obtain ⟨l, hl⟩ := h u
  refine ⟨l, ?_⟩
  have := hl.conj_swap_slots v i j
  rwa [conj_swap_conj_swap] at this

theorem legLinked_conj_swap_ihx_iff {G : Diagram V L} {v w : V}
    (hD : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (w, j)))).LegLinked ↔ G.LegLinked := by
  refine ⟨fun h u => ?_, fun h u => (h u).imp fun _ hl => hl.conj_swap_ihx hD hi hj⟩
  obtain ⟨l, hl⟩ := h u
  refine ⟨l, ?_⟩
  have := hl.conj_swap_ihx (conj_swap_pair_zero hD hi hj) hi hj
  rwa [conj_swap_conj_swap] at this

omit [DecidableEq V] [DecidableEq L] in
/-- Letting a permutation of the half-edges act on a graph that is carried over from a matching
of another set. -/
theorem ofPerm_conj {α : Type*} [Finite V] [Finite L] (e : α ≃ HalfEdge V L) (p : Equiv.Perm α)
    (hp : ∀ a, p (p a) = a) (hp' : ∀ a, p a ≠ a) (g : Equiv.Perm (HalfEdge V L)) :
    (ofPerm e p hp hp').conj g = ofPerm (e.trans g) p hp hp' :=
  Diagram.ext fun _ => rfl

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- The diagram with the legs of `D`, at their sites, and another graph on these legs. -/
def withGraph (D : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V D.L)
    (h : G.LegLinked) : TangleDiagram S where
  V := V
  L := D.L
  graph := G
  legs := D.legs
  legs_nodup := D.legs_nodup
  legs_disjoint := D.legs_disjoint
  legs_cover := D.legs_cover
  linked_leg := h

/-- Two diagrams with the same vertices, legs and lists of legs and with equal graphs are
equal. -/
theorem withGraph_congr (D : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V]
    {G G' : Diagram V D.L} (hG : G = G') (h : G.LegLinked) (h' : G'.LegLinked) :
    D.withGraph G h = D.withGraph G' h' := by
  subst hG
  rfl

/-- Renaming the vertices of the new graph gives an identified diagram. -/
theorem Iso.withGraph_relabel (κ : S → SiteKind) (D : TangleDiagram S) {V W : Type} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (G : Diagram V D.L) (e : V ≃ W) (h : G.LegLinked)
    (h' : (G.relabel e).LegLinked) : Iso κ (D.withGraph G h) (D.withGraph (G.relabel e) h') := by
  refine ⟨e, Equiv.refl _, rfl, fun s => ?_⟩
  change (κ s).SameLegs (D.legs s) ((D.legs s).map id)
  rw [List.map_id]
  cases κ s
  · rfl
  · exact List.IsRotated.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _

end TangleDiagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

open Classical in
/-- The linear map from the space of graphs on the legs of a diagram `D`, modulo AS and IHX, to
the space of diagrams on the skeleton of `D`: a graph in which every trivalent vertex is joined
to a leg goes to the class of the diagram with this graph and the legs of `D`, and any other graph
goes to zero. -/
def ofGraph (D : TangleDiagram S) : Space k D.L →ₗ[k] TangleSpace k κ :=
  Space.lift (fun n G => if h : G.LegLinked then of k κ (D.withGraph G h) else 0)
    (fun n G e => by
      by_cases h : G.LegLinked
      · have h' : (G.relabel e).LegLinked := (legLinked_relabel_iff e).mpr h
        rw [dif_pos h, dif_pos h']
        exact of_iso (Iso.withGraph_relabel κ D G e h h')
      · have h' : ¬ (G.relabel e).LegLinked := fun h' => h ((legLinked_relabel_iff e).mp h')
        rw [dif_neg h, dif_neg h'])
    (fun n G v i j hij => by
      by_cases h : G.LegLinked
      · have h' : (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).LegLinked :=
          (legLinked_conj_swap_slots_iff v i j).mpr h
        rw [dif_pos h, dif_pos h']
        exact of_swapSlots (D.withGraph G h) v hij
      · have h' : ¬ (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).LegLinked :=
          fun h' => h ((legLinked_conj_swap_slots_iff v i j).mp h')
        rw [dif_neg h, dif_neg h', neg_zero])
    (fun n G v w hvw hD => by
      by_cases h : G.LegLinked
      · have h1 : (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).LegLinked :=
          (legLinked_conj_swap_ihx_iff hD (by decide) (by decide)).mpr h
        have h2 : (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).LegLinked :=
          (legLinked_conj_swap_ihx_iff hD (by decide) (by decide)).mpr h
        rw [dif_pos h, dif_pos h1, dif_pos h2]
        exact of_ihx (D.withGraph G h) hD hvw
      · have h1 : ¬ (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).LegLinked :=
          fun h' => h ((legLinked_conj_swap_ihx_iff hD (by decide) (by decide)).mp h')
        have h2 : ¬ (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).LegLinked :=
          fun h' => h ((legLinked_conj_swap_ihx_iff hD (by decide) (by decide)).mp h')
        rw [dif_neg h, dif_neg h1, dif_neg h2, add_zero])

/-- The value of `ofGraph` on the class of a graph, on any finite set of vertices, in which every
trivalent vertex is joined to a leg. -/
theorem ofGraph_cls (D : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V]
    (G : Diagram V D.L) (h : G.LegLinked) :
    ofGraph κ D (G.cls k) = of k κ (D.withGraph G h) := by
  have h' : (G.relabel (Fintype.equivFin V)).LegLinked := (legLinked_relabel_iff _).mpr h
  rw [Diagram.cls, ofGraph, Space.lift_of, dif_pos h']
  exact of_iso (Iso.withGraph_relabel κ D G _ h h')

end TangleSpace

namespace Diagram

variable {V L : Type*} [DecidableEq L]

/-- The bijection used to cut the edge of the leg `ℓ` off its leg and to close it by a new
trivalent vertex `none` with a loop: the half-edge of `ℓ` becomes slot `0` of `none`, and two new
half-edges become the slots `1` and `2`. -/
def cutEquiv (ℓ : L) : HalfEdge V L ⊕ Fin 2 ≃ HalfEdge (Option V) {l : L // l ≠ ℓ} where
  toFun
    | Sum.inl (Sum.inl (v, i)) => Sum.inl (some v, i)
    | Sum.inl (Sum.inr l) => if h : l = ℓ then Sum.inl (none, 0) else Sum.inr ⟨l, h⟩
    | Sum.inr i => if i = 0 then Sum.inl (none, 1) else Sum.inl (none, 2)
  invFun
    | Sum.inl (some v, i) => Sum.inl (Sum.inl (v, i))
    | Sum.inl (none, i) =>
      if i = 0 then Sum.inl (Sum.inr ℓ) else if i = 1 then Sum.inr 0 else Sum.inr 1
    | Sum.inr l => Sum.inl (Sum.inr l.1)
  left_inv x := by
    rcases x with (⟨v, i⟩ | l) | i
    · rfl
    · by_cases h : l = ℓ
      · subst h; simp
      · simp [h]
    · fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨_ | v, i⟩ | ⟨l, hl⟩
    · fin_cases i <;> simp
    · rfl
    · simp [hl]

/-- The graph in which the edge of the leg `ℓ` is cut off its leg and closed by a new trivalent
vertex `none` with a loop on its slots `1` and `2`. -/
def cutLeg (G : Diagram V L) (ℓ : L) : Diagram (Option V) {l : L // l ≠ ℓ} :=
  haveI := G.finite_vertices
  haveI := G.finite_legs
  ofPerm (cutEquiv ℓ) (Equiv.sumCongr G.pair (Equiv.swap 0 1))
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [G.pair_ne]
      · fin_cases a <;> simp)

theorem cutLeg_pair_loop (G : Diagram V L) (ℓ : L) :
    (G.cutLeg ℓ).pair (Sum.inl (none, 1)) = Sum.inl (none, 2) := by
  simp [cutLeg, ofPerm, cutEquiv]

theorem cutLeg_pair_cutEquiv (G : Diagram V L) (ℓ : L) (y : HalfEdge V L) :
    (G.cutLeg ℓ).pair (cutEquiv ℓ (Sum.inl y)) = cutEquiv ℓ (Sum.inl (G.pair y)) := by
  simp [cutLeg, ofPerm]

variable [DecidableEq V]

/-- Merging the leg `ℓ` into the leg `p` amounts to cutting the edge of `ℓ` off, moving the new
vertex onto the edge of `p`, and exchanging two of its half-edges. -/
theorem fuseEquiv_eq_cutEquiv (p ℓ : L) (h : p ≠ ℓ) :
    fuseEquiv (V := V) p ℓ h = ((cutEquiv ℓ).trans
      (Equiv.swap (Sum.inr ⟨p, h⟩) (Sum.inl (none, 2)))).trans
        (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
  ext x
  rcases x with (⟨v, i⟩ | l) | i
  · simp [fuseEquiv, cutEquiv, Equiv.swap_apply_def]
  · by_cases hl : l = ℓ
    · subst hl
      simp [fuseEquiv, cutEquiv, Equiv.swap_apply_def]
    · by_cases hl' : l = p
      · subst hl'
        simp [fuseEquiv, cutEquiv, Equiv.swap_apply_def, hl]
      · simp [fuseEquiv, cutEquiv, Equiv.swap_apply_def, hl, hl']
  · fin_cases i <;> simp [fuseEquiv, cutEquiv, Equiv.swap_apply_def]

variable {R : Type*} [CommRing R] [Fintype V] [Fintype L]

/-- The Kirchhoff law for the edge of a leg `ℓ` that is cut off: moving its new end onto the
edges of the other legs of a union `P` of components gives classes with sum zero. -/
theorem sum_cls_cutLeg_conj [Invertible (2 : R)] (G : Diagram V L) (ℓ : L) (P : Set (V ⊕ L))
    [DecidablePred (· ∈ P)] (hP : ∀ a b, G.Adj a b → a ∈ P → b ∈ P) :
    ∑ v : {l : L // l ≠ ℓ}, (if Sum.inr v.1 ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).cls R else 0) = 0 := by
  have hloop := G.cutLeg_pair_loop ℓ
  let emb : HalfEdge V L ↪ HalfEdge (Option V) {l : L // l ≠ ℓ} :=
    ⟨fun y => cutEquiv ℓ (Sum.inl y), fun a b h => Sum.inl_injective ((cutEquiv ℓ).injective h)⟩
  let T := (Finset.univ.filter (fun y : HalfEdge V L => vertexOf y ∈ P)).map emb
  have hT : ∀ h ∈ T, (G.cutLeg ℓ).pair h ∈ T := by
    intro h hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hh
    rw [Finset.mem_filter] at hy
    refine Finset.mem_map.mpr ⟨G.pair y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ _ (G.adj_pair y) hy.2⟩, ?_⟩
    exact (G.cutLeg_pair_cutEquiv ℓ y).symm
  have hn : ∀ j : Fin 3, j ≠ 0 → Sum.inl (none, j) ∉ T := by
    intro j hj hh
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hh
    rcases y with ⟨v, i⟩ | l
    · simp [emb, cutEquiv] at hy
    · by_cases hl : l = ℓ
      · simp [emb, cutEquiv, hl] at hy
        exact hj hy.symm
      · simp [emb, cutEquiv, hl] at hy
  have key := kirchhoff_sum (R := R) (G.cutLeg ℓ) hloop T hT (hn 1 (by decide)) (hn 2 (by decide))
  rw [Finset.sum_map, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type] at key
  have h1 : ∑ x : V, ∑ y : Fin 3, (if vertexOf (Sum.inl (x, y) : HalfEdge V L) ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inl (x, y))) (Sum.inl (none, 2)))).cls R else 0)
      = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : (Sum.inl w : V ⊕ L) ∈ P
    · have e : ∀ y : Fin 3, (if vertexOf (Sum.inl (w, y) : HalfEdge V L) ∈ P then
          ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inl (w, y))) (Sum.inl (none, 2)))).cls R
          else 0) = ((G.cutLeg ℓ).conj
            (Equiv.swap (Sum.inl (some w, y)) (Sum.inl (none, 2)))).cls R :=
        fun y => if_pos hw
      rw [Finset.sum_congr rfl fun y _ => e y]
      exact kirchhoff_vertex (G.cutLeg ℓ) hloop (v := some w) (by simp)
    · exact Finset.sum_eq_zero fun y _ => if_neg hw
  rw [h1, zero_add, Fintype.sum_eq_add_sum_subtype_ne _ ℓ] at key
  have h2 : (if vertexOf (Sum.inr ℓ : HalfEdge V L) ∈ P then
      ((G.cutLeg ℓ).conj (Equiv.swap (emb (Sum.inr ℓ)) (Sum.inl (none, 2)))).cls R else 0) = 0 := by
    split_ifs
    · have : emb (Sum.inr ℓ) = Sum.inl (none, 0) := by simp [emb, cutEquiv]
      rw [this, cls_swap_slots _ _ (by decide), cls_eq_zero_of_loop (G.cutLeg ℓ) hloop, neg_zero]
    · rfl
  rw [h2, zero_add] at key
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  have : emb (Sum.inr v.1) = Sum.inr v := by simp [emb, cutEquiv, v.2]
  rw [this]
  rfl

end Diagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- A vanishing sum of classes of graphs on the legs of a diagram `T` gives a vanishing sum of
classes of diagrams on the skeleton of `T`. -/
theorem sum_of_withGraph_eq_zero (T : TangleDiagram S) {V : Type} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c] (G : ι → Diagram V T.L)
    (h : ∀ i, (G i).LegLinked) (hsum : ∑ i, (if c i then (G i).cls k else 0) = 0) :
    ∑ i, (if c i then of k κ (T.withGraph (G i) (h i)) else 0) = 0 := by
  have := congrArg (ofGraph κ T) hsum
  rw [map_sum, map_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  split_ifs
  · exact (ofGraph_cls κ T (G i) (h i)).symm
  · exact (map_zero _).symm

/-- A vanishing sum of classes of graphs on the legs of a diagram `T` gives a vanishing sum of
classes of the diagrams on the skeleton of `T` in which two half-edges at a vertex are
exchanged. -/
theorem sum_of_withGraph_conj_eq_zero (T : TangleDiagram S) {V : Type} [Fintype V]
    [DecidableEq V] {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c]
    (G : ι → Diagram V T.L) (u : V) {i j : Fin 3} (hij : i ≠ j)
    (h1 : ∀ a, ((G a).conj (Equiv.swap (Sum.inl (u, i)) (Sum.inl (u, j)))).LegLinked)
    (hsum : ∑ a, (if c a then (G a).cls k else 0) = 0) :
    ∑ a, (if c a then of k κ (T.withGraph
      ((G a).conj (Equiv.swap (Sum.inl (u, i)) (Sum.inl (u, j)))) (h1 a)) else 0) = 0 := by
  have h0 : ∀ a, (G a).LegLinked := fun a => (legLinked_conj_swap_slots_iff u i j).mp (h1 a)
  have hz := sum_of_withGraph_eq_zero (k := k) (κ := κ) T c G h0 hsum
  have h2 : ∀ a, (if c a then of k κ (T.withGraph
      ((G a).conj (Equiv.swap (Sum.inl (u, i)) (Sum.inl (u, j)))) (h1 a)) else 0) =
        - (if c a then of k κ (T.withGraph (G a) (h0 a)) else 0) := by
    intro a
    split_ifs
    · exact of_swapSlots (T.withGraph (G a) (h0 a)) u hij
    · exact neg_zero.symm
  rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr hz

/-- The generalised link relation: the sum of the diagrams in which the leg `ℓ` is merged into
the other legs of a union `P` of connected components of the graph vanishes. -/
theorem sum_fuse_eq_zero [Invertible (2 : k)] (F : TangleDiagram S) (ℓ : F.L)
    (P : Set (F.V ⊕ F.L)) [DecidablePred (· ∈ P)]
    (hP : ∀ a b, F.graph.Adj a b → a ∈ P → b ∈ P) :
    ∑ v : {v : F.L // v ≠ ℓ},
      (if Sum.inr v.1 ∈ P then of k κ (F.fuse v.1 ℓ v.2) else 0) = 0 := by
  rcases isEmpty_or_nonempty {v : F.L // v ≠ ℓ} with hE | ⟨⟨v₀⟩⟩
  · exact Finset.sum_of_isEmpty _
  · have hgraph : ∀ v : {v : F.L // v ≠ ℓ}, (F.fuse v.1 ℓ v.2).graph =
        ((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
      intro v
      rw [cutLeg, ofPerm_conj, ofPerm_conj, ← fuseEquiv_eq_cutEquiv]
      rfl
    have h1 : ∀ v : {v : F.L // v ≠ ℓ},
        (((F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
          (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1)))).LegLinked :=
      fun v => hgraph v ▸ (F.fuse v.1 ℓ v.2).linked_leg
    have key := sum_of_withGraph_conj_eq_zero (k := k) (κ := κ) (F.fuse v₀.1 ℓ v₀.2)
      (fun v : {v : F.L // v ≠ ℓ} => Sum.inr v.1 ∈ P)
      (fun v => (F.graph.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2))))
      none (i := 0) (j := 1) (by decide) h1 (sum_cls_cutLeg_conj F.graph ℓ P hP)
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
    exact congrArg (fun D => if Sum.inr v.1 ∈ P then of k κ D else 0)
      ((F.fuse v₀.1 ℓ v₀.2).withGraph_congr (hgraph v) (F.fuse v.1 ℓ v.2).linked_leg (h1 v))

end TangleSpace

end Jacobi

end
