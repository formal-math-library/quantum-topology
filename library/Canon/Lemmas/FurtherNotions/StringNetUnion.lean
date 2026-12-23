/-
The string nets of a disjoint union.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The string nets of a disjoint union

For two disjoint open parts of an oriented surface the string-net space of their union is the
tensor product of the two string-net spaces. A graph in the union has no edge from one part to the
other, so it is the union of its two parts, and a disc in the union lies in one of them.

## Main definitions

* `FurtherNotions.StringNetUnion.union`: the union of two graphs.
* `FurtherNotions.StringNetUnion.part`: the part of a graph in an open set.

## Main results

* `FurtherNotions.StringNetUnion.exists_tensorEquiv`: the isomorphism with the tensor product.
-/

namespace FurtherNotions.StringNetUnion

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold TensorProduct

universe w s v u

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Two graphs look alike at two vertices: these are one point, with the same paths as half-edges
in the same order and with the same colours. -/
def LooksAlike (G G' : GraphData C S) (v : Fin G.numVertices) (v' : Fin G'.numVertices) : Prop :=
  G'.vertex v' = G.vertex v ∧ ∃ he : G.ends v = G'.ends v',
    G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
        G'.edge a'.1 = G.edge a.1

variable {G G' : GraphData C S} {v : Fin G.numVertices} {v' : Fin G'.numVertices}

/-- Looking alike is symmetric. -/
theorem LooksAlike.symm (h : LooksAlike G G' v v') : LooksAlike G' G v' v := by
  obtain ⟨hv, he, hc, hg⟩ := h
  refine ⟨hv.symm, he.symm, ?_, fun i a' a ha' ha => (hg i a a' ha ha').symm⟩
  rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The half-edge in one place of the list of the other vertex is the same path. -/
theorem LooksAlike.exists_germ (h : LooksAlike G G' v v') {i : ℕ} {a : Fin G.numEdges × Bool}
    (ha : (G.halfEdges v)[i]? = some a) :
    ∃ a', (G'.halfEdges v')[i]? = some a' ∧ G'.germ a' = G.germ a := by
  obtain ⟨-, he, -, hg⟩ := h
  have h' := congrArg (fun l => l[i]?) he
  simp only [GraphData.ends, List.getElem?_map, ha, Option.map_some] at h'
  obtain ⟨a', ha', hs⟩ := Option.map_eq_some_iff.1 h'.symm
  refine ⟨a', ha', funext fun t => ?_⟩
  have hs' : a'.2 = a.2 := congrArg Prod.snd hs
  rw [GraphData.germ, GraphData.germ, hs', hg i a a' ha ha']

/-- A graph occurs in another one outside a set when each of its edges that is not in the set is
an edge of the other, and each of its vertices outside the set looks alike there. -/
theorem occursOutside_of_looksAlike {K : Set S}
    (hE : ∀ e, (∃ t ∈ Icc (0 : ℝ) 1, G.edge e t ∉ K) →
      ∃ e', G'.colour e' = G.colour e ∧ G'.edge e' = G.edge e)
    (hV : ∀ v, G.vertex v ∉ K → ∃ v', LooksAlike G G' v v') : G.OccursOutside G' K := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · obtain ⟨e', hc, he⟩ := hE e ⟨a, ha, hn a (left_mem_Icc.2 hab.le)⟩
    exact ⟨e', id, hc, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t _ => by rw [he, id]⟩
  · obtain ⟨v', h⟩ := hV v hv
    obtain ⟨hv', he, hc, -⟩ := id h
    refine ⟨v', hv', he, hc, fun i a hi => ?_⟩
    obtain ⟨a', ha', hg⟩ := h.exists_germ hi
    exact ⟨a', ha', 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _,
      fun t _ => by rw [hg, id]⟩

/-- A star of one graph is a star of the other when they look alike at the vertex and the other
graph has nothing more in the disc. -/
theorem LooksAlike.isStar (hl : LooksAlike G G' v v') {h : ℂ → S} {Q : Set ℂ} {m : ℂ} {q : List ℂ}
    (hs : G.IsStar h Q v m q) (hV : ∀ w', G'.vertex w' ∈ h '' Q → w' = v')
    (hE : ∀ e', ∀ t ∈ Icc (0 : ℝ) 1, G'.edge e' t ∈ h '' Q → ∃ e, G.edge e = G'.edge e') :
    G'.IsStar h Q v' m q := by
  obtain ⟨hm, hq, hlen, hv, hlegs, -, hedge⟩ := hs
  have hlen' : (G'.halfEdges v').length = (G.halfEdges v).length := by
    obtain ⟨-, he, -⟩ := hl
    simpa [GraphData.ends] using congrArg List.length he.symm
  refine ⟨hm, hq, hlen.trans hlen'.symm, hl.1.trans hv, fun i a' z hi hz => ?_, hV,
    fun e' t ht hmem => ?_⟩
  · obtain ⟨a, ha, hg⟩ := hl.symm.exists_germ hi
    obtain ⟨ψ, h0, h1, h2, h3, h4⟩ := hlegs i a z ha hz
    exact ⟨ψ, h0, h1, h2, h3, fun t ht => by rw [← hg, h4 t ht]⟩
  · obtain ⟨e, he⟩ := hE e' t ht hmem
    rw [← he] at hmem ⊢
    exact hedge e t ht hmem

variable (C S) in
/-- A coloured graph whose vertices and edges are indexed by two types. -/
structure Drawing (V E : Type) where
  /-- The vertices. -/
  vertex : V → S
  /-- The edges. -/
  edge : E → ℝ → S
  /-- The first vertex of an edge. -/
  source : E → V
  /-- The last vertex of an edge. -/
  target : E → V
  /-- The colour of an edge. -/
  colour : E → C
  /-- The half-edges at a vertex. -/
  halfEdges : V → List (E × Bool)
  /-- The colour of a vertex. -/
  vertexColour : ∀ v, 𝟙_ C ⟶ lineObj ((halfEdges v).map fun a => (colour a.1, a.2))

variable {V E : Type} [Fintype V] [Fintype E]

/-- The same graph with numbered vertices and edges. -/
noncomputable abbrev Drawing.toData (D : Drawing C S V E) : GraphData C S where
  numVertices := Fintype.card V
  numEdges := Fintype.card E
  vertex i := D.vertex ((Fintype.equivFin V).symm i)
  edge j := D.edge ((Fintype.equivFin E).symm j)
  source j := Fintype.equivFin V (D.source ((Fintype.equivFin E).symm j))
  target j := Fintype.equivFin V (D.target ((Fintype.equivFin E).symm j))
  colour j := D.colour ((Fintype.equivFin E).symm j)
  halfEdges i := (D.halfEdges ((Fintype.equivFin V).symm i)).map
    fun a => (Fintype.equivFin E a.1, a.2)
  vertexColour i := D.vertexColour ((Fintype.equivFin V).symm i) ≫
    eqToHom (congrArg lineObj (by simp [Function.comp_def]))

/-- Every numbered vertex is one of the drawing. -/
theorem Drawing.exists_vertex (D : Drawing C S V E) (i : Fin D.toData.numVertices) :
    ∃ w, Fintype.equivFin V w = i :=
  (Fintype.equivFin V).surjective i

/-- Every numbered edge is one of the drawing. -/
theorem Drawing.exists_edge (D : Drawing C S V E) (j : Fin D.toData.numEdges) :
    ∃ e, Fintype.equivFin E e = j :=
  (Fintype.equivFin E).surjective j

/-- When a vertex of a graph looks like one of the drawing it looks like one of the numbered
graph. -/
theorem Drawing.looksAlike (D : Drawing C S V E) {w : V} (hv : D.vertex w = G.vertex v)
    (he : G.ends v = (D.halfEdges w).map fun a => (D.colour a.1, a.2))
    (hc : G.vertexColour v ≫ eqToHom (congrArg lineObj he) = D.vertexColour w)
    (hg : ∀ (i : ℕ) a b, (G.halfEdges v)[i]? = some a → (D.halfEdges w)[i]? = some b →
      D.edge b.1 = G.edge a.1) : LooksAlike G D.toData v (Fintype.equivFin V w) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin V).symm.surjective w
  rw [Equiv.apply_symm_apply]
  refine ⟨hv, he.trans (by simp [toData, GraphData.ends, Function.comp_def]), ?_,
    fun n a a' ha ha' => ?_⟩
  · change _ = D.vertexColour ((Fintype.equivFin V).symm i) ≫ eqToHom _
    rw [← hc, Category.assoc, eqToHom_trans]
  · change ((D.halfEdges ((Fintype.equivFin V).symm i)).map _)[n]? = some a' at ha'
    rw [List.getElem?_map, Option.map_eq_some_iff] at ha'
    obtain ⟨b, hb, rfl⟩ := ha'
    simpa [toData] using hg n a b ha hb

/-- The union of two graphs, as a drawing. -/
def unionDrawing (G₁ G₂ : GraphData C S) :
    Drawing C S (Fin G₁.numVertices ⊕ Fin G₂.numVertices) (Fin G₁.numEdges ⊕ Fin G₂.numEdges) where
  vertex := Sum.elim G₁.vertex G₂.vertex
  edge := Sum.elim G₁.edge G₂.edge
  source := Sum.map G₁.source G₂.source
  target := Sum.map G₁.target G₂.target
  colour := Sum.elim G₁.colour G₂.colour
  halfEdges := Sum.elim (fun v => (G₁.halfEdges v).map fun a => (.inl a.1, a.2))
    fun v => (G₂.halfEdges v).map fun a => (.inr a.1, a.2)
  vertexColour
    | .inl v => G₁.vertexColour v ≫ eqToHom (congrArg lineObj (by simp [Function.comp_def]))
    | .inr v => G₂.vertexColour v ≫ eqToHom (congrArg lineObj (by simp [Function.comp_def]))

/-- A vertex of the first graph looks alike in the union. -/
theorem looksAlike_inl (G₁ G₂ : GraphData C S) (v : Fin G₁.numVertices) :
    LooksAlike G₁ (unionDrawing G₁ G₂).toData v
      (Fintype.equivFin (Fin G₁.numVertices ⊕ Fin G₂.numVertices) (.inl v)) := by
  refine Drawing.looksAlike _ rfl (by simp [unionDrawing, Function.comp_def]) rfl
    fun i a b ha hb => ?_
  simp only [unionDrawing, Sum.elim_inl, List.getElem?_map, ha, Option.map_some,
    Option.some.injEq] at hb
  rw [← hb]
  rfl

/-- A vertex of the second graph looks alike in the union. -/
theorem looksAlike_inr (G₁ G₂ : GraphData C S) (v : Fin G₂.numVertices) :
    LooksAlike G₂ (unionDrawing G₁ G₂).toData v
      (Fintype.equivFin (Fin G₁.numVertices ⊕ Fin G₂.numVertices) (.inr v)) := by
  refine Drawing.looksAlike _ rfl (by simp [unionDrawing, Function.comp_def]) rfl
    fun i a b ha hb => ?_
  simp only [unionDrawing, Sum.elim_inr, List.getElem?_map, ha, Option.map_some,
    Option.some.injEq] at hb
  rw [← hb]
  rfl

/-- The part of a graph in a set, as a drawing, when each edge that starts in the set or has an end
in it has both ends there. -/
def partDrawing (G : GraphData C S) (W : Set S)
    (h : ∀ v, G.vertex v ∈ W → ∀ a ∈ G.halfEdges v, G.vertex (G.source a.1) ∈ W)
    (h' : ∀ e, G.vertex (G.source e) ∈ W → G.vertex (G.target e) ∈ W) :
    Drawing C S {v // G.vertex v ∈ W} {e // G.vertex (G.source e) ∈ W} where
  vertex v := G.vertex v
  edge e := G.edge e
  source e := ⟨G.source e, e.2⟩
  target e := ⟨G.target e, h' e e.2⟩
  colour e := G.colour e
  halfEdges v := (G.halfEdges v).pmap (fun a ha => (⟨a.1, ha⟩, a.2)) (h v v.2)
  vertexColour v := G.vertexColour v ≫ eqToHom (congrArg lineObj (by simp [List.map_pmap]))

/-- A vertex in the set looks alike in the part there. -/
theorem looksAlike_partDrawing (G : GraphData C S) (W : Set S)
    (h : ∀ v, G.vertex v ∈ W → ∀ a ∈ G.halfEdges v, G.vertex (G.source a.1) ∈ W)
    (h' : ∀ e, G.vertex (G.source e) ∈ W → G.vertex (G.target e) ∈ W)
    [Fintype {v // G.vertex v ∈ W}] [Fintype {e // G.vertex (G.source e) ∈ W}]
    (v : {v // G.vertex v ∈ W}) :
    LooksAlike G (partDrawing G W h h').toData v.1 (Fintype.equivFin {v // G.vertex v ∈ W} v) := by
  refine Drawing.looksAlike _ rfl (by simp [partDrawing, List.map_pmap]) rfl fun i a b ha hb => ?_
  simp only [partDrawing, List.getElem?_pmap, Option.pmap_eq_some_iff] at hb
  obtain ⟨a', h₁, h₂, rfl⟩ := hb
  obtain rfl := Option.some.inj (ha.symm.trans h₂)
  rfl

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The laws of a coloured graph for a drawing, except for the discs around its vertices. -/
structure Drawing.IsGraph (D : Drawing C S V E) (U : Set S) : Prop where
  /-- The vertices are distinct. -/
  vertex_injective : Injective D.vertex
  /-- They lie in `U`. -/
  vertex_mem : ∀ v, D.vertex v ∈ U
  /-- The edges are piecewise linear. -/
  isPLPath : ∀ e, IsPLPath (D.edge e)
  /-- An edge starts at its first vertex. -/
  edge_zero : ∀ e, D.edge e 0 = D.vertex (D.source e)
  /-- An edge ends at its last vertex. -/
  edge_one : ∀ e, D.edge e 1 = D.vertex (D.target e)
  /-- An edge does not meet itself inside. -/
  edge_injOn : ∀ e, InjOn (D.edge e) (Ioo 0 1)
  /-- Inside an edge lies in `U` and off the vertices. -/
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, D.edge e t ∈ U ∧ ∀ v, D.vertex v ≠ D.edge e t
  /-- Two edges do not meet inside. -/
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    D.edge e t ≠ D.edge e' t'
  /-- No half-edge is listed twice. -/
  nodup_halfEdges : ∀ v, (D.halfEdges v).Nodup
  /-- The half-edges at a vertex are the ends of edges there. -/
  mem_halfEdges : ∀ v a, a ∈ D.halfEdges v ↔ cond a.2 (D.source a.1 = v) (D.target a.1 = v)

/-- A drawing with these laws and with discs around its vertices, as a coloured graph. -/
noncomputable def Drawing.toGraph (D : Drawing C S V E) {σ : SurfaceOrientation S} {U : Set S}
    (hD : D.IsGraph U)
    (hs : ∀ w, ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧
      D.toData.IsStar h unitSquare (Fintype.equivFin V w) ⟨1 / 2, 1 / 2⟩
        ((List.range (D.halfEdges w).length).map fun i =>
          ⟨(i + 1 : ℝ) / ((D.halfEdges w).length + 1), 0⟩)) : ColouredGraph C σ U where
  toGraphData := D.toData
  vertex_injective := hD.vertex_injective.comp (Equiv.injective _)
  vertex_mem _ := hD.vertex_mem _
  isPLPath _ := hD.isPLPath _
  edge_zero _ := (hD.edge_zero _).trans (by simp)
  edge_one _ := (hD.edge_one _).trans (by simp)
  edge_injOn _ := hD.edge_injOn _
  edge_mem _ t ht := ⟨(hD.edge_mem _ t ht).1, fun ⟨_, hi⟩ => (hD.edge_mem _ t ht).2 _ hi⟩
  edge_disjoint _ _ hne := hD.edge_disjoint _ _ fun he => hne ((Equiv.injective _) he)
  nodup_halfEdges _ := (hD.nodup_halfEdges _).map fun a b hab => by
    simpa [Prod.ext_iff] using hab
  mem_halfEdges i a := by
    obtain ⟨j, s⟩ := a
    obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
    obtain ⟨w, rfl⟩ := (Fintype.equivFin V).surjective i
    have := hD.mem_halfEdges w (e, s)
    cases s <;> simpa [toData] using this
  star i := by
    obtain ⟨w, rfl⟩ := (Fintype.equivFin V).surjective i
    obtain ⟨h, hd, hst⟩ := hs w
    exact ⟨h, hd, by simpa [toData] using hst⟩

variable {σ : SurfaceOrientation S} {U₁ U₂ : Set S}

/-- The laws of a coloured graph hold for the union of graphs in disjoint parts. -/
theorem isGraph_unionDrawing (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂)
    (hU : Disjoint U₁ U₂) :
    (unionDrawing G₁.toGraphData G₂.toGraphData).IsGraph (U₁ ∪ U₂) where
  vertex_injective := by
    rintro (v | v) (w | w) h
    · exact congrArg _ (G₁.vertex_injective h)
    · exact (disjoint_left.1 hU (G₁.vertex_mem v) ((show G₁.vertex v = G₂.vertex w from h) ▸
        G₂.vertex_mem w)).elim
    · exact (disjoint_left.1 hU (G₁.vertex_mem w) ((show G₂.vertex v = G₁.vertex w from h) ▸
        G₂.vertex_mem v)).elim
    · exact congrArg _ (G₂.vertex_injective h)
  vertex_mem := by
    rintro (v | v)
    exacts [.inl (G₁.vertex_mem v), .inr (G₂.vertex_mem v)]
  isPLPath := by
    rintro (e | e)
    exacts [G₁.isPLPath e, G₂.isPLPath e]
  edge_zero := by
    rintro (e | e)
    exacts [G₁.edge_zero e, G₂.edge_zero e]
  edge_one := by
    rintro (e | e)
    exacts [G₁.edge_one e, G₂.edge_one e]
  edge_injOn := by
    rintro (e | e)
    exacts [G₁.edge_injOn e, G₂.edge_injOn e]
  edge_mem := by
    rintro (e | e) t ht
    · refine ⟨.inl (G₁.edge_mem e t ht).1, ?_⟩
      rintro (v | v) hv
      · exact (G₁.edge_mem e t ht).2 ⟨v, hv⟩
      · exact disjoint_left.1 hU (G₁.edge_mem e t ht).1
          ((show G₂.vertex v = G₁.edge e t from hv) ▸ G₂.vertex_mem v)
    · refine ⟨.inr (G₂.edge_mem e t ht).1, ?_⟩
      rintro (v | v) hv
      · exact disjoint_left.1 hU (G₁.vertex_mem v)
          ((show G₁.vertex v = G₂.edge e t from hv) ▸ (G₂.edge_mem e t ht).1)
      · exact (G₂.edge_mem e t ht).2 ⟨v, hv⟩
  edge_disjoint := by
    rintro (e | e) (f | f) hne t ht t' ht' h
    · exact G₁.edge_disjoint e f (fun h => hne (congrArg _ h)) t ht t' ht' h
    · exact disjoint_left.1 hU (G₁.edge_mem e t ht).1
        ((show G₁.edge e t = G₂.edge f t' from h) ▸ (G₂.edge_mem f t' ht').1)
    · exact disjoint_left.1 hU (G₁.edge_mem f t' ht').1
        ((show G₂.edge e t = G₁.edge f t' from h) ▸ (G₂.edge_mem e t ht).1)
    · exact G₂.edge_disjoint e f (fun h => hne (congrArg _ h)) t ht t' ht' h
  nodup_halfEdges := by
    rintro (v | v)
    · exact (G₁.nodup_halfEdges v).map fun a b h => by simpa [Prod.ext_iff] using h
    · exact (G₂.nodup_halfEdges v).map fun a b h => by simpa [Prod.ext_iff] using h
  mem_halfEdges := by
    rintro (v | v) ⟨e | e, s⟩
    · have := G₁.mem_halfEdges v (e, s)
      cases s <;> simpa [unionDrawing] using this
    · cases s <;> simp [unionDrawing]
    · cases s <;> simp [unionDrawing]
    · have := G₂.mem_halfEdges v (e, s)
      cases s <;> simpa [unionDrawing] using this

/-- The union of two graphs in disjoint parts of a surface. -/
noncomputable def union (hU : Disjoint U₁ U₂) (G₁ : ColouredGraph C σ U₁)
    (G₂ : ColouredGraph C σ U₂) : ColouredGraph C σ (U₁ ∪ U₂) :=
  (unionDrawing G₁.toGraphData G₂.toGraphData).toGraph (isGraph_unionDrawing G₁ G₂ hU) (by
    rintro (v | v)
    · obtain ⟨h, hd, hs⟩ := G₁.star v
      refine ⟨h, hd.mono subset_union_left, ?_⟩
      have := (looksAlike_inl G₁.toGraphData G₂.toGraphData v).isStar hs (fun w' hw' => ?_)
        fun e' t ht he' => ?_
      · simpa [unionDrawing] using this
      · obtain ⟨w | w, rfl⟩ := Drawing.exists_vertex _ w'
        · have := hs.2.2.2.2.2.1 w (by simpa [unionDrawing] using hw')
          rw [this]
        · exact (disjoint_left.1 hU (hd.mapsTo.image_subset (by simpa [unionDrawing] using hw'))
            (G₂.vertex_mem w)).elim
      · obtain ⟨e | e, rfl⟩ := Drawing.exists_edge _ e'
        · exact ⟨e, by simp [unionDrawing]⟩
        · exact (disjoint_left.1 hU (hd.mapsTo.image_subset (by simpa [unionDrawing] using he'))
            (support_subset_part G₂ (edge_mem_support _ e ht))).elim
    · obtain ⟨h, hd, hs⟩ := G₂.star v
      refine ⟨h, hd.mono subset_union_right, ?_⟩
      have := (looksAlike_inr G₁.toGraphData G₂.toGraphData v).isStar hs (fun w' hw' => ?_)
        fun e' t ht he' => ?_
      · simpa [unionDrawing] using this
      · obtain ⟨w | w, rfl⟩ := Drawing.exists_vertex _ w'
        · exact (disjoint_left.1 hU (G₁.vertex_mem w)
            (hd.mapsTo.image_subset (by simpa [unionDrawing] using hw'))).elim
        · have := hs.2.2.2.2.2.1 w (by simpa [unionDrawing] using hw')
          rw [this]
      · obtain ⟨e | e, rfl⟩ := Drawing.exists_edge _ e'
        · exact (disjoint_left.1 hU (support_subset_part G₁ (edge_mem_support _ e ht))
            (hd.mapsTo.image_subset (by simpa [unionDrawing] using he'))).elim
        · exact ⟨e, by simp [unionDrawing]⟩)

section Union

variable (hU : Disjoint U₁ U₂) (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) {K : Set S}

/-- The first graph occurs in the union. -/
theorem left_occursOutside : G₁.OccursOutside (union hU G₁ G₂).toGraphData K :=
  occursOutside_of_looksAlike
    (fun e _ => ⟨Fintype.equivFin (Fin G₁.numEdges ⊕ Fin G₂.numEdges) (.inl e),
      by simp [union, Drawing.toGraph, unionDrawing],
      by simp [union, Drawing.toGraph, unionDrawing]⟩)
    fun v _ => ⟨_, looksAlike_inl G₁.toGraphData G₂.toGraphData v⟩

/-- The second graph occurs in the union. -/
theorem right_occursOutside : G₂.OccursOutside (union hU G₁ G₂).toGraphData K :=
  occursOutside_of_looksAlike
    (fun e _ => ⟨Fintype.equivFin (Fin G₁.numEdges ⊕ Fin G₂.numEdges) (.inr e),
      by simp [union, Drawing.toGraph, unionDrawing],
      by simp [union, Drawing.toGraph, unionDrawing]⟩)
    fun v _ => ⟨_, looksAlike_inr G₁.toGraphData G₂.toGraphData v⟩

/-- Outside the second graph the union occurs in the first. -/
theorem union_occursOutside_left (hK : G₂.support ⊆ K) :
    (union hU G₁ G₂).OccursOutside G₁.toGraphData K := by
  refine occursOutside_of_looksAlike (fun e' ⟨t, ht, he⟩ => ?_) fun v' hv => ?_
  · obtain ⟨e | e, rfl⟩ := Drawing.exists_edge _ e'
    · exact ⟨e, by simp [union, Drawing.toGraph, unionDrawing],
        by simp [union, Drawing.toGraph, unionDrawing]⟩
    · refine (he ?_).elim
      simpa [union, Drawing.toGraph, unionDrawing] using hK (edge_mem_support _ e ht)
  · obtain ⟨v | v, rfl⟩ := Drawing.exists_vertex _ v'
    · exact ⟨v, (looksAlike_inl G₁.toGraphData G₂.toGraphData v).symm⟩
    · refine (hv ?_).elim
      simpa [union, Drawing.toGraph, unionDrawing] using hK (.inl ⟨v, rfl⟩)

/-- Outside the first graph the union occurs in the second. -/
theorem union_occursOutside_right (hK : G₁.support ⊆ K) :
    (union hU G₁ G₂).OccursOutside G₂.toGraphData K := by
  refine occursOutside_of_looksAlike (fun e' ⟨t, ht, he⟩ => ?_) fun v' hv => ?_
  · obtain ⟨e | e, rfl⟩ := Drawing.exists_edge _ e'
    · refine (he ?_).elim
      simpa [union, Drawing.toGraph, unionDrawing] using hK (edge_mem_support _ e ht)
    · exact ⟨e, by simp [union, Drawing.toGraph, unionDrawing],
        by simp [union, Drawing.toGraph, unionDrawing]⟩
  · obtain ⟨v | v, rfl⟩ := Drawing.exists_vertex _ v'
    · refine (hv ?_).elim
      simpa [union, Drawing.toGraph, unionDrawing] using hK (.inl ⟨v, rfl⟩)
    · exact ⟨v, (looksAlike_inr G₁.toGraphData G₂.toGraphData v).symm⟩

end Union

/-- An edge that meets one of two disjoint open sets that cover the part lies in it. -/
theorem edge_mem_of_mem {U W W' : Set S} (G : ColouredGraph C σ U) (hW : IsOpen W)
    (hW' : IsOpen W') (hd : Disjoint W W') (hU : U ⊆ W ∪ W') {e : Fin G.numEdges} {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h : G.edge e t ∈ W) : G.edge e s ∈ W :=
  (isPreconnected_Icc.image _ (continuousOn_graph_edge G e)).subset_left_of_subset_union hW hW' hd
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hU (support_subset_part G (edge_mem_support _ e hx)))
    ⟨_, mem_image_of_mem _ ht, h⟩ (mem_image_of_mem (G.edge e) hs)

/-- A disc that meets one of two disjoint open sets that cover the part lies in it. -/
theorem disc_subset_of_mem {U W W' : Set S} {h : ℂ → S} (hh : IsEmbeddedDisc σ U h) (hW : IsOpen W)
    (hW' : IsOpen W') (hd : Disjoint W W') (hU : U ⊆ W ∪ W') {z : ℂ} (hz : z ∈ unitSquare)
    (h' : h z ∈ W) : IsEmbeddedDisc σ W h :=
  ⟨hh.isPLMap, hh.injOn, mapsTo_iff_image_subset.2
    ((isPiece_unitSquare.convex.isPreconnected.image _
      (continuousOn_disc hh)).subset_left_of_subset_union hW hW' hd
      (hh.mapsTo.image_subset.trans hU) ⟨_, mem_image_of_mem _ hz, h'⟩), hh.positive⟩

section Part

variable {U W W' : Set S} (G : ColouredGraph C σ U) (hW : IsOpen W) (hW' : IsOpen W')
  (hd : Disjoint W W') (hU : U ⊆ W ∪ W')

include hW hW' hd hU

/-- An edge starts in `W` exactly when it ends there. -/
theorem source_mem_iff (e : Fin G.numEdges) :
    G.vertex (G.source e) ∈ W ↔ G.vertex (G.target e) ∈ W := by
  rw [← G.edge_zero, ← G.edge_one]
  exact ⟨edge_mem_of_mem G hW hW' hd hU ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
    edge_mem_of_mem G hW hW' hd hU ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩

/-- The edges at a vertex in `W` start in `W`. -/
theorem halfEdge_mem {v : Fin G.numVertices} (hv : G.vertex v ∈ W) {a : Fin G.numEdges × Bool}
    (ha : a ∈ G.halfEdges v) : G.vertex (G.source a.1) ∈ W := by
  have := (G.mem_halfEdges v a).1 ha
  obtain ⟨e, s⟩ := a
  cases s with
  | true => rwa [show G.source e = v from this]
  | false => rwa [source_mem_iff G hW hW' hd hU, show G.target e = v from this]

/-- The laws of a coloured graph hold for the part in `W`. -/
theorem isGraph_partDrawing : (partDrawing G.toGraphData W
    (fun _ hv _ ha => halfEdge_mem G hW hW' hd hU hv ha)
    fun e => (source_mem_iff G hW hW' hd hU e).1).IsGraph W where
  vertex_injective v w h := Subtype.ext (G.vertex_injective h)
  vertex_mem v := v.2
  isPLPath e := G.isPLPath e
  edge_zero e := G.edge_zero e
  edge_one e := G.edge_one e
  edge_injOn e := G.edge_injOn e
  edge_mem e t ht := ⟨edge_mem_of_mem G hW hW' hd hU (t := 0) ⟨le_rfl, zero_le_one⟩
    (Ioo_subset_Icc_self ht) (by rw [G.edge_zero]; exact e.2),
    fun v hv => (G.edge_mem e t ht).2 ⟨v, hv⟩⟩
  edge_disjoint e f hne := G.edge_disjoint e f fun h => hne (Subtype.ext h)
  nodup_halfEdges v := (G.nodup_halfEdges v).pmap fun a ha b hb h => by
    simpa [Prod.ext_iff] using h
  mem_halfEdges v a := by
    obtain ⟨e, s⟩ := a
    have := G.mem_halfEdges v (e, s)
    cases s <;> simpa [partDrawing, Prod.ext_iff, Subtype.ext_iff] using this

open scoped Classical in
/-- The part in `W` of a graph in a part covered by `W` and a disjoint open set. -/
noncomputable def part : ColouredGraph C σ W :=
  (partDrawing G.toGraphData W (fun _ hv _ ha => halfEdge_mem G hW hW' hd hU hv ha)
    fun e => (source_mem_iff G hW hW' hd hU e).1).toGraph (isGraph_partDrawing G hW hW' hd hU) (by
      rintro ⟨v, hv⟩
      obtain ⟨h, hh, hs⟩ := G.star v
      refine ⟨h, disc_subset_of_mem hh hW hW' hd hU (interior_subset hs.1)
        (hs.2.2.2.1 ▸ hv), ?_⟩
      have := (looksAlike_partDrawing G.toGraphData W
        (fun _ hv _ ha => halfEdge_mem G hW hW' hd hU hv ha)
        (fun e => (source_mem_iff G hW hW' hd hU e).1) ⟨v, hv⟩).isStar hs (fun w' hw' => ?_)
        fun e' t ht he' => ?_
      · simpa [partDrawing] using this
      · obtain ⟨w, rfl⟩ := Drawing.exists_vertex _ w'
        have := hs.2.2.2.2.2.1 w (by simpa [partDrawing] using hw')
        exact congrArg _ (Subtype.ext this)
      · obtain ⟨e, rfl⟩ := Drawing.exists_edge _ e'
        exact ⟨e, by simp [partDrawing]⟩)

/-- The part of a graph in `W` occurs in the graph. -/
theorem part_occursOutside (K : Set S) :
    (part G hW hW' hd hU).OccursOutside G.toGraphData K := by
  classical
  refine occursOutside_of_looksAlike (fun e' _ => ?_) fun v' _ => ?_
  · obtain ⟨e, rfl⟩ := Drawing.exists_edge _ e'
    exact ⟨e, by simp [part, Drawing.toGraph, partDrawing],
      by simp [part, Drawing.toGraph, partDrawing]⟩
  · obtain ⟨v, rfl⟩ := Drawing.exists_vertex _ v'
    exact ⟨v, (looksAlike_partDrawing _ _ _ _ v).symm⟩

/-- Outside the other open set a graph occurs in its part in `W`. -/
theorem occursOutside_part {K : Set S} (hK : G.support ∩ W' ⊆ K) :
    G.OccursOutside (part G hW hW' hd hU).toGraphData K := by
  classical
  refine occursOutside_of_looksAlike (fun e ⟨t, ht, he⟩ => ?_) fun v hv => ?_
  · have ht' : G.edge e t ∈ W :=
      (hU (support_subset_part G (edge_mem_support _ e ht))).resolve_right
        fun h => he (hK ⟨edge_mem_support _ e ht, h⟩)
    have hs : G.vertex (G.source e) ∈ W := by
      rw [← G.edge_zero]
      exact edge_mem_of_mem G hW hW' hd hU ht ⟨le_rfl, zero_le_one⟩ ht'
    exact ⟨Fintype.equivFin {e // G.vertex (G.source e) ∈ W} ⟨e, hs⟩,
      by simp [part, Drawing.toGraph, partDrawing], by simp [part, Drawing.toGraph, partDrawing]⟩
  · have hv' : G.vertex v ∈ W := (hU (G.vertex_mem v)).resolve_right
      fun h => hv (hK ⟨.inl ⟨v, rfl⟩, h⟩)
    exact ⟨_, looksAlike_partDrawing G.toGraphData W _ _ ⟨v, hv'⟩⟩

/-- A graph occurs in another one when its parts in two disjoint open sets do. -/
theorem occursOutside_of_parts {K : Set S} {G' : GraphData C S}
    (h₁ : G.OccursOutside G' (K ∪ W')) (h₂ : G.OccursOutside G' (K ∪ W)) :
    G.OccursOutside G' K := by
  have key : ∀ {e : Fin G.numEdges} {a : ℝ}, a ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∉ W') ∨ ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∉ W := by
    intro e a ha
    rcases hU (support_subset_part G (edge_mem_support _ e ha)) with h | h
    · exact .inl fun t ht => disjoint_left.1 hd (edge_mem_of_mem G hW hW' hd hU ha ht h)
    · exact .inr fun t ht => disjoint_right.1 hd
        (edge_mem_of_mem G hW' hW hd.symm (union_comm W W' ▸ hU) ha ht h)
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · rcases key (e := e) ha with h | h
    · exact h₁.1 e a ha b hb hab fun t ht hm => hm.elim (hn t ht)
        (h t (Icc_subset_Icc ha.1 hb.2 ht))
    · exact h₂.1 e a ha b hb hab fun t ht hm => hm.elim (hn t ht)
        (h t (Icc_subset_Icc ha.1 hb.2 ht))
  · rcases hU (G.vertex_mem v) with h | h
    · exact h₁.2 v fun hm => hm.elim hv (disjoint_left.1 hd h)
    · exact h₂.2 v fun hm => hm.elim hv (disjoint_right.1 hd h)

/-- The parts of graphs that agree outside a set agree outside it. -/
theorem part_agreeOutside {K : Set S} {G' : ColouredGraph C σ U}
    (ha : G.AgreeOutside G'.toGraphData K) :
    (part G hW hW' hd hU).AgreeOutside (part G' hW hW' hd hU).toGraphData K := by
  have key : ∀ G G' : ColouredGraph C σ U, G.OccursOutside G'.toGraphData K →
      (part G hW hW' hd hU).OccursOutside (part G' hW hW' hd hU).toGraphData K := fun G G' h =>
    OccursOutside.of_support (K := K ∪ W')
      (OccursOutside.trans (part_occursOutside G hW hW' hd hU _)
        (OccursOutside.trans (OccursOutside.of_support h fun _ hx => .inl hx.2)
          (occursOutside_part G' hW hW' hd hU fun _ hx => .inr hx.2)))
      fun _ hx => hx.2.resolve_right (disjoint_left.1 hd (support_subset_part _ hx.1))
  exact ⟨key _ _ ha.1, key _ _ ha.2⟩

end Part

section Parts

variable (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hU : Disjoint U₁ U₂) {K : Set S}

include h₁ h₂

/-- Unions of graphs that agree outside a set with a fixed second graph agree outside it. -/
theorem union_agreeOutside_left {G₁ G₁' : ColouredGraph C σ U₁} (G₂ : ColouredGraph C σ U₂)
    (ha : G₁.AgreeOutside G₁'.toGraphData K) :
    (union hU G₁ G₂).AgreeOutside (union hU G₁' G₂).toGraphData K := by
  have key : ∀ G G' : ColouredGraph C σ U₁, G.OccursOutside G'.toGraphData K →
      (union hU G G₂).OccursOutside (union hU G' G₂).toGraphData K := fun G G' h =>
    occursOutside_of_parts _ h₁ h₂ hU subset_rfl
      (OccursOutside.trans (union_occursOutside_left hU G G₂
          ((support_subset_part G₂).trans subset_union_right))
        (OccursOutside.trans (OccursOutside.of_support h fun _ hx => .inl hx.2)
          (left_occursOutside hU G' G₂)))
      (OccursOutside.trans (union_occursOutside_right hU G G₂
          ((support_subset_part G).trans subset_union_right)) (right_occursOutside hU G' G₂))
  exact ⟨key _ _ ha.1, key _ _ ha.2⟩

/-- Unions of a fixed first graph with graphs that agree outside a set agree outside it. -/
theorem union_agreeOutside_right (G₁ : ColouredGraph C σ U₁) {G₂ G₂' : ColouredGraph C σ U₂}
    (ha : G₂.AgreeOutside G₂'.toGraphData K) :
    (union hU G₁ G₂).AgreeOutside (union hU G₁ G₂').toGraphData K := by
  have key : ∀ G G' : ColouredGraph C σ U₂, G.OccursOutside G'.toGraphData K →
      (union hU G₁ G).OccursOutside (union hU G₁ G').toGraphData K := fun G G' h =>
    occursOutside_of_parts _ h₁ h₂ hU subset_rfl
      (OccursOutside.trans (union_occursOutside_left hU G₁ G
          ((support_subset_part G).trans subset_union_right)) (left_occursOutside hU G₁ G'))
      (OccursOutside.trans (union_occursOutside_right hU G₁ G
          ((support_subset_part G₁).trans subset_union_right))
        (OccursOutside.trans (OccursOutside.of_support h fun _ hx => .inl hx.2)
          (right_occursOutside hU G₁ G')))
  exact ⟨key _ _ ha.1, key _ _ ha.2⟩

/-- The part of a union in the first set is the first graph. -/
theorem part_union_left (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) :
    (part (union hU G₁ G₂) h₁ h₂ hU subset_rfl).AgreeOutside G₁.toGraphData ∅ :=
  ⟨OccursOutside.of_support (K := U₂) (OccursOutside.trans (part_occursOutside _ h₁ h₂ hU _ _)
      (union_occursOutside_left hU G₁ G₂ (support_subset_part G₂)))
      fun _ hx => disjoint_left.1 hU (support_subset_part _ hx.1) hx.2,
    OccursOutside.of_support (K := U₂) (OccursOutside.trans (left_occursOutside hU G₁ G₂)
      (occursOutside_part _ h₁ h₂ hU _ inter_subset_right))
      fun _ hx => disjoint_left.1 hU (support_subset_part G₁ hx.1) hx.2⟩

/-- The part of a union in the second set is the second graph. -/
theorem part_union_right (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) :
    (part (union hU G₁ G₂) h₂ h₁ hU.symm (union_comm U₁ U₂).subset).AgreeOutside
      G₂.toGraphData ∅ :=
  ⟨OccursOutside.of_support (K := U₁)
      (OccursOutside.trans (part_occursOutside _ h₂ h₁ hU.symm _ _)
        (union_occursOutside_right hU G₁ G₂ (support_subset_part G₁)))
      fun _ hx => disjoint_right.1 hU (support_subset_part _ hx.1) hx.2,
    OccursOutside.of_support (K := U₁) (OccursOutside.trans (right_occursOutside hU G₁ G₂)
      (occursOutside_part _ h₂ h₁ hU.symm _ inter_subset_right))
      fun _ hx => disjoint_right.1 hU (support_subset_part G₂ hx.1) hx.2⟩

/-- A graph is the union of its parts. -/
theorem union_part (G : ColouredGraph C σ (U₁ ∪ U₂)) :
    (union hU (part G h₁ h₂ hU subset_rfl)
      (part G h₂ h₁ hU.symm (union_comm U₁ U₂).subset)).AgreeOutside G.toGraphData ∅ :=
  ⟨occursOutside_of_parts _ h₁ h₂ hU subset_rfl
      (OccursOutside.trans (union_occursOutside_left hU _ _
        ((support_subset_part _).trans subset_union_right)) (part_occursOutside G h₁ h₂ hU _ _))
      (OccursOutside.trans (union_occursOutside_right hU _ _
        ((support_subset_part _).trans subset_union_right))
        (part_occursOutside G h₂ h₁ hU.symm _ _)),
    occursOutside_of_parts _ h₁ h₂ hU subset_rfl
      (OccursOutside.trans (occursOutside_part G h₁ h₂ hU _ fun _ hx => .inr hx.2)
        (left_occursOutside hU _ _))
      (OccursOutside.trans (occursOutside_part G h₂ h₁ hU.symm _ fun _ hx => .inr hx.2)
        (right_occursOutside hU _ _))⟩

end Parts

end Data

section Class

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] {σ : SurfaceOrientation S} {U₁ U₂ : Set S} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
  (hU : Disjoint U₁ U₂)

/-- The class of a graph in a part. -/
noncomputable abbrev cls {U : Set S} (G : ColouredGraph C σ U) : NetSpace k C σ U :=
  netClass k σ (Finsupp.single G 1)

omit [T2Space S] in
/-- Two linear maps from string nets agree when they do on the classes of graphs. -/
theorem hom_ext {U : Set S} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : NetSpace k C σ U →ₗ[k] M} (h : ∀ G : ColouredGraph C σ U, f (cls G) = g (cls G)) :
    f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (h G))

include h₁ h₂

/-- A null combination in the first part stays null in the union with a graph in the second. -/
theorem sum_smul_union_left {n : ℕ} {x : Fin n → k} {G : Fin n → ColouredGraph C σ U₁}
    {L : List (Leg C)} {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj L)} (hd : IsEmbeddedDisc σ U₁ h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) (G₂ : ColouredGraph C σ U₂) :
    ∑ i, x i • cls (k := k) (union hU (G i) G₂) = 0 :=
  sum_smul_netClass_eq_zero (hd.mono subset_union_left) x _ y
    (fun i => hasValue_of_agreeOutside (isClosed_support G₂)
      ⟨left_occursOutside hU _ _, union_occursOutside_left hU _ _ subset_rfl⟩ (hy i)
      isPiece_unitSquare (hU.mono hd.mapsTo.image_subset (support_subset_part G₂)))
    (fun i j => union_agreeOutside_left h₁ h₂ hU G₂ (ha i j)) h0

/-- A null combination in the second part stays null in the union with a graph in the first. -/
theorem sum_smul_union_right {n : ℕ} {x : Fin n → k} {G : Fin n → ColouredGraph C σ U₂}
    {L : List (Leg C)} {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj L)} (hd : IsEmbeddedDisc σ U₂ h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) (G₁ : ColouredGraph C σ U₁) :
    ∑ i, x i • cls (k := k) (union hU G₁ (G i)) = 0 :=
  sum_smul_netClass_eq_zero (hd.mono subset_union_right) x _ y
    (fun i => hasValue_of_agreeOutside (isClosed_support G₁)
      ⟨right_occursOutside hU _ _, union_occursOutside_right hU _ _ subset_rfl⟩ (hy i)
      isPiece_unitSquare (hU.symm.mono hd.mapsTo.image_subset (support_subset_part G₁)))
    (fun i j => union_agreeOutside_right h₁ h₂ hU G₁ (ha i j)) h0

/-- Adding a fixed graph in the first part. -/
noncomputable def unionMap (G₁ : ColouredGraph C σ U₁) :
    NetSpace k C σ U₂ →ₗ[k] NetSpace k C σ (U₁ ∪ U₂) :=
  (nullSubspace k C σ U₂).liftQ (Finsupp.linearCombination k fun G₂ => cls (union hU G₁ G₂))
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩ := hc
      simpa using sum_smul_union_right h₁ h₂ hU hd hy ha h0 G₁)

/-- The map on the class of a graph. -/
theorem unionMap_cls (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) :
    unionMap (k := k) h₁ h₂ hU G₁ (cls G₂) = cls (union hU G₁ G₂) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The union of graphs in two parts, on classes. -/
noncomputable def unionBilinear :
    NetSpace k C σ U₁ →ₗ[k] NetSpace k C σ U₂ →ₗ[k] NetSpace k C σ (U₁ ∪ U₂) :=
  (nullSubspace k C σ U₁).liftQ (Finsupp.linearCombination k fun G₁ => unionMap h₁ h₂ hU G₁)
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩ := hc
      refine hom_ext fun G₂ => ?_
      simpa [unionMap_cls] using sum_smul_union_left h₁ h₂ hU hd hy ha h0 G₂)

/-- The map on the classes of two graphs. -/
theorem unionBilinear_cls (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) :
    unionBilinear (k := k) h₁ h₂ hU (cls G₁) (cls G₂) = cls (union hU G₁ G₂) := by
  refine (LinearMap.congr_fun (Submodule.liftQ_apply _ _ _) (cls G₂)).trans ?_
  rw [Finsupp.linearCombination_single, one_smul, unionMap_cls]

omit h₁ h₂ in
/-- The parts in `W` of a null combination of a disc in `W` are a null combination. -/
theorem sum_smul_part {U W W' : Set S} (hW : IsOpen W) (hW' : IsOpen W') (hd : Disjoint W W')
    (hU : U ⊆ W ∪ W') {n : ℕ} {x : Fin n → k} {G : Fin n → ColouredGraph C σ U} {L : List (Leg C)}
    {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj L)} (hh : IsEmbeddedDisc σ W h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • cls (k := k) (part (G i) hW hW' hd hU) = 0 :=
  sum_smul_netClass_eq_zero hh x _ y
    (fun i => hasValue_of_agreeOutside ((isClosed_support (G i)).inter hW.isClosed_compl)
      ⟨occursOutside_part (G i) hW hW' hd hU fun _ hx => ⟨hx.1, disjoint_right.1 hd hx.2⟩,
        part_occursOutside (G i) hW hW' hd hU _⟩ (hy i) isPiece_unitSquare
      (disjoint_left.2 fun _ hx hx' => hx'.2 (hh.mapsTo.image_subset hx)))
    (fun i j => part_agreeOutside (G i) hW hW' hd hU (ha i j)) h0

omit [T2Space S] h₁ h₂ in
/-- The parts off a disc of graphs that agree outside the disc have one class. -/
theorem cls_part_eq {U W W' : Set S} (hW : IsOpen W) (hW' : IsOpen W') (hd : Disjoint W W')
    (hU : U ⊆ W ∪ W') {G G' : ColouredGraph C σ U} {h : ℂ → S} (hh : IsEmbeddedDisc σ W' h)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    cls (k := k) (part G hW hW' hd hU) = cls (part G' hW hW' hd hU) :=
  netClass_eq_of_agreeOutside_empty
    (AgreeOutside.of_support (part_agreeOutside G hW hW' hd hU ha)
      (fun _ hx => disjoint_left.1 hd (support_subset_part _ hx.1) (hh.mapsTo.image_subset hx.2))
      fun _ hx => disjoint_left.1 hd (support_subset_part _ hx.1) (hh.mapsTo.image_subset hx.2))

open TensorProduct in
/-- The parts of a graph in two disjoint open sets, on classes. -/
noncomputable def partMap :
    NetSpace k C σ (U₁ ∪ U₂) →ₗ[k] NetSpace k C σ U₁ ⊗[k] NetSpace k C σ U₂ :=
  (nullSubspace k C σ (U₁ ∪ U₂)).liftQ (Finsupp.linearCombination k fun G =>
      cls (part G h₁ h₂ hU subset_rfl) ⊗ₜ[k] cls (part G h₂ h₁ hU.symm (union_comm U₁ U₂).subset))
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩ := hc
      rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
      · simp
      have hc : squareCentre ∈ unitSquare := by
        constructor <;> constructor <;> norm_num [squareCentre]
      rcases hd.mapsTo hc with hm | hm
      · have hh := disc_subset_of_mem hd h₁ h₂ hU subset_rfl hc hm
        have e : ∀ i, cls (k := k) (part (G i) h₂ h₁ hU.symm (union_comm U₁ U₂).subset) =
            cls (part (G i₀) h₂ h₁ hU.symm (union_comm U₁ U₂).subset) := fun i =>
          cls_part_eq h₂ h₁ hU.symm _ hh (ha i i₀)
        have := congrArg
          (· ⊗ₜ[k] cls (k := k) (part (G i₀) h₂ h₁ hU.symm (union_comm U₁ U₂).subset))
          (sum_smul_part h₁ h₂ hU subset_rfl hh hy ha h0)
        simpa [e, sum_tmul, smul_tmul'] using this
      · have hh := disc_subset_of_mem hd h₂ h₁ hU.symm (union_comm U₁ U₂).subset hc hm
        have e : ∀ i, cls (k := k) (part (G i) h₁ h₂ hU subset_rfl) =
            cls (part (G i₀) h₁ h₂ hU subset_rfl) := fun i =>
          cls_part_eq h₁ h₂ hU _ hh (ha i i₀)
        have := congrArg (cls (k := k) (part (G i₀) h₁ h₂ hU subset_rfl) ⊗ₜ[k] ·)
          (sum_smul_part h₂ h₁ hU.symm (union_comm U₁ U₂).subset hh hy ha h0)
        simpa [e, tmul_sum, tmul_smul] using this)

include hU in
/-- **The string nets of a disjoint union** of two open parts of a surface are the tensor product of
the string nets of the parts: the isomorphism takes two graphs to the graph in the union that
consists of them. -/
theorem exists_tensorEquiv :
    (∃ e : NetSpace k C σ U₁ ⊗[k] NetSpace k C σ U₂ ≃ₗ[k] NetSpace k C σ (U₁ ∪ U₂),
      ∀ (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂) (G : ColouredGraph C σ (U₁ ∪ U₂)),
        G.AgreeOutside G₁.toGraphData U₂ → G.AgreeOutside G₂.toGraphData U₁ →
          e (netClass k σ (Finsupp.single G₁ 1) ⊗ₜ netClass k σ (Finsupp.single G₂ 1)) =
            netClass k σ (Finsupp.single G 1)) ∧
      ∀ (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂),
        ∃ G : ColouredGraph C σ (U₁ ∪ U₂),
          G.AgreeOutside G₁.toGraphData U₂ ∧ G.AgreeOutside G₂.toGraphData U₁ := by
  have hp : ∀ G : ColouredGraph C σ (U₁ ∪ U₂), partMap (k := k) h₁ h₂ hU (cls G) =
      cls (part G h₁ h₂ hU subset_rfl) ⊗ₜ cls (part G h₂ h₁ hU.symm (union_comm U₁ U₂).subset) :=
    fun G => by
      refine (Submodule.liftQ_apply _ _ _).trans ?_
      rw [Finsupp.linearCombination_single, one_smul]
  refine ⟨⟨LinearEquiv.ofLinearMap (TensorProduct.lift (unionBilinear h₁ h₂ hU))
    (partMap h₁ h₂ hU) (hom_ext fun G => ?_) (TensorProduct.ext ?_), fun G₁ G₂ G g₁ g₂ => ?_⟩,
    fun G₁ G₂ => ⟨union hU G₁ G₂, ⟨union_occursOutside_left hU G₁ G₂ (support_subset_part G₂),
      left_occursOutside hU G₁ G₂⟩, union_occursOutside_right hU G₁ G₂ (support_subset_part G₁),
      right_occursOutside hU G₁ G₂⟩⟩
  · rw [LinearMap.comp_apply, hp, TensorProduct.lift.tmul, unionBilinear_cls, LinearMap.id_apply]
    exact netClass_eq_of_agreeOutside_empty (union_part h₁ h₂ hU G)
  · refine hom_ext fun G₁ => hom_ext fun G₂ => ?_
    change partMap h₁ h₂ hU (TensorProduct.lift (unionBilinear h₁ h₂ hU) (cls G₁ ⊗ₜ cls G₂)) =
      cls G₁ ⊗ₜ cls G₂
    rw [TensorProduct.lift.tmul, unionBilinear_cls, hp]
    exact congrArg₂ _ (netClass_eq_of_agreeOutside_empty (part_union_left h₁ h₂ hU G₁ G₂))
      (netClass_eq_of_agreeOutside_empty (part_union_right h₁ h₂ hU G₁ G₂))
  · refine (TensorProduct.lift.tmul _ _).trans ((unionBilinear_cls h₁ h₂ hU G₁ G₂).trans
      (netClass_eq_of_agreeOutside_empty ⟨?_, ?_⟩))
    · exact occursOutside_of_parts _ h₁ h₂ hU subset_rfl (by
        rw [empty_union]
        exact OccursOutside.trans (union_occursOutside_left hU G₁ G₂ (support_subset_part G₂)) g₁.2)
        (by
        rw [empty_union]
        exact OccursOutside.trans (union_occursOutside_right hU G₁ G₂ (support_subset_part G₁))
          g₂.2)
    · exact occursOutside_of_parts _ h₁ h₂ hU subset_rfl (by
        rw [empty_union]
        exact OccursOutside.trans g₁.1 (left_occursOutside hU G₁ G₂)) (by
        rw [empty_union]
        exact OccursOutside.trans g₂.1 (right_occursOutside hU G₁ G₂))

end Class

end FurtherNotions.StringNetUnion
