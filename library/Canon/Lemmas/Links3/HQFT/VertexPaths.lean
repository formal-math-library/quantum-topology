/-
The holonomies of the edges of a triangulation determine the paths at the vertices.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.HQFT.StateSum.Closed.Drag
import Canon.Published3.HQFT.EdgeHolonomy

/-!
# Paths at the vertices of a triangulation

The holonomies of a map from a triangulated space to a space `X` depend on paths from the images of
the vertices to the base point of `X`.  If these paths are known at one vertex, the holonomies
determine them up to homotopy at all vertices in the same component.

* `Published3.VertexPaths.mem_of_vertex_mem_connectedComponent`: two vertices in one component are
  joined by edges.
* `Published3.VertexPaths.homotopic_of_edgeHolonomy_eq`: equal holonomies come from homotopic paths.
* `Published3.VertexPaths.edgeHolonomy_evalAt`: a deformation of the map gives such paths.
* `Published3.VertexPaths.exists_hasEdgeHolonomy_iff`: the holonomies for paths that are constant at
  some vertices are those of the maps homotopic relative to these vertices.
-/

open AbstractSimplicialComplex CategoryTheory

namespace Published3.VertexPaths

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- The union of the simplices with vertices in `C`. -/
def carrier (C : Set (Fin T.numVertices)) : Set M :=
  ⋃ s ∈ {s ∈ T.faces | ∀ i ∈ s, i ∈ C}, T.simplex s

theorem mem_carrier {C : Set (Fin T.numVertices)} {y} : T.toHomeomorph y ∈ carrier T C ↔
    ∃ s ∈ T.faces, (∀ i ∈ s, i ∈ C) ∧ y.1 ∈ closedFace s := by
  simp [carrier, TriangulationB.simplex, and_assoc]

theorem isClosed_carrier (C : Set (Fin T.numVertices)) : IsClosed (carrier T C) :=
  (Set.toFinite _).isClosed_biUnion fun s _ =>
    T.toHomeomorph.isClosedMap _ ((isClosed_closedFace s).preimage continuous_subtype_val)

theorem vertex_mem_carrier_iff (C : Set (Fin T.numVertices)) (v : Fin T.numVertices) :
    T.vertex v ∈ carrier T C ↔ v ∈ C := by
  refine (mem_carrier T).trans ⟨fun ⟨s, _, hC, hv⟩ => hC v ?_, fun h =>
    ⟨{v}, T.singleton_mem v, by simpa using h, ?_⟩⟩
  · exact mem_of_mem_closedFace_of_ne_zero hv (by rw [coe_vertex]; simp)
  · rw [coe_vertex]
    exact single_mem_closedFace (Finset.mem_singleton_self v)

/-- If no edge leads out of `C`, then the simplices with vertices in `C` fill whole components. -/
theorem isClopen_carrier {C : Set (Fin T.numVertices)}
    (hC : ∀ v w, {v, w} ∈ T.faces → (v ∈ C ↔ w ∈ C)) : IsClopen (carrier T C) := by
  have h1 : (carrier T C)ᶜ = carrier T Cᶜ := by
    ext p
    obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
    rw [Set.mem_compl_iff, mem_carrier, mem_carrier]
    constructor
    · intro h
      obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 y.2
      refine ⟨s, hs, fun i hi hiC => h ⟨s, hs, fun j hj => ?_, hy⟩, hy⟩
      exact (hC i j (T.down_closed s hs _ (Finset.insert_subset hi
        (Finset.singleton_subset_iff.2 hj)) (Finset.insert_nonempty _ _))).1 hiC
    · rintro ⟨s, -, hs, hys⟩ ⟨t, -, ht, hyt⟩
      obtain ⟨i, hi⟩ : ∃ i, y.1 i ≠ 0 := by
        by_contra! h
        simpa [h] using hys.1.2
      exact hs i (mem_of_mem_closedFace_of_ne_zero hys hi)
        (ht i (mem_of_mem_closedFace_of_ne_zero hyt hi))
  exact ⟨isClosed_carrier T C, isClosed_compl_iff.1 (h1 ▸ isClosed_carrier T Cᶜ)⟩

/-- A set of vertices that no edge leads out of has all vertices of the components it meets. -/
theorem mem_of_vertex_mem_connectedComponent {C : Set (Fin T.numVertices)}
    (hC : ∀ v w, {v, w} ∈ T.faces → (v ∈ C ↔ w ∈ C)) {v w : Fin T.numVertices} (hv : v ∈ C)
    (h : T.vertex w ∈ connectedComponent (T.vertex v)) : w ∈ C :=
  (vertex_mem_carrier_iff T C w).1 ((isClopen_carrier T hC).connectedComponent_subset
    ((vertex_mem_carrier_iff T C v).2 hv) h)

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem homotopic_iff_of_trans {a b : X} {δ δ' : Path a x} {ε ε' : Path b x} {e : Path a b}
    (h : ((δ.symm.trans e).trans ε).Homotopic ((δ'.symm.trans e).trans ε')) :
    δ.Homotopic δ' ↔ ε.Homotopic ε' := by
  let d : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk δ
  let d' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk δ'
  let f : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk ε
  let f' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk ε'
  let m : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := Path.Homotopic.Quotient.mk e
  have h1 : (inv d ≫ m) ≫ f = (inv d' ≫ m) ≫ f' := by
    rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
    exact Path.Homotopic.Quotient.eq.2 h
  rw [← Path.Homotopic.Quotient.eq, ← Path.Homotopic.Quotient.eq]
  change d = d' ↔ f = f'
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · rw [h2] at h1
    exact (cancel_epi _).1 h1
  · rw [h2] at h1
    exact IsIso.inv_eq_inv.1 ((cancel_mono _).1 ((cancel_mono _).1 h1))

theorem trans_homotopic_cast {a b a' b' : X} {p : Path a b} {q : Path a' b'} {α : Path a a'}
    {β : Path b b'} (h : (p.trans β).Homotopic (α.trans q)) (ha : a' = x) (hb : b' = x) :
    (((α.cast rfl ha.symm).symm.trans p).trans (β.cast rfl hb.symm)).Homotopic
      (q.cast ha.symm hb.symm) := by
  subst ha hb
  let d : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b' := Path.Homotopic.Quotient.mk α
  let f : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' := Path.Homotopic.Quotient.mk β
  let m : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := Path.Homotopic.Quotient.mk p
  let l : FundamentalGroupoid.mk b' ⟶ FundamentalGroupoid.mk b' := Path.Homotopic.Quotient.mk q
  have h1 : m ≫ f = d ≫ l := Path.Homotopic.Quotient.eq.2 h
  have h2 : (Groupoid.inv d ≫ m) ≫ f = l := by
    rw [Category.assoc, h1, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc]
  exact Path.Homotopic.Quotient.exact h2

variable {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) (g : C(M, X))

/-- Equal holonomies come from homotopic paths, if the paths are homotopic at one vertex. -/
theorem homotopic_of_edgeHolonomy_eq {δ δ' : ∀ v, Path (g (T.vertex v)) x}
    (h : edgeHolonomy φ T g δ = edgeHolonomy φ T g δ') {v w : Fin T.numVertices}
    (hv : (δ v).Homotopic (δ' v)) (hw : T.vertex w ∈ connectedComponent (T.vertex v)) :
    (δ w).Homotopic (δ' w) := by
  have h1 {i j : Fin T.numVertices} (hlt : i < j) (hij : {i, j} ∈ T.faces) :
      (δ i).Homotopic (δ' i) ↔ (δ j).Homotopic (δ' j) :=
    homotopic_iff_of_trans (Path.Homotopic.Quotient.exact
      (MulOpposite.op_injective (φ.injective (congrFun h ⟨(i, j), hlt, hij⟩))))
  refine mem_of_vertex_mem_connectedComponent T (C := {v | (δ v).Homotopic (δ' v)})
    (fun i j hij => ?_) hv hw
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact h1 hlt hij
  · rfl
  · exact (h1 hlt (Finset.pair_comm i j ▸ hij)).symm

/-- If `g` is deformed to a map `f` that takes the vertices to `x`, then the holonomies of `g` for
the paths of the vertices are the classes of the loops to which `f` takes the edges. -/
theorem edgeHolonomy_evalAt {f : C(M, X)} (hf : ∀ v, f (T.vertex v) = x) (F : g.Homotopy f)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeHolonomy φ T g (fun v => (F.evalAt (T.vertex v)).cast rfl (hf v).symm) e =
      φ (FundamentalGroup.Concat.mk (((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map
        f.continuous).cast (hf _).symm (hf _).symm)) :=
  congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 (trans_homotopic_cast
      (Path.Homotopic.map_trans_evalAt F _) (hf _) (hf _)))

/-- Homotopic paths at the vertices give the same holonomies. -/
theorem edgeHolonomy_congr {δ δ' : ∀ v, Path (g (T.vertex v)) x}
    (h : ∀ v, (δ v).Homotopic (δ' v)) : edgeHolonomy φ T g δ = edgeHolonomy φ T g δ' :=
  funext fun e => congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 (((h e.1.1).symm₂.hcomp (.refl _)).hcomp (h e.1.2)))

/-- When the path at every vertex `v` is followed by a loop `c v`, the holonomy of the edge `i < j`
is multiplied by the inverse of `c i` on the left and by `c j` on the right. -/
theorem edgeHolonomy_trans (δ : ∀ v, Path (g (T.vertex v)) x) (c : Fin T.numVertices → Path x x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeHolonomy φ T g (fun v => (δ v).trans (c v)) e =
      (φ (FundamentalGroup.Concat.mk (c e.1.1)))⁻¹ * edgeHolonomy φ T g δ e *
        φ (FundamentalGroup.Concat.mk (c e.1.2)) := by
  simp only [edgeHolonomy, ← map_inv, ← map_mul, FundamentalGroup.Concat.inv_mk,
    FundamentalGroup.Concat.mk_mul_mk, Path.trans_symm]
  refine congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q))) ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Paths that are homotopic to constant ones at the vertices in `B` have the same holonomies as
paths that are constant there. -/
theorem exists_edgeHolonomy_eq {B : Set M} {δ : ∀ v, Path (g (T.vertex v)) x}
    (h : ∀ v, T.vertex v ∈ B → ∃ p : Path (g (T.vertex v)) x, (∀ t, p t = x) ∧
      p.Homotopic (δ v)) : ∃ δ' : ∀ v, Path (g (T.vertex v)) x,
      (∀ v, T.vertex v ∈ B → ∀ t, δ' v t = x) ∧ edgeHolonomy φ T g δ' = edgeHolonomy φ T g δ := by
  have h1 (v) : ∃ p : Path (g (T.vertex v)) x, (T.vertex v ∈ B → ∀ t, p t = x) ∧
      p.Homotopic (δ v) := by
    by_cases hv : T.vertex v ∈ B
    · obtain ⟨p, hp, hpv⟩ := h v hv
      exact ⟨p, fun _ => hp, hpv⟩
    · exact ⟨δ v, fun hv' => absurd hv' hv, .refl _⟩
  choose δ' hδ' hδ using h1
  exact ⟨δ', hδ', edgeHolonomy_congr T φ g hδ⟩

/-- The elements `α` on the edges are the holonomies of `g` for paths that are constant at the
vertices in `B` exactly when `g` is homotopic, relative to `B`, to a map that takes the vertices to
`x` and has the holonomies `α`. -/
theorem exists_hasEdgeHolonomy_iff {B : Set M} (hB : B ⊆ Set.range T.vertex)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    (∃ f : C(M, X), g.HomotopicRel f B ∧ (∀ v, f (T.vertex v) = x) ∧
      HQFT.HasEdgeHolonomy T f φ α) ↔
    ∃ δ : ∀ v, Path (g (T.vertex v)) x, (∀ v, T.vertex v ∈ B → ∀ t, δ v t = x) ∧
      edgeHolonomy φ T g δ = α := by
  constructor
  · rintro ⟨f, ⟨F⟩, h, hα⟩
    refine ⟨_, fun v hv t => ?_, funext fun e =>
      (edgeHolonomy_evalAt T φ g h F.toHomotopy e).trans ?_⟩
    · exact (F.eq_fst t hv).trans (((F.eq_fst 1 hv).symm.trans (F.apply_one _)).trans (h v))
    · obtain ⟨p, hp, hα⟩ := hα e
      rw [← hα]
      exact congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext (funext hp)).symm
  · rintro ⟨δ, hδ, rfl⟩
    have hx (v) (hv : T.vertex v ∈ B) : g (T.vertex v) = x := (δ v).source.symm.trans (hδ v hv 0)
    obtain ⟨f, F, h, hF⟩ := T.exists_homotopy_drag_fixed g δ {v | T.vertex v ∈ B} fun v hv =>
      ⟨hx v hv, by
        rw [show δ v = (Path.refl _).cast rfl (hx v hv).symm from
          Path.ext (funext fun t => (hδ v hv t).trans (hx v hv).symm)]⟩
    choose h hδ using h
    refine ⟨f, ⟨⟨F, fun t p hp => ?_⟩⟩, h, fun e => ⟨_, fun t => rfl,
      (edgeHolonomy_evalAt T φ g h F e).symm.trans (congrFun (edgeHolonomy_congr T φ g hδ) e)⟩⟩
    obtain ⟨v, rfl⟩ := hB hp
    refine hF (T.complex.vertex v) (fun w hw => ?_) t
    rw [coe_vertex, Pi.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hw
    exact hw.1 ▸ hp

end Published3.VertexPaths
