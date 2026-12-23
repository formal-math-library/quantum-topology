import Canon.Lemmas.FiniteGauge.ColouringExistence
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# Path transports on a triangulated space

The transports along the edges of a triangulation form a flat colouring, every flat colouring by a
finite group comes from a path transport, and path transports with one colouring differ by a gauge
transformation that is trivial at the vertices.

* `FurtherTheory.exists_edgeValue_eq`: the existence.
* `FurtherTheory.exists_eq_gauge_of_edgeValue_eq`: the uniqueness.
-/

open Set SingularSimplex

noncomputable section

namespace FurtherTheory

variable {G : Type*} [Group G]

section Realization

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- Path transports on the realisation of a complex that agree on the edges differ by a gauge
transformation that is trivial at the vertices. -/
theorem exists_eq_gauge_of_linePath_eq (ρ ρ' : PathTransport K.stdRealization G)
    (h : ∀ i j hij, ρ.toFun (K.linePath (K.vertex i) (K.vertex j) hij) =
      ρ'.toFun (K.linePath (K.vertex i) (K.vertex j) hij)) :
    ∃ k : K.stdRealization → G, (∀ i, k (K.vertex i) = 1) ∧ ρ' = ρ.gauge k := by
  classical
  choose v hv using K.exists_mem_openStar
  -- the path from the vertex of the star to the point
  let ℓ : ∀ x, Path (K.vertex (v x)) x := fun x =>
    K.linePath (K.vertex (v x)) x (K.lineMap_vertex_mem_realization' (hv x))
  let k : K.stdRealization → G := fun x => (ρ.toFun (ℓ x))⁻¹ * ρ'.toFun (ℓ x)
  have hmem : ∀ {f : Finset ι} {i : ι}, i ∈ f → (K.vertex i : ι → ℝ) ∈
      AbstractSimplicialComplex.closedFace f := fun hi => by
    rw [K.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace hi
  refine ⟨k, fun i => ?_, ?_⟩
  · have hvi : v (K.vertex i) = i := K.vertex_mem_openStar_iff.1 (hv _)
    have key : ∀ (σ : PathTransport K.stdRealization G) (j : ι) (_ : j = i) (hj),
        σ.toFun (K.linePath (K.vertex j) (K.vertex i) hj) = 1 := by
      rintro σ j rfl hj
      exact K.map_linePath_self σ _ hj
    simp only [k, ℓ]
    rw [key ρ _ hvi, key ρ' _ hvi, inv_one, mul_one]
  refine PathTransport.ext' fun {x y} γ => PathTransport.eq_of_forall_nhds _ _ (fun z =>
    ⟨K.openStarB (v z), (K.isOpen_openStar _).mem_nhds (hv z), fun a b δ hδ => ?_⟩) γ
  set j := v z
  have ha : a ∈ K.openStarB j := by simpa using hδ 0
  have hb : b ∈ K.openStarB j := by simpa using hδ 1
  -- from the vertex to a point of its open star
  have main : ∀ (σ : PathTransport K.stdRealization G) (x : K.stdRealization)
      (hx : x ∈ K.openStarB j), ∃ hj,
      σ.toFun (K.linePath (K.vertex j) x (K.lineMap_vertex_mem_realization' hx)) =
        σ.toFun (K.linePath (K.vertex j) (K.vertex (v x)) hj) * σ.toFun (ℓ x) := by
    intro σ x hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 x.2
    have hjf := hmem (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxf (ne_of_gt hx))
    have hvf := hmem
      (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxf (ne_of_gt (hv x)))
    refine ⟨fun t => AbstractSimplicialComplex.closedFace_subset_realization K hf
      (AbstractSimplicialComplex.convex_closedFace f hjf hvf (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)), ?_⟩
    exact (K.map_linePath_mul σ hf hjf hvf hxf _ _ _).symm
  have hval : ∀ σ : PathTransport K.stdRealization G, σ.toFun δ =
      (σ.toFun (K.linePath (K.vertex j) a (K.lineMap_vertex_mem_realization' ha)))⁻¹ *
        σ.toFun (K.linePath (K.vertex j) b (K.lineMap_vertex_mem_realization' hb)) := by
    intro σ
    have t1 := K.map_mul_linePath_vertex σ δ hδ (K.lineMap_vertex_mem_realization ha)
      (K.lineMap_vertex_mem_realization hb)
    obtain ⟨fa, hfa, hafa, hjfa⟩ := K.exists_face_of_mem_openStar ha
    obtain ⟨fb, hfb, hbfb, hjfb⟩ := K.exists_face_of_mem_openStar hb
    rw [eq_inv_of_mul_eq_one_left (K.map_linePath_mul_symm σ hfa hafa hjfa _
        (K.lineMap_vertex_mem_realization' ha)),
      eq_inv_of_mul_eq_one_left (K.map_linePath_mul_symm σ hfb hbfb hjfb _
        (K.lineMap_vertex_mem_realization' hb))] at t1
    rw [← t1, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨hja, ea⟩ := main ρ a ha
  obtain ⟨hjb, eb⟩ := main ρ b hb
  obtain ⟨_, ea'⟩ := main ρ' a ha
  obtain ⟨_, eb'⟩ := main ρ' b hb
  rw [PathTransport.gauge_toFun, hval, hval, ea, eb, ea', eb', ← h j (v a) hja, ← h j (v b) hjb]
  simp only [k]
  group

end Realization

section Triangulation

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- Every flat colouring by a finite group consists of the transports of a path transport along
the edges. -/
theorem exists_edgeValue_eq [Finite G] (c : T.FlatColouring G) :
    ∃ ρ : PathTransport X G, ∀ {d : ℕ} (s : T.Simplex d) (a b : Fin (d + 1)) (h : a < b),
      ρ.edgeValue s.toSSet a b = c (s.edge a b h) := by
  obtain ⟨P, t, rfl⟩ := FiniteGauge.PrincipalBundleB.exists_colouring_eq T c
  obtain ⟨S, -, hS⟩ := P.exists_section_edgeValue_eq_colouring T t
  exact ⟨_, hS⟩

/-- The pull-back of a path transport to the realisation, on the edge of a triangulation. -/
theorem comap_toHomeomorph_linePath (ρ : PathTransport X G) (e : T.Simplex 1) (h) :
    (ρ.comap (T.toHomeomorph : C(T.complex.stdRealization, X))).toFun
        (T.complex.linePath (T.complex.vertex (e.vertex 0)) (T.complex.vertex (e.vertex 1)) h) =
      ρ.edgeValue e.toSSet 0 1 := by
  classical
  have hpt : ∀ t : unitInterval, toMap e.toSSet (stdVertexPath 0 1 t) = T.toHomeomorph
      (T.complex.linePath (T.complex.vertex (e.vertex 0)) (T.complex.vertex (e.vertex 1)) h t) := by
    intro t
    rw [TriangulationB.Simplex.toMap_toSSet]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
      AbstractSimplicialComplex.coe_vertex]
    exact coe_map_stdVertexPath e.vertex 0 1 t
  have h0 := hpt 0
  have h1 := hpt 1
  rw [Path.source, Path.source] at h0
  rw [Path.target, Path.target] at h1
  have hpath : vertexPath e.toSSet 0 1 =
      ((T.complex.linePath (T.complex.vertex (e.vertex 0)) (T.complex.vertex (e.vertex 1)) h).map
        T.toHomeomorph.continuous).cast h0 h1 := by
    ext t
    exact hpt t
  rw [PathTransport.edgeValue, hpath, PathTransport.map_cast]
  rfl

/-- Path transports with the same transports along the edges of a triangulation differ by a gauge
transformation that is trivial at the vertices. -/
theorem exists_eq_gauge_of_edgeValue_eq (ρ ρ' : PathTransport X G)
    (h : ∀ e : T.Simplex 1, ρ.edgeValue e.toSSet 0 1 = ρ'.edgeValue e.toSSet 0 1) :
    ∃ k : X → G, (∀ i, k (T.toHomeomorph (T.complex.vertex i)) = 1) ∧ ρ' = ρ.gauge k := by
  classical
  let φ : C(T.complex.stdRealization, X) := T.toHomeomorph
  have hlt : ∀ i j, i < j → ∀ hij,
      (ρ.comap φ).toFun (T.complex.linePath (T.complex.vertex i) (T.complex.vertex j) hij) =
        (ρ'.comap φ).toFun (T.complex.linePath (T.complex.vertex i) (T.complex.vertex j) hij) := by
    intro i j hij hs
    obtain ⟨f, hf, hi, hj⟩ := T.complex.exists_face_of_lineMap_vertex_vertex_mem hs
    let e : T.Simplex 1 := ⟨{i, j}, T.down_closed f hf _
      (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) (Finset.insert_nonempty _ _),
      Finset.card_pair hij.ne⟩
    obtain ⟨h0, h1⟩ := e.vertex_eq_of_eq_pair hij rfl
    have key := fun hs => (comap_toHomeomorph_linePath T ρ e hs).trans ((h e).trans
      (comap_toHomeomorph_linePath T ρ' e hs).symm)
    rw [h0, h1] at key
    exact key hs
  obtain ⟨k, hk, e⟩ := exists_eq_gauge_of_linePath_eq T.complex (ρ.comap φ) (ρ'.comap φ)
    fun i j hij => by
      obtain ⟨f, hf, hi, hj⟩ := T.complex.exists_face_of_lineMap_vertex_vertex_mem hij
      have hmem : ∀ {i}, i ∈ f → (T.complex.vertex i : Fin T.numVertices → ℝ) ∈
          AbstractSimplicialComplex.closedFace f := fun hi => by
        rw [T.complex.coe_vertex]
        exact AbstractSimplicialComplex.single_mem_closedFace hi
      rcases lt_trichotomy i j with hlt' | rfl | hgt
      · exact hlt i j hlt' hij
      · rw [T.complex.map_linePath_self, T.complex.map_linePath_self]
      · have hji : ∀ t : unitInterval,
            (1 - (t : ℝ)) • (T.complex.vertex j : Fin T.numVertices → ℝ) +
            (t : ℝ) • (T.complex.vertex i : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization :=
          T.complex.lineMap_vertex_vertex_mem_realization hf hj hi
        rw [eq_inv_of_mul_eq_one_left
            (T.complex.map_linePath_mul_symm (ρ.comap φ) hf (hmem hi) (hmem hj) hij hji),
          eq_inv_of_mul_eq_one_left
            (T.complex.map_linePath_mul_symm (ρ'.comap φ) hf (hmem hi) (hmem hj) hij hji),
          hlt j i hgt hji]
  refine ⟨k ∘ T.toHomeomorph.symm, fun i => ?_, PathTransport.ext' fun {x y} γ => ?_⟩
  · rw [Function.comp_apply, Homeomorph.symm_apply_apply, hk]
  · have h1 := congrArg (fun σ => PathTransport.toFun σ (γ.map T.toHomeomorph.symm.continuous)) e
    have h2 : ∀ σ : PathTransport X G,
        (σ.comap φ).toFun (γ.map T.toHomeomorph.symm.continuous) = σ.toFun γ := fun σ => by
      have h3 : (γ.map T.toHomeomorph.symm.continuous).map φ.continuous =
          γ.cast (T.toHomeomorph.apply_symm_apply x) (T.toHomeomorph.apply_symm_apply y) := by
        ext t
        exact T.toHomeomorph.apply_symm_apply (γ t)
      exact (congrArg σ.toFun h3).trans (σ.map_cast _ _ _)
    rw [PathTransport.gauge_toFun, h2, h2] at h1
    exact h1

end Triangulation

end FurtherTheory

end
