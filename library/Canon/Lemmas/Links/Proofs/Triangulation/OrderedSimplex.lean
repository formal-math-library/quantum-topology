import Canon.Lemmas.SharedLemmasB.Proofs.OrderedComplexes
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# The triangles of an ordered simplex

In the simplicial complexes `Canon.OrderedSimplicialComplex` the vertices of each simplex are
ordered, in the triangulations `OrderedTriangulation` all vertices. So an ordered triangulation is
an ordered complex on the numbers of its vertices, and the ordered complexes that arise in this way
are the finite ones whose orders come from a total order of all vertices. The triangle on three
vertices of a simplex, `Canon.OrderedSimplicialComplex.Simplex.triangle` in the first setting and
`OrderedTriangulation.Simplex.triangle` in the second, is the same.

## Main results

* `Published.Links.Triangulation.exists_orderedComplex`: from triangulations to complexes.
* `Published.Links.Triangulation.exists_orderedTriangulation`: from complexes to triangulations.
-/

namespace Published.Links.Triangulation

/-- The triangle `OrderedTriangulation.Simplex.triangle` is the triangle
`Canon.OrderedSimplicialComplex.Simplex.triangle`: the simplices of an ordered triangulation are
those of an ordered complex on the numbers of its vertices, as increasing sequences of vertices,
and the triangle on the vertices in three positions of a simplex is the same in both. -/
theorem exists_orderedComplex {M : Type*} [TopologicalSpace M] (T : OrderedTriangulation M) :
    ∃ (K : Canon.OrderedSimplicialComplex (Fin T.card)) (e : ∀ k, T.Simplex k ≃ K.Simplex k),
      (∀ v w, K.rel v w → v < w) ∧ (∀ k σ, (e k σ).1 = σ.1) ∧
        ∀ (k : ℕ) (σ : T.Simplex k) (i j l : Fin (k + 1)) (h : i < j) (h' : j < l),
          e 2 (σ.triangle i j l h h') = (e k σ).triangle i j l ⟨h, h'⟩ := by
  obtain ⟨K, e, -, he, -⟩ := SharedLemmasB.exists_simplex_equiv T
  refine ⟨K, e, fun v w h => ?_, he, fun k σ i j l h h' => Subtype.ext ((he 2 _).trans ?_)⟩
  · have hvw (i j : Fin 2) (hij : i < j) : K.rel (![v, w] i) (![v, w] j) := by
      fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
    let τ : K.Simplex 1 := ⟨![v, w], hvw, by simpa [Finset.image] using K.mem_of_rel h⟩
    have hτ := ((e 1).symm τ).2.1 (show (0 : Fin 2) < 1 by decide)
    rwa [← he, Equiv.apply_symm_apply] at hτ
  · change ![σ.1 i, σ.1 j, σ.1 l] = ![(e k σ).1 i, (e k σ).1 j, (e k σ).1 l]
    rw [he]

/-- Conversely, let the vertices of a finite ordered complex be numbered in such a way that the
vertices of each simplex are ordered by their numbers. Then, up to the names of the vertices, the
simplices of the complex are those of an ordered triangulation, and the triangle on the vertices in
three positions of a simplex is the same in both. -/
theorem exists_orderedTriangulation {V : Type*} [DecidableEq V]
    (K : Canon.OrderedSimplicialComplex V) {n : ℕ} (o : V ≃ Fin n)
    (hK : ∀ v w, K.rel v w → o v < o w) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : OrderedTriangulation M) (a : Fin T.card ≃ V)
      (e : ∀ k, T.Simplex k ≃ K.Simplex k),
      (∀ v w, v < w ↔ o (a v) < o (a w)) ∧ (∀ k σ, (e k σ).1 = a ∘ σ.1) ∧
        ∀ (k : ℕ) (σ : T.Simplex k) (i j l : Fin (k + 1)) (h : i < j) (h' : j < l),
          e 2 (σ.triangle i j l h h') = (e k σ).triangle i j l ⟨h, h'⟩ := by
  classical
  let φ : V ↪ EuclideanSpace ℝ (Fin n) :=
    ⟨fun v => EuclideanSpace.single (o v) 1, fun v w h => o.injective
      (TriangulationB.linearIndependent_euclideanSpace_single.injective h)⟩
  let K' : AbstractSimplicialComplex (Fin n) :=
    { K.toPreAbstractSimplicialComplex.map o with
      singleton_mem := fun v => ⟨{o.symm v}, K.singleton_mem _, by simp⟩ }
  let L := TriangulationB.euclideanComplex K'
  have hL : L.faces = (fun s : Finset V => s.map φ) '' K.faces := by
    refine (Set.image_image _ _ _).trans (Set.image_congr fun s _ => ?_)
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  have hLf (s : Finset V) : s.map φ ∈ L.faces ↔ s ∈ K.faces := by
    rw [hL]
    exact (Finset.map_injective φ).mem_set_image
  have hLv (v : V) : φ v ∈ L.vertices := by
    rw [Geometry.SimplicialComplex.mem_vertices, ← Finset.map_singleton, hLf]
    exact K.singleton_mem v
  have hLs (x : L.vertices) : ∃ v, φ v = x := by
    obtain ⟨s, -, hs⟩ := hL.le (L.mem_vertices.1 x.2)
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 (hs.ge (Finset.mem_singleton_self _))
    exact ⟨v, hv⟩
  let b : V ≃ L.vertices := Equiv.ofBijective (fun v => ⟨φ v, hLv v⟩)
    ⟨fun v w h => φ.injective (congrArg Subtype.val h), fun x =>
      (hLs x).imp fun v hv => Subtype.ext hv⟩
  let T : OrderedTriangulation L.space :=
    { N := n
      complex := L
      finite_faces := TriangulationB.finite_faces_euclideanComplex K'
      homeo := Homeomorph.refl _
      vertexOrder := LinearOrder.lift' (o ∘ b.symm) (o.injective.comp b.symm.injective) }
  let m := @monoEquivOfFin T.complex.vertices T.fintypeVertices T.vertexOrder T.card rfl
  let a : Fin T.card ≃ V := m.toEquiv.trans b.symm
  have ha (i : Fin T.card) : φ (a i) = T.vertex i := congrArg Subtype.val (b.apply_symm_apply (m i))
  have ha' (i j : Fin T.card) : o (a i) < o (a j) ↔ i < j := by
    let := T.vertexOrder
    exact m.lt_iff_lt
  have hf {k : ℕ} (s : Fin (k + 1) → Fin T.card) :
      (Finset.univ.image s).map T.vertex ∈ L.faces ↔ Finset.univ.image (a ∘ s) ∈ K.faces := by
    rw [← hLf, ← Finset.image_image, ← show a.toEmbedding.trans φ = T.vertex from
      Function.Embedding.ext ha, ← Finset.map_map, Finset.map_eq_image a.toEmbedding]
    rfl
  refine ⟨L.space, _, T, a, fun k => (Equiv.arrowCongr (Equiv.refl _) a).subtypeEquiv fun s =>
    ⟨fun h => ⟨fun i j hij => ?_, (hf s).1 h.2⟩,
      fun h => ⟨fun i j hij => (ha' _ _).1 (hK _ _ (h.1 i j hij)), (hf s).2 h.2⟩⟩,
    fun _ _ => (ha' _ _).symm, fun _ _ => rfl,
    fun k σ i j l h h' => Subtype.ext (funext fun x => ?_)⟩
  · refine (K.rel_or_rel ((hf s).1 h.2) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ?_).resolve_right ?_
    · exact fun e => (h.1 hij).ne (a.injective e)
    · exact fun e => (h.1 hij).asymm ((ha' _ _).1 (hK _ _ e))
  · fin_cases x <;> rfl

end Published.Links.Triangulation
