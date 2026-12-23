import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Euler

/-!
# Sums over the simplices round a face are boundaries modulo 2

For a finite set `T` of triangles the proofs use, with coefficients modulo 2, the sum over the
triangles at an edge of a function of the triangles (`Canon.TriangleSurface.coboundary`) and the sum
over the edges at a vertex of a function of the edges (`Canon.TriangleSurface.edgeSum`, and
`Canon.TriangleSurface.edgeSumMap` for the edges and vertices off the boundary).  These are the
boundary maps of the simplicial chain complex
`AbstractSimplicialComplex.simplicialChainComplex` with coefficients in `ZMod 2`.

## Main results

* `Published2.Links.TriangleSurface.coboundary_eq_simplicialBoundaryMap`: for triangles.
* `Published2.Links.TriangleSurface.edgeSum_eq_simplicialBoundaryMap`: for edges, and
  `port_edgeSum_eq_simplicialBoundaryMap` for the copy `Port.TriangleSurface.edgeSum`.
* `Published2.Links.TriangleSurface.edgeSumMap_eq_simplicialBoundaryMap`: for the edges off the
  boundary, at the vertices off the boundary.
-/

open Finset AbstractSimplicialComplex

namespace Published2.Links.TriangleSurface

variable {α : Type*} [LinearOrder α] {K : AbstractSimplicialComplex α} {q : ℕ}

/-- Modulo 2, deleting the vertices of a simplex in turn gives a face once when it lies in the
simplex, and never when it does not. -/
theorem sum_deleteVertex (s : K.Simplex (q + 1)) (f : K.Simplex q) :
    ∑ m, Finsupp.single (s.deleteVertex m) (1 : ZMod 2) f =
      if f.vertices ⊆ s.vertices then 1 else 0 := by
  classical
  simp only [Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨x, hx⟩ := card_eq_one.1 (show (s.vertices \ f.vertices).card = 1 by
      rw [card_sdiff_of_subset h, s.card_eq, f.card_eq]; omega)
    have hxs : x ∈ s.vertices ∧ x ∉ f.vertices := mem_sdiff.1 (hx ▸ mem_singleton_self x)
    obtain ⟨m, rfl⟩ : ∃ m, s.vertex m = x := by
      have : x ∈ Set.range s.vertex := by
        rw [Simplex.vertex, range_orderEmbOfFin]
        exact hxs.1
      exact this
    have key : ∀ m', s.deleteVertex m' = f ↔ m' = m := by
      intro m'
      refine ⟨fun e => ?_, ?_⟩
      · by_contra hne
        refine hxs.2 ?_
        rw [← e]
        exact mem_erase.2 ⟨fun e' => hne (s.vertex.injective e').symm, s.vertex_mem m⟩
      · rintro rfl
        refine Simplex.ext ?_
        change s.vertices.erase (s.vertex m') = f.vertices
        rw [← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self h]
    simp only [key, sum_ite_eq', mem_univ, if_true]
  · refine sum_eq_zero fun m _ => if_neg fun e => h ?_
    rw [← e]
    exact erase_subset _ _

/-- The simplicial chain `∑ z(s) s` with coefficients modulo 2, over a finite set `Z` of
`q`-simplices. -/
noncomputable def chain {Z : Finset (Finset α)} (hZ : ∀ s ∈ Z, s ∈ K ∧ s.card = q + 1)
    (z : Finset α → ZMod 2) : K.Simplex q →₀ ZMod 2 :=
  ∑ s : Z, Finsupp.single ⟨s.1, (hZ s.1 s.2).1, (hZ s.1 s.2).2⟩ (z s.1)

/-- Modulo 2 the coefficient of a face in the boundary of a chain is the sum of the coefficients of
the simplices that contain it. -/
theorem simplicialBoundaryMap_chain {Z : Finset (Finset α)}
    (hZ : ∀ s ∈ Z, s ∈ K ∧ s.card = q + 1 + 1) (z : Finset α → ZMod 2) (f : K.Simplex q) :
    simplicialBoundaryMap K (ZMod 2) q (chain hZ z) f = ∑ s ∈ Z with f.vertices ⊆ s, z s := by
  have hone : ∀ m : ℕ, (((-1) ^ m : ℤ) : ZMod 2) = 1 := fun m => by
    push_cast
    rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  have hs : ∀ (s : K.Simplex (q + 1)) (a : ZMod 2),
      simplicialBoundaryMap K (ZMod 2) q (Finsupp.single s a) f =
        if f.vertices ⊆ s.vertices then a else 0 := by
    intro s a
    rw [simplicialBoundaryMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
      Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, zsmul_eq_mul, hone, one_mul]
    rw [sum_deleteVertex, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [chain, map_sum, Finsupp.finsetSum_apply, sum_filter]
  simp only [hs]
  exact (sum_subtype Z (fun _ => Iff.rfl) fun s => if f.vertices ⊆ s then z s else 0).symm

variable {T : Finset (Finset α)}

/-- The mod 2 sum at an edge of a function `R` of the triangles in `T` is the coefficient of the
edge in the boundary of the chain `∑ R(t) t` of triangles.  This holds for every set `T` of
triangles, in every simplicial complex `K` that contains them, such as the one they generate. -/
theorem coboundary_eq_simplicialBoundaryMap (hT : ∀ t ∈ T, t ∈ K ∧ t.card = 3)
    (R : Finset α → ZMod 2) (e : K.Simplex 1) :
    Canon.TriangleSurface.coboundary T R e.vertices =
      simplicialBoundaryMap K (ZMod 2) 1 (chain hT R) e :=
  (simplicialBoundaryMap_chain hT R e).symm

/-- The mod 2 sum at a vertex of a function `z` of the edges in `Z` is the coefficient of the vertex
in the boundary of the chain `∑ z(e) e` of edges, for every set `Z` of edges of a simplicial complex
`K`. -/
theorem edgeSum_eq_simplicialBoundaryMap {Z : Finset (Finset α)} (hZ : ∀ e ∈ Z, e ∈ K ∧ e.card = 2)
    (z : Finset α → ZMod 2) (v : α) :
    Canon.TriangleSurface.edgeSum Z z v =
      simplicialBoundaryMap K (ZMod 2) 0 (chain hZ z)
        ⟨{v}, K.singleton_mem v, card_singleton v⟩ := by
  simp only [simplicialBoundaryMap_chain, singleton_subset_iff]
  rfl

/-- The mod 2 sum `Port.TriangleSurface.edgeSum` at a vertex of a function `z` of the edges in `Z`
is the coefficient of the vertex in the boundary of the chain `∑ z(e) e` of edges, for every set `Z`
of edges of a simplicial complex `K`. -/
theorem port_edgeSum_eq_simplicialBoundaryMap {Z : Finset (Finset α)}
    (hZ : ∀ e ∈ Z, e ∈ K ∧ e.card = 2) (z : Finset α → ZMod 2) (v : α) :
    Port.TriangleSurface.edgeSum Z z v =
      simplicialBoundaryMap K (ZMod 2) 0 (chain hZ z)
        ⟨{v}, K.singleton_mem v, card_singleton v⟩ :=
  edgeSum_eq_simplicialBoundaryMap hZ z v

/-- The edges of triangles of a complex that are not on the boundary are edges of the complex. -/
theorem interior_mem (hT : ∀ t ∈ T, t ∈ K) (e : Finset α)
    (he : e ∈ Canon.TriangleSurface.interior T) : e ∈ K ∧ e.card = 2 := by
  obtain ⟨h2, t, ht, het⟩ := Canon.TriangleSurface.mem_edges.1 (mem_sdiff.1 he).1
  exact ⟨(K.isRelLowerSet_faces (hT t ht)).2 het (card_pos.1 (by omega)), h2⟩

/-- The map `Canon.TriangleSurface.edgeSumMap T` takes a chain of edges off the boundary of `T` to
its boundary modulo 2, of which it keeps the coefficients at the vertices off the boundary of `T`.
This holds for every set `T` of triangles, in every simplicial complex `K` that contains them. -/
theorem edgeSumMap_eq_simplicialBoundaryMap (hT : ∀ t ∈ T, t ∈ K) (z : Finset α → ZMod 2)
    (v : Canon.TriangleSurface.interiorVertices T) :
    Canon.TriangleSurface.edgeSumMap T (fun e => z e) v =
      simplicialBoundaryMap K (ZMod 2) 0 (chain (interior_mem hT) z)
        ⟨{v.1}, K.singleton_mem v, card_singleton v.1⟩ := by
  rw [Canon.TriangleSurface.edgeSumMap_apply, edgeSum_eq_simplicialBoundaryMap (interior_mem hT)]

end Published2.Links.TriangleSurface
