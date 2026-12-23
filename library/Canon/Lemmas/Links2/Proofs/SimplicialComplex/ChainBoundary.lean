import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Bridge.Proofs.CraneYetter.Moves.Sphere

/-!
# The boundary modulo two of a chain of edges

`Canon.Pachner.chainBoundary L P a` is the coefficient at the vertex `a` of the boundary of the
chain `P` of edges of the triangles `L`, modulo two.  It is the coefficient of the differential of
the official simplicial chain complex with coefficients in `ZMod 2`, from degree one to degree zero.

## Main results

* `Published2.Links.SimplicialComplex.chainBoundary_eq_d`: the agreement for every chain.
* `Published2.Links.SimplicialComplex.exists_chain`: every function on edges is such a chain.
-/

universe u

open AbstractSimplicialComplex Canon.Pachner

namespace Published2.Links.SimplicialComplex

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {L : Finset (Finset V)}

/-- Modulo two the boundary of an edge is the sum of its two vertices. -/
theorem simplicialBoundaryMap_single (s : K.Simplex 1) (r : ZMod 2) (a : V) :
    simplicialBoundaryMap K (ZMod 2) 0 (Finsupp.single s r)
      ⟨{a}, K.singleton_mem a, Finset.card_singleton a⟩ = if a ∈ s.vertices then r else 0 := by
  classical
  have hv : ∀ x, x ∈ s.vertices ↔ s.vertex 0 = x ∨ s.vertex 1 = x := fun x => by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s.vertices s.card_eq, Set.mem_range,
      Fin.exists_fin_two]
    rfl
  have h01 : s.vertex 0 ≠ s.vertex 1 := fun h => by simpa using s.vertex.injective h
  have h0 : (s.deleteVertex 0).vertices = {s.vertex 1} := by
    ext x
    rw [Simplex.deleteVertex, Finset.mem_erase, hv, Finset.mem_singleton]
    grind
  have h1 : (s.deleteVertex 1).vertices = {s.vertex 0} := by
    ext x
    rw [Simplex.deleteVertex, Finset.mem_erase, hv, Finset.mem_singleton]
    grind
  rw [simplicialBoundaryMap, Finsupp.linearCombination_single, Fin.sum_univ_two]
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, Simplex.ext_iff, h0, h1,
    Finset.singleton_inj, hv]
  by_cases e0 : s.vertex 0 = a
  · have e1 : s.vertex 1 ≠ a := fun h => h01 (e0.trans h.symm)
    simp [e0, e1]
  · simp [e0]

/-- **The boundary modulo two of the proofs is the official differential.**  Let `K` be a complex
whose edges are those of the sets in `L`, and let `P` be a function on edges, seen as a chain `c` of
`K`.  The value of `Canon.Pachner.chainBoundary` at a point is the coefficient there of the
differential of `c` in the simplicial chain complex with coefficients in `ZMod 2`. -/
theorem chainBoundary_eq_d (hK : ∀ e : Finset V, e.card = 2 → (e ∈ K ↔ ∃ t ∈ L, e ⊆ t))
    {P : Finset V → ZMod 2} {c : K.Simplex 1 →₀ ZMod 2} (hc : ∀ s, c s = P s.vertices)
    {y : K.Simplex 0 →₀ ZMod 2} (hy : ((K.simplicialChainComplex (ZMod 2)).d 1 0).hom c = y)
    (a : V) : chainBoundary L P a = y ⟨{a}, K.singleton_mem a, Finset.card_singleton a⟩ := by
  have hd : (K.simplicialChainComplex (ZMod 2)).d 1 0 =
      ModuleCat.ofHom (simplicialBoundaryMap K (ZMod 2) 0) :=
    ChainComplex.of_d (fun q => ModuleCat.of (ZMod 2) (K.Simplex q →₀ ZMod 2))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K (ZMod 2) q)) 0
  rw [hd] at hy
  obtain rfl : simplicialBoundaryMap K (ZMod 2) 0 c = y := hy
  have hinj : Function.Injective (Simplex.vertices : K.Simplex 1 → Finset V) :=
    fun s t => Simplex.ext
  conv_rhs => rw [← c.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [simplicialBoundaryMap_single, hc]
  rw [← Finset.sum_filter, chainBoundary, ← Finset.sum_image (f := P) hinj.injOn]
  refine (Finset.sum_subset (fun e he => ?_) fun e he hne => ?_).symm
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨t, ht, hst⟩ := (hK _ s.card_eq).1 s.mem
    exact Finset.mem_filter.2 ⟨mem_edgesOf.2 ⟨t, ht, hst, s.card_eq⟩, (Finset.mem_filter.1 hs).2⟩
  · obtain ⟨he, hae⟩ := Finset.mem_filter.1 he
    obtain ⟨t, ht, het, h2⟩ := mem_edgesOf.1 he
    by_contra h
    exact hne (Finset.mem_image.2 ⟨⟨e, (hK e h2).2 ⟨t, ht, het⟩, h2⟩,
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rwa [hc]), hae⟩, rfl⟩)

/-- Every function on edges is a chain of a complex with finitely many edges. -/
theorem exists_chain (hK : ∀ e : Finset V, e.card = 2 → (e ∈ K ↔ ∃ t ∈ L, e ⊆ t))
    (P : Finset V → ZMod 2) : ∃ c : K.Simplex 1 →₀ ZMod 2, ∀ s, c s = P s.vertices := by
  have : Finite (K.Simplex 1) := Finite.of_injective (β := edgesOf L)
    (fun s => ⟨s.vertices, by
      obtain ⟨t, ht, hst⟩ := (hK _ s.card_eq).1 s.mem
      exact mem_edgesOf.2 ⟨t, ht, hst, s.card_eq⟩⟩)
    fun s t h => Simplex.ext (congrArg Subtype.val h)
  exact ⟨Finsupp.equivFunOnFinite.symm fun s => P s.vertices, fun _ => rfl⟩

end Published2.Links.SimplicialComplex
