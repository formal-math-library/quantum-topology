import Canon.Lemmas.StateSum.StellarSphere
import Canon.Published2.Topology.SimplicialCohomology

/-!
# Labellings by differences as simplicial coboundaries

A function on the vertices of a simplicial complex is a simplicial `0`-cochain, and the labelling
`StateSum.differenceLabel` of the ordered edges by its differences is the coboundary of this
cochain.
-/

namespace Published2.Links.StateSum

open AbstractSimplicialComplex SimplicialCohomology

variable {V G : Type*} [LinearOrder V] [AddCommGroup G] (L : AbstractSimplicialComplex V)

/-- The simplicial `0`-cochain with the values of a function on the vertices. -/
noncomputable def vertexCochain (C : V → G) : (L.simplicialChainComplex ℤ).X 0 →ₗ[ℤ] G :=
  (Finsupp.linearCombination ℤ fun s => C (s.vertex 0) : (L.Simplex 0 →₀ ℤ) →ₗ[ℤ] G)

variable {L}

/-- The value of the cochain of a function at a simplex with one vertex is that of the function at
this vertex. -/
theorem vertexCochain_single (C : V → G) {s : L.Simplex 0} {v : V} (h : s.vertices = {v}) :
    vertexCochain L C (Finsupp.single s 1 : L.Simplex 0 →₀ ℤ) = C v := by
  have hv : s.vertex 0 = v := Finset.mem_singleton.1 (h ▸ s.vertex_mem 0)
  exact (Finsupp.linearCombination_single ℤ (1 : ℤ) s).trans ((one_smul ℤ _).trans (congrArg C hv))

variable (L) in
/-- Every simplicial `0`-cochain has the values of a function on the vertices, of exactly one. -/
theorem bijective_vertexCochain : Function.Bijective (vertexCochain L : (V → G) → _) := by
  have hs (v : V) : ({v} : Finset V) ∈ L := L.singleton_mem v
  refine ⟨fun C C' h => funext fun v => ?_, fun f =>
    ⟨fun v => f (Finsupp.single ⟨{v}, hs v, rfl⟩ 1 : L.Simplex 0 →₀ ℤ), ?_⟩⟩
  · have hv : (⟨{v}, hs v, rfl⟩ : L.Simplex 0).vertices = {v} := rfl
    exact (vertexCochain_single C hv).symm.trans
      ((LinearMap.congr_fun h _).trans (vertexCochain_single C' hv))
  · refine Finsupp.lhom_ext' (M := ℤ) (N := G) fun s => LinearMap.ext_ring ?_
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.card_eq
    obtain rfl : s = ⟨{v}, hs v, rfl⟩ := AbstractSimplicialComplex.Simplex.ext hv
    exact vertexCochain_single (fun v => f (Finsupp.single ⟨{v}, hs v, rfl⟩ 1 : L.Simplex 0 →₀ ℤ))
      (s := ⟨{v}, hs v, rfl⟩) rfl

/-- The labelling of the ordered edges of a complex `K` by the differences of a function on the
vertices is the coboundary of the function.  The coboundary is taken in any abstract simplicial
complex `L` that contains `K`, such as `K` itself if all vertices belong to it. -/
theorem differenceLabel_eq_coboundary {K : PreAbstractSimplicialComplex V}
    (hK : K ≤ L.toPreAbstractSimplicialComplex) (C : V → G) (e : K.OrdEdge) :
    _root_.StateSum.differenceLabel K C e =
      coboundary L ℤ G 0 (vertexCochain L C)
        (Finsupp.single ⟨e.verts, hK e.verts_mem, e.card_verts⟩ 1 : L.Simplex 1 →₀ ℤ) := by
  set s : L.Simplex 1 := ⟨e.verts, hK e.verts_mem, e.card_verts⟩ with hs
  have hd : (L.simplicialChainComplex ℤ).d 1 0 = ModuleCat.ofHom (simplicialBoundaryMap L ℤ 0) :=
    ChainComplex.of_d (fun q => ModuleCat.of ℤ (L.Simplex q →₀ ℤ))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap L ℤ q)) 0
  have h0 : (s.deleteVertex 0).vertices = {e.1.2} :=
    Finset.erase_orderEmbOfFin_pair_zero rfl e.2.1 _
  have h1 : (s.deleteVertex 1).vertices = {e.1.1} :=
    Finset.erase_orderEmbOfFin_pair_one rfl e.2.1 _
  have hb : simplicialBoundaryMap L ℤ 0 (Finsupp.single s 1) =
      Finsupp.single (s.deleteVertex 0) 1 - Finsupp.single (s.deleteVertex 1) 1 := by
    rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  calc C e.1.2 - C e.1.1 = vertexCochain L C (Finsupp.single (s.deleteVertex 0) 1 -
        Finsupp.single (s.deleteVertex 1) 1 : L.Simplex 0 →₀ ℤ) := by
        rw [← vertexCochain_single C h0, ← vertexCochain_single C h1]
        exact (map_sub (vertexCochain L C) _ _).symm
    _ = vertexCochain L C (simplicialBoundaryMap L ℤ 0 (Finsupp.single s 1)) := by rw [hb]
    _ = _ := by rw [coboundary, hd]; rfl

end Published2.Links.StateSum
