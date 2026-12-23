import Canon.Lemmas.Links2.Proofs.TriangleSurface.Boundary
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Tetrahedra
import Canon.Published2.SimplicialPair.RelativeChains

/-!
# Interior edges and vertices of a set of triangles, and relative chains modulo 2

The proofs record a triangulated surface by the finite set `T` of its triangles.  Its interior edges
and interior vertices are the official interior simplices of the complex that `T` generates, and the
map from functions of triangles to functions of interior edges is the differential of the chain
complex relative to the boundary, with coefficients modulo 2.

## Main results

* `Published2.Links.TriangleSurface.mem_boundary_iff`: boundary edges.
* `Published2.Links.TriangleSurface.mem_interior_iff`,
  `Published2.Links.TriangleSurface.mem_interiorVertices_iff`: interior edges and vertices.
* `Published2.Links.TriangleSurface.coefficients_d`: the differential in degree two.
* `Published2.Links.TriangleSurface.port_mem_interior_iff`,
  `Published2.Links.TriangleSurface.port_coefficients_d`: the same for the copies in
  `Port.TriangleSurface`.
-/

open Finset AbstractSimplicialComplex
open Published2.Pseudomanifold Published2.SimplicialComplex Published2.SimplicialPair

namespace Published2.Links.TriangleSurface

section Interior

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} (hT : ∀ t ∈ T, t.card = 3)

include hT

/-- **Boundary edges agree.**  The boundary edges of a set of triangles are the edges of the
official boundary of the complex that it generates. -/
theorem mem_boundary_iff {e : Finset α} :
    e ∈ Canon.TriangleSurface.boundary T ↔
      e ∈ boundary (generatedBy (T : Set (Finset α))) 2 ∧ e.card = 2 := by
  rw [Canon.TriangleSurface.boundary, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have he := (Canon.TriangleSurface.mem_edges.1 h1).1
    exact ⟨(mem_boundary_generatedBy two_ne_zero hT (card_pos.1 (by omega))).2
      ⟨e, he, subset_rfl, h2⟩, he⟩
  · rintro ⟨h1, he⟩
    obtain ⟨u, hu, heu, h2⟩ :=
      (mem_boundary_generatedBy two_ne_zero hT (card_pos.1 (by omega))).1 h1
    obtain rfl := eq_of_subset_of_card_le heu (by omega)
    obtain ⟨t, ht⟩ := card_pos.1 (h2.symm ▸ one_pos : 0 < Canon.TriangleSurface.degree T e)
    exact ⟨Canon.TriangleSurface.mem_edges.2 ⟨he, t, mem_filter.1 ht⟩, h2⟩

/-- **Interior edges agree.**  The interior edges of a set of triangles are the official interior
simplices with two vertices of the complex that it generates. -/
theorem mem_interior_iff {e : Finset α} :
    e ∈ Canon.TriangleSurface.interior T ↔
      e ∈ interiorSimplices (generatedBy (T : Set (Finset α))) 2 ∧ e.card = 2 := by
  rw [Canon.TriangleSurface.interior, mem_sdiff, mem_boundary_iff hT]
  constructor
  · rintro ⟨h1, h2⟩
    have he := (Canon.TriangleSurface.mem_edges.1 h1).1
    exact ⟨⟨(mem_complex_iff_mem_edges he).2 h1, fun h => h2 ⟨h, he⟩⟩, he⟩
  · rintro ⟨⟨h1, h2⟩, he⟩
    exact ⟨(mem_complex_iff_mem_edges he).1 h1, fun h => h2 h.1⟩

/-- **Interior vertices agree.**  The interior vertices of a set of triangles are the official
interior simplices with one vertex of the complex that it generates. -/
theorem mem_interiorVertices_iff {v : α} :
    v ∈ Canon.TriangleSurface.interiorVertices T ↔
      {v} ∈ interiorSimplices (generatedBy (T : Set (Finset α))) 2 := by
  rw [Canon.TriangleSurface.interiorVertices, mem_sdiff, ← singleton_mem_complex,
    Canon.TriangleSurface.mem_vertices]
  refine and_congr_right fun _ => not_congr ?_
  rw [mem_boundary_generatedBy two_ne_zero hT (singleton_nonempty v)]
  constructor
  · rintro ⟨e, he, hv⟩
    exact ⟨e, ((mem_boundary_iff hT).1 he).2, singleton_subset_iff.2 hv, (mem_filter.1 he).2⟩
  · rintro ⟨e, he, hv, h⟩
    exact ⟨e, (mem_boundary_iff hT).2 ⟨(mem_boundary_generatedBy two_ne_zero hT
      (card_pos.1 (by omega))).2 ⟨e, he, subset_rfl, h⟩, he⟩, singleton_subset_iff.1 hv⟩

/-- The interior edges in `Port.TriangleSurface` of a set of triangles are the official interior
simplices with two vertices of the complex that it generates. -/
theorem port_mem_interior_iff {e : Finset α} :
    e ∈ Port.TriangleSurface.interior T ↔
      e ∈ interiorSimplices (generatedBy (T : Set (Finset α))) 2 ∧ e.card = 2 :=
  mem_interior_iff hT

end Interior

section Boundary

variable {α : Type*} {K : AbstractSimplicialComplex α} {T : Finset (Finset α)}
  (hK : ∀ s : Finset α, 1 < s.card → (s ∈ K ↔ s ∈ generatedBy (T : Set (Finset α))))

include hK

/-- The official boundary depends only on the simplices with more than one vertex. -/
theorem boundary_eq : boundary K.toPreAbstractSimplicialComplex 2 =
    boundary (generatedBy (T : Set (Finset α))) 2 := by
  have h : ∀ t : Finset α,
      (∃! u, u ∈ K.toPreAbstractSimplicialComplex ∧ t ⊆ u ∧ u.card = 2 + 1) ↔
        ∃! u, u ∈ generatedBy (T : Set (Finset α)) ∧ t ⊆ u ∧ u.card = 2 + 1 := fun t =>
    existsUnique_congr fun u => and_congr_left fun hu => hK u (by omega)
  ext s
  refine and_congr_right fun _ => exists_congr fun t => ?_
  constructor
  · exact fun ⟨h1, h2, h3, h4⟩ => ⟨(hK t (by omega)).1 h1, h2, h3, (h t).1 h4⟩
  · exact fun ⟨h1, h2, h3, h4⟩ => ⟨(hK t (by omega)).2 h1, h2, h3, (h t).2 h4⟩

/-- The triangles are the simplices with three vertices, none of which lies in the boundary. -/
theorem mem_triangles_iff (hT : ∀ t ∈ T, t.card = 3) (t : Finset α) :
    t ∈ T ↔ (t ∈ K ∧ t ∉ boundary K.toPreAbstractSimplicialComplex 2) ∧ t.card = 2 + 1 := by
  constructor
  · refine fun h => ⟨⟨(hK t (by rw [hT t h]; omega)).2
      ((mem_complex_iff_mem hT three_ne_zero (hT t h)).2 h), ?_⟩, hT t h⟩
    rintro ⟨-, e, -, hte, he, -⟩
    have := card_le_card hte
    rw [hT t h, he] at this
    omega
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact (mem_complex_iff_mem hT three_ne_zero h2).1 ((hK t (by omega)).1 h1)

/-- The interior edges are the simplices with two vertices outside the boundary. -/
theorem mem_edges_iff [DecidableEq α] (hT : ∀ t ∈ T, t.card = 3) (e : Finset α) :
    e ∈ Canon.TriangleSurface.interior T ↔
      (e ∈ K ∧ e ∉ boundary K.toPreAbstractSimplicialComplex 2) ∧ e.card = 1 + 1 := by
  rw [mem_interior_iff hT, boundary_eq hK]
  exact and_congr_left fun h => and_congr_left fun _ => (hK e (by omega)).symm

end Boundary

section Differential

variable {α : Type*} [LinearOrder α] {K : AbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex α} {q : ℕ} {Z T : Finset (Finset α)}

/-- The relative `q`-chains of a simplicial pair `(K, L)` with coefficients modulo 2 are the
functions on the finite set `Z` of the `q`-simplices of `K` outside `L`: a chain is sent to its
coefficients. -/
noncomputable def coefficients (hZ : ∀ s, s ∈ Z ↔ (s ∈ K ∧ s ∉ L) ∧ s.card = q + 1) :
    (relativeChainComplex K L (ZMod 2)).X q ≃ₗ[ZMod 2] (Z → ZMod 2) :=
  let f : (K.simplicialChainComplex (ZMod 2)).X q →ₗ[ZMod 2] (Z → ZMod 2) :=
    LinearMap.pi fun s : Z => Finsupp.lapply ⟨s.1, ((hZ s.1).1 s.2).1.1, ((hZ s.1).1 s.2).2⟩
  have hf : LinearMap.ker f = subcomplexChains K L (ZMod 2) q := by
    ext c
    refine (LinearMap.mem_ker.trans funext_iff).trans ⟨fun h s hs => ?_, fun h s => ?_⟩
    · by_contra hL
      exact (Finsupp.mem_support_iff.1 hs) (h ⟨s.vertices, (hZ _).2 ⟨⟨s.mem, hL⟩, s.card_eq⟩⟩)
    · by_contra hs
      exact ((hZ s.1).1 s.2).1.2 (h (Finsupp.mem_support_iff.2 hs))
  (Submodule.quotEquivOfEq _ _ hf.symm).trans <| f.quotKerEquivOfSurjective fun z =>
    ⟨∑ s : Z, Finsupp.single ⟨s.1, ((hZ s.1).1 s.2).1.1, ((hZ s.1).1 s.2).2⟩ (z s), by
      ext s
      change (∑ t : Z, Finsupp.single _ (z t) : K.Simplex q →₀ ZMod 2) _ = z s
      rw [Finsupp.finsetSum_apply, sum_eq_single s]
      · exact Finsupp.single_eq_same
      · exact fun t _ hts => Finsupp.single_eq_of_ne fun h =>
          hts (Subtype.ext (congrArg Simplex.vertices h).symm)
      · simp⟩

variable (hT : ∀ t ∈ T, t.card = 3)
  (hK : ∀ s : Finset α, 1 < s.card → (s ∈ K ↔ s ∈ generatedBy (T : Set (Finset α))))
  (x : (relativeChainComplex K (boundary K.toPreAbstractSimplicialComplex 2) (ZMod 2)).X 2)

/-- **The differential relative to the boundary, modulo 2.**  Let `T` be a finite set of triangles
and `K` a simplicial complex whose simplices with more than one vertex are those of the complex
generated by `T`.  On the chains of `K` relative to its boundary, with coefficients modulo 2, the
differential from triangles to edges is the map `coboundaryMap T` of the proofs, from functions of
the triangles to functions of the interior edges. -/
theorem coefficients_d :
    coefficients (mem_edges_iff hK hT) ((relativeChainComplex K _ (ZMod 2)).d 2 1 x) =
      Canon.TriangleSurface.coboundaryMap T (coefficients (mem_triangles_iff hK hT) x) := by
  obtain ⟨(c : K.Simplex 2 →₀ ZMod 2), rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hZ := mem_triangles_iff hK hT
  have hT' : ∀ t ∈ T, t ∈ K ∧ t.card = 1 + 1 + 1 := fun t h => ⟨((hZ t).1 h).1.1, hT t h⟩
  let z : Finset α → ZMod 2 := fun t =>
    if h : t ∈ T then c ⟨t, (hT' t h).1, (hT' t h).2⟩ else 0
  have hc : chain hT' z = c := by
    ext s
    have hs : s.vertices ∈ T := (mem_complex_iff_mem hT three_ne_zero s.card_eq).1
      ((hK _ (by rw [s.card_eq]; omega)).1 s.mem)
    rw [chain, Finsupp.finsetSum_apply, sum_eq_single ⟨s.vertices, hs⟩]
    · exact Finsupp.single_eq_same.trans (dif_pos hs)
    · exact fun t _ hts => Finsupp.single_eq_of_ne fun h =>
        hts (Subtype.ext (congrArg Simplex.vertices h).symm)
    · simp
  have hd : (relativeChainComplex K (boundary K.toPreAbstractSimplicialComplex 2) (ZMod 2)).d 2 1
      (Submodule.Quotient.mk c) = Submodule.Quotient.mk (simplicialBoundaryMap K (ZMod 2) 1 c) := by
    refine (congrArg (fun f => f.hom (Submodule.Quotient.mk c)) (ChainComplex.of_d
      (fun q => ModuleCat.of (ZMod 2) ((K.simplicialChainComplex (ZMod 2)).X q ⧸
        subcomplexChains K (boundary K.toPreAbstractSimplicialComplex 2) (ZMod 2) q)) _ 1)).trans ?_
    exact congrArg Submodule.Quotient.mk (congrArg (fun f => f.hom c) (ChainComplex.of_d
      (fun q => ModuleCat.of (ZMod 2) (K.Simplex q →₀ ZMod 2)) _ 1))
  funext e
  rw [hd]
  change simplicialBoundaryMap K (ZMod 2) 1 c ⟨e.1, _, _⟩ = ∑ t : T, if e.1 ⊆ t.1 then c _ else 0
  conv_lhs => rw [← hc, simplicialBoundaryMap_chain, sum_filter, ← sum_coe_sort]
  exact sum_congr rfl fun t _ => if_congr Iff.rfl (dif_pos t.2) rfl

/-- The same for the map `Port.TriangleSurface.coboundaryMap T`: on the chains of `K` relative to
its boundary, with coefficients modulo 2, it is the differential from triangles to edges. -/
theorem port_coefficients_d :
    coefficients (mem_edges_iff hK hT) ((relativeChainComplex K _ (ZMod 2)).d 2 1 x) =
      Port.TriangleSurface.coboundaryMap T (coefficients (mem_triangles_iff hK hT) x) :=
  coefficients_d hT hK x

end Differential

end Published2.Links.TriangleSurface
