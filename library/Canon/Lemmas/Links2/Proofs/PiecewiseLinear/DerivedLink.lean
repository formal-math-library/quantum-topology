import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereFaces
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.LinkTriangles
import Canon.Lemmas.Links2.Proofs.Triangulation.DerivedSubdivision

/-!
# Links in derived subdivisions

`Canon.GluingSpines.derivedLink` lists the triangles around a vertex in the derived subdivision of
a geometric complex. They are the triangles of a link in the barycentric subdivision of the abstract
complex, each face being replaced by the point chosen in it.

## Main results

* `Published2.Links.PiecewiseLinear.mem_derivedLink_centre_iff`: the triangles around the point in
  a face.
* `Published2.Links.PiecewiseLinear.mem_derivedLink_iff`: the triangles around a vertex.
-/

open DefectTQFT Geometry

namespace Published2.Links.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E}

/-- The triangles around the point `c s` of a face `s` in the derived subdivision are those of the
link of the vertex `s` in the barycentric subdivision. -/
theorem mem_derivedLink_centre_iff (hK : K.faces.Finite) (hc : Canon.Ends.IsCentreMap K c)
    {s : Finset E} (hs : s ∈ K.faces) (x : Finset E) :
    x ∈ Canon.GluingSpines.derivedLink hK hc (c s) ↔
      ∃ C ∈ ((barycentricSubdivision K.toPreAbstractSimplicialComplex).link {s}).faces,
        C.card = 3 ∧ C.image c = x := by
  set P := barycentricSubdivision K.toPreAbstractSimplicialComplex
  have key {C : Finset (Finset E)} (hsC : s ∉ C) (hC : insert s C ∈ P.faces) :
      (insert s C).image c = insert (c s) (C.image c) ∧ c s ∉ C.image c ∧
        (C.image c).card = C.card := by
    have hinj := hc.injOn.mono hC.2.1
    refine ⟨Finset.image_insert .., fun h => ?_, Finset.card_image_of_injOn (hinj.mono ?_)⟩
    · obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 h
      exact hsC (hinj (Finset.mem_insert_of_mem ht) (Finset.mem_insert_self s C) hts ▸ ht)
    · exact Finset.coe_subset.2 (Finset.subset_insert s C)
  simp only [Canon.GluingSpines.derivedLink, Canon.mem_linkTriangles, Triangulation.mem_derived_iff,
    ← and_assoc, mem_link_singleton_iff]
  constructor
  · rintro ⟨⟨hx, C, hC, hCx⟩, h3⟩
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 (hCx ▸ Finset.mem_insert_self (c s) x)
    obtain rfl := hc.injOn (hC.2.1 t ht) hs hts
    rw [← Finset.insert_erase ht] at hC hCx
    obtain ⟨h1, h2, h4⟩ := key (Finset.notMem_erase t C) hC
    have h5 : (C.erase t).image c = x := by
      rw [← Finset.erase_insert h2, ← h1, hCx, Finset.erase_insert hx]
    exact ⟨C.erase t, ⟨⟨Finset.notMem_erase t C, hC⟩, by rw [← h4, h5, h3]⟩, h5⟩
  · rintro ⟨C, ⟨⟨hsC, hC⟩, h3⟩, rfl⟩
    obtain ⟨h1, h2, h4⟩ := key hsC hC
    exact ⟨⟨h2, _, hC, h1⟩, h4.trans h3⟩

/-- **The triangles around a vertex** of a geometric complex in the derived subdivision are those of
the link of this vertex in the barycentric subdivision, with each face replaced by the point in
it. -/
theorem mem_derivedLink_iff (hK : K.faces.Finite) (hc : Canon.Ends.IsCentreMap K c)
    {q : E} (hq : {q} ∈ K.faces) (x : Finset E) :
    x ∈ Canon.GluingSpines.derivedLink hK hc q ↔
      ∃ C ∈ ((barycentricSubdivision K.toPreAbstractSimplicialComplex).link {{q}}).faces,
        C.card = 3 ∧ C.image c = x := by
  rw [← mem_derivedLink_centre_iff hK hc hq, hc.apply_singleton hq]

end Published2.Links.PiecewiseLinear
