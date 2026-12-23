import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived
import Canon.DefectTQFT.Orbifold.DualStratification

/-!
# Derived subdivisions and the barycentric subdivision

The proofs subdivide a geometric simplicial complex at a chosen point in each open face. The
official barycentric subdivision belongs to an abstract simplicial complex: its vertices are the
faces and its simplices the chains of faces. For every choice of the points, the abstract complex
under the derived subdivision is the official one, each face being replaced by the point in it.
The barycentres are one such choice.

## Main results

* `derived_eq_map`: the derived subdivision is the image of the official one.
* `derivedFaceIso`: their simplices correspond, with inclusions.
* `isCentreMap_barycentre`: the barycentres may be taken as the points.
-/

open Geometry

namespace Published2.Links.Triangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycentres of the faces lie in the open faces, so a complex may be subdivided at them. -/
theorem isCentreMap_barycentre (K : SimplicialComplex ℝ E) :
    Canon.Ends.IsCentreMap K fun s => s.centerMass (fun _ => (1 : ℝ)) id := by
  intro s hs
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces hs).card_pos
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hpos, ?_, ?_⟩
  · simp [hpos.ne']
  · simp [Finset.centerMass, Finset.smul_sum]

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {c : Finset E → E}

/-- The proofs' derived subdivision of a geometric complex `K` at the points `c` in its open faces
is the official barycentric subdivision of the abstract complex of `K`, with each vertex, a face
of `K`, replaced by the point in it. -/
theorem derived_eq_map (hc : Canon.Ends.IsCentreMap K c) :
    (Canon.Ends.derived K c hc).toPreAbstractSimplicialComplex =
      (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).map c := by
  ext x
  constructor
  · rintro ⟨C, hC, hne, rfl⟩
    exact ⟨C, ⟨hne, hC.1, fun s hs t ht _ => hC.2 s hs t ht⟩, rfl⟩
  · rintro ⟨C, ⟨hne, hC, hchain⟩, rfl⟩
    exact ⟨C, ⟨hC, fun s hs t ht => hchain.total hs ht⟩, hne, rfl⟩

/-- The faces of the derived subdivision are the sets of points in the faces of a chain. -/
theorem mem_derived_iff (hc : Canon.Ends.IsCentreMap K c) (x : Finset E) :
    x ∈ (Canon.Ends.derived K c hc).faces ↔
      ∃ C ∈ (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces,
        C.image c = x :=
  Set.ext_iff.1 (congrArg PreAbstractSimplicialComplex.faces (derived_eq_map hc)) x

/-- The simplices of the official barycentric subdivision of the abstract complex of `K`
correspond to the faces of the proofs' derived subdivision at the points `c`, and the
correspondence respects inclusion in both directions. -/
noncomputable def derivedFaceIso (hc : Canon.Ends.IsCentreMap K c) :
    (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces ≃o
      (Canon.Ends.derived K c hc).faces :=
  have hsub (C D : (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces) :
      C.1.image c ⊆ D.1.image c ↔ C.1 ⊆ D.1 := by
    refine ⟨fun h s hs => ?_, Finset.image_subset_image⟩
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem c hs))
    exact hc.injOn (D.2.2.1 t ht) (C.2.2.1 s hs) hts ▸ ht
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun C => ⟨C.1.image c, (mem_derived_iff hc _).2 ⟨C.1, C.2, rfl⟩⟩) hsub)
    fun ⟨x, hx⟩ => by
      obtain ⟨C, hC, rfl⟩ := (mem_derived_iff hc x).1 hx
      exact ⟨⟨C, hC⟩, rfl⟩

/-- The face of the derived subdivision that belongs to a chain of faces of `K` has the points in
these faces as its vertices. -/
theorem derivedFaceIso_apply (hc : Canon.Ends.IsCentreMap K c)
    (C : (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces) :
    (derivedFaceIso hc C : Finset E) = (C : Finset (Finset E)).image c :=
  rfl

end Published2.Links.Triangulation
