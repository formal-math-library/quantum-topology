/-
The barycentric subdivision of the proofs on halved complexes is the official one.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Basic

/-!
# Barycentric subdivisions of finite complexes

`LowDimensionalTopology.subdivisionComplex` is the barycentric subdivision of a finite complex, given by its
list of faces; its vertices are the numbers of the faces in the list.  The official
`DefectTQFT.barycentricSubdivision` has the faces themselves as vertices.  Naming each number by its
face is an isomorphism of the two complexes.

## Main results

* `Published3.Links.map_subdivisionComplex`: naming the vertices carries the one complex to the
  other.
* `Published3.Links.existsUnique_subdivisionFace_eq`: the vertices correspond bijectively.
-/

namespace Published3.Links

open LowDimensionalTopology

variable {ι : Type*} [DecidableEq ι]

/-- **The barycentric subdivisions agree.**  Let `K` be a simplicial complex with the finite set `J`
of faces.  When each vertex of the subdivision of the proofs is named by its face, its simplices are
those of the official barycentric subdivision of `K`. -/
theorem map_subdivisionComplex {K : PreAbstractSimplicialComplex ι} {J : Finset (Finset ι)}
    (hJ : K.faces = J) :
    (subdivisionComplex J).toPreAbstractSimplicialComplex.map (subdivisionFace J) =
      DefectTQFT.barycentricSubdivision K := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun c => ⟨?_, fun ⟨hne, hsub, hc⟩ => ?_⟩)
  · rintro ⟨s, ⟨hne, hs⟩, rfl⟩
    refine ⟨hne.image _, fun σ hσ => ?_, by rwa [Finset.coe_image]⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hσ
    rw [hJ]
    exact subdivisionFace_mem i
  · have himg : (Finset.univ.filter fun i => subdivisionFace J i ∈ c).image (subdivisionFace J) =
        c := by
      ext σ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hσ => ?_⟩
      obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq (J := J) (Finset.mem_coe.1 (hJ ▸ hsub σ hσ))
      exact ⟨i, hσ, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := subdivisionFace J), himg]
      exact hne
    · rw [← Finset.coe_image, himg]
      exact hc

omit [DecidableEq ι] in
/-- The vertices of the two subdivisions correspond: every face has exactly one number. -/
theorem existsUnique_subdivisionFace_eq {K : PreAbstractSimplicialComplex ι}
    {J : Finset (Finset ι)} (hJ : K.faces = J) {σ : Finset ι} :
    σ ∈ K.faces ↔ ∃! i, subdivisionFace J i = σ := by
  rw [hJ]
  refine ⟨fun h => ?_, fun ⟨i, hi, _⟩ => hi ▸ subdivisionFace_mem i⟩
  obtain ⟨i, hi⟩ := exists_subdivisionFace_eq h
  exact ⟨i, hi, fun j hj => subdivisionFace_injective (hj.trans hi.symm)⟩

end Published3.Links
