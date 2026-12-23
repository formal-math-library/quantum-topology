/-
The star subdivision of an ideal triangulation: two constructions.
-/
import Canon.Lemmas.Links.Proofs.IdealTriangulation.StarFaceMap
import Canon.Lemmas.QuantumTrace.Reindex.RotateReindex
import Canon.Lemmas.Surface.IdealTriangulation.OneTriangle
import Canon.Lemmas.Surface.IdealTriangulation.StarTriangulation
import Canon.Published.IdealTriangulation.StarSubdivision

/-!
# The star subdivision

`Surface.IdealTriangulation.starSubdivision` and `Published.IdealTriangulation.starSubdivision`
subdivide a face of an ideal triangulation from a point of the face and triangulate the surface
without this point. For a point inside the face they give the same triangulation: they differ in the
names of the faces and edges and in the vertex at which the numbering of a new face begins.

The first construction also takes the points of the boundary edges, which lie on a side of the face.

## Main definitions and results

* `Published.Links.StarSubdivision.edgeEquiv`: the bijection of the edges.
* `Published.Links.StarSubdivision.starSubdivision_eq`: the two triangulations agree.
* `Published.Links.StarSubdivision.exists_unique_not_pos`: a point of a boundary edge, to which only
  the first construction applies.
-/

noncomputable section

namespace Published.Links.StarSubdivision

open Surface Published.IdealTriangulation StarFaceMap TopologicalSpace

variable {F E S : Type*} [TopologicalSpace S]

/-- An ideal triangulation is determined by the edges on which the sides of its faces lie and by the
characteristic maps of its faces. -/
theorem ext_faceMap {T T' : Surface.IdealTriangulation S F E}
    (hs : ∀ f i, T.side f i = T'.side f i) (hf : ∀ f y, T.faceMap f y = T'.faceMap f y) :
    T = T' := by
  obtain ⟨side, h1, h2, h3, φ⟩ := T
  obtain ⟨side', h1', h2', h3', φ'⟩ := T'
  obtain rfl : side = side' := funext fun f => funext (hs f)
  obtain rfl : φ = φ' := by
    ext p
    obtain ⟨f, y⟩ := p
    exact hf f y
  rfl

/-- The edges of the star subdivision at a point inside the face `f`: the new edge `j`, which ends
at the corner of `f` opposite to the side `j`, is named after this corner `j + 2`. -/
def edgeEquiv (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint) :
    E ⊕ Fin 3 ≃ StarEdge T.side f x.1 :=
  (Equiv.sumCongr (Equiv.refl E) (Equiv.addRight 2)).trans <| .symm <|
    Equiv.subtypeUnivEquiv fun e => by
      obtain ⟨g, i, h⟩ := starSide_surjective T.side_surjective f
        ((Equiv.sumCongr (Equiv.refl E) (Equiv.addRight 2)).symm e)
      refine ⟨faceEquiv f x g, i + turn g, (starLabel_eq T.side f x g i).trans ?_⟩
      rw [h]
      exact (Equiv.sumCongr (Equiv.refl E) (Equiv.addRight 2)).apply_symm_apply e

/-- The complement of a point as an open subset of the surface and as a subtype. -/
def complHomeomorph {s : S} {U : Opens S} (hU : (U : Set S) = {s}ᶜ) : U ≃ₜ {s' // s' ≠ s} :=
  (Homeomorph.refl S).subtype fun s' => Set.ext_iff.1 hU s'

/-- For a point inside a face, the star subdivision `Published.IdealTriangulation.starSubdivision`
is the triangulation `Surface.IdealTriangulation.starSubdivision`, with the faces and edges renamed
through `faceEquiv` and `edgeEquiv` and the vertices of each face rotated by `turn`. -/
theorem starSubdivision_eq (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (U : Opens S) (hU : (U : Set S) = {T.faceMap f x.1}ᶜ) :
    IdealTriangulation.starSubdivision T f x =
      (((T.starSubdivision f x.1
        (fun _ _ h => (T.eq_of_faceMap_eq_of_pos x.2 h.symm).imp Eq.symm Eq.symm) U
          hU).rotateReindex (faceEquiv f x) turn).relabel
            (edgeEquiv T f x).symm).congr (complHomeomorph hU) := by
  refine ext_faceMap (fun g i => ?_) fun g y => Subtype.ext (starFaceMap_eq T f x g y)
  refine (Equiv.eq_symm_apply _).2 (Subtype.ext ?_)
  exact (starLabel_eq T.side f x g i).symm

/-- The midpoint of a side of the triangle without gluings is the only point with its image in the
surface, so `Surface.IdealTriangulation.starSubdivision` applies to it; it is not inside the
triangle. -/
theorem exists_unique_not_pos : ∃ x : idealTriangle,
    (∀ g y, Surface.IdealTriangulation.oneTriangle.faceMap g y =
      Surface.IdealTriangulation.oneTriangle.faceMap () x → g = () ∧ y = x) ∧ ¬ ∀ i, 0 < x.1 i := by
  refine ⟨⟨_, sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)⟩,
    fun g y h => ⟨rfl, ?_⟩, fun h => ?_⟩
  · exact (Surface.IdealTriangulation.faceMap_injective_iff _ g).2 Function.injective_id h
  · exact (h 2).ne' (sideAt_add_two 0 (1 / 2))

end Published.Links.StarSubdivision
