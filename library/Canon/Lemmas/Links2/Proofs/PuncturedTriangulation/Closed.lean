import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Published2.ManifoldOrientation.Induced
import Canon.Published2.PuncturedTriangulation

/-!
# Smooth triangulations of a closed surface, with their restrictions

The proofs speak of a triangulation of a closed surface together with an ideal triangulation of the
complement of its vertices, the two being tied by their labels and face maps, and the second one
being smooth. Officially the first one is smooth if the ideal triangulation that it induces is. The
two notions agree: the second triangulation of such a pair is the induced one.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace Published2.Links.PuncturedTriangulation

open Surface

variable {S F E : Type*} [TopologicalSpace S]

/-- An ideal triangulation is determined by its labels and its face maps. -/
theorem idealTriangulation_ext {T T' : Surface.IdealTriangulation S F E} (h : T.side = T'.side)
    (hf : ∀ f x, T.faceMap f x = T'.faceMap f x) : T = T' := by
  obtain ⟨side, _, _, _, φ⟩ := T
  obtain ⟨side', _, _, _, φ'⟩ := T'
  obtain rfl : side = side' := h
  obtain rfl : φ = φ' := Homeomorph.ext fun z => by
    obtain ⟨⟨f, x⟩, rfl⟩ := Quot.exists_rep z
    exact hf f x
  rfl

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}

/-- **Smooth triangulations of a closed surface.** Let `T` be a triangulation of an oriented smooth
surface with the vertices `V`, and `lam` an ideal triangulation of the complement of `V`. The pair
is what the proofs call a smooth triangulation of the closed surface exactly if `T` is smooth in the
official sense and `lam` is the ideal triangulation that `T` induces. -/
theorem isSmoothClosedTriangulation_iff
    {lam : Surface.IdealTriangulation (⟨Vᶜ, T.isClosed_punctures.isOpen_compl⟩ : Opens S) F E} :
    IsSmoothClosedTriangulation o T lam ↔
      PuncturedTriangulation.IsSmooth (𝓡∂ 2) o T ∧ lam = T.toIdealTriangulation := by
  rw [PuncturedTriangulation.IsSmooth, ManifoldOrientation.restrict,
    ← Manifold.Orientation.eq_comap_of_preserves _ _ (o.restrictOpens_preserves _)]
  constructor
  · intro h
    obtain rfl : lam = T.toIdealTriangulation :=
      idealTriangulation_ext h.side_eq fun f x => Subtype.ext (h.faceMap_eq f x)
    exact ⟨h.isSmooth, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, rfl, fun _ _ => rfl, h⟩

/-- For every triangulation `T` of an oriented smooth surface: an ideal triangulation that makes `T`
a smooth triangulation of the closed surface, as the proofs understand it, exists exactly if `T` is
smooth in the official sense. -/
theorem exists_isSmoothClosedTriangulation_iff :
    (∃ (U : Opens S) (lam : Surface.IdealTriangulation U F E),
      IsSmoothClosedTriangulation o T lam) ↔ PuncturedTriangulation.IsSmooth (𝓡∂ 2) o T := by
  constructor
  · rintro ⟨U, lam, h⟩
    obtain rfl : U = ⟨Vᶜ, T.isClosed_punctures.isOpen_compl⟩ := Opens.ext h.coe_eq
    exact (isSmoothClosedTriangulation_iff.1 h).1
  · exact fun h => ⟨_, _, isSmoothClosedTriangulation_iff.2 ⟨h, rfl⟩⟩

end Published2.Links.PuncturedTriangulation
