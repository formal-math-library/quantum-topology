/-
Defect surfaces pierced by lines without walls.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedComplex

/-!
# Surfaces pierced by lines

A line without walls in a region pierces every defect surface in each vertex of this region.

## Main results

* `FurtherTheory.RTDefect.exists_pierced`: the pierced defect surface.
-/

open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {D : DefectTQFT.DefectData.{u} 3}

/-- Every vertex of a region can be put on a line without walls in this region, with either sign:
this gives a defect surface with the same surface, triangulation and other strata. -/
theorem exists_pierced (x : D.Label 1) (A : AdjacencyReading D) {r : D.Label 3}
    (hx : A.fold x = .inl r) (S : DefectSurface D) {v : ℕ}
    (hv : S.shape.complex.label {v} = some ⟨3, r⟩) (ε : ℤˣ) :
    ∃ S' : DefectSurface D, S'.toExtendedSurface = S.toExtendedSurface ∧
      S'.shape.complex.label {v} = some ⟨1, x⟩ ∧ S'.shape.complex.orient {v} = ε ∧
      ∀ u ≠ {v}, S'.shape.complex.label u = S.shape.complex.label u ∧
        S'.shape.complex.orient u = S.shape.complex.orient u := by
  have hv' : v ∈ S.shape.complex.vertices := mem_faces.2 (by rw [hv]; rfl)
  have hmod : ∀ w ∈ (pierce S.shape.complex hv' x ε).vertices,
      IsModelledAt D.adjacency (pierce S.shape.complex hv' x ε) w := fun w hw =>
    isModelledAt_pierce hv' x ε A hx hv (S.shape.isModelled w
      (show {w} ∈ S.shape.complex.faces from faces_pierce hv' x ε ▸ hw))
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  refine ⟨{ toExtendedSurface := S.toExtendedSurface
            shape := ⟨pierce S.shape.complex hv' x ε, hmod⟩
            triangulation := S.triangulation
            vertex := S.vertex
            isRealisation := ⟨h1, h2, fun s => (h3 s).trans (by rw [faces_pierce]),
              fun t ht => h4 t (by rwa [faces_pierce] at ht), fun a ha hf => ?_⟩ }, rfl,
    (pierce_self hv' x ε).1, (pierce_self hv' x ε).2, fun u hu => pierce_of_ne hv' x ε hu⟩
  rw [(pierce_of_ne hv' x ε fun h => ?_).2]
  · exact h5 a ha hf
  · have := congrArg card h
    rw [card_image_of_injective _ ha.injective] at this
    simp at this

end FurtherTheory.RTDefect

end
