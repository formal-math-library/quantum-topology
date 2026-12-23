/-
Links with one code have images carried into each other by homeomorphisms of the sphere.
-/
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.StereoIsotopyProper

/-!
# The image of a link with a given code

A code determines its link up to the numbering and the directions of the components and an
isotopy, and none of these changes the image up to a homeomorphism of the sphere.  So a polygonal
link drawn by the code has the image of every link with this code, up to such a homeomorphism.

## Main results

* `Diagram.PD.IsDiagramOfSphere.coarseEquivalent_polygonCarrier`: a link of the sphere and a
  polygonal link with the same code.
-/

open scoped Manifold
open Knot

namespace Diagram.PD

variable {k k' : ℕ} {P : PD} {o o' : P.Orientation}

/-- Two links of space with one code have, in the sphere, images carried into each other by a
homeomorphism, whatever the directions. -/
theorem IsDiagramOf.coarseEquivalent_carrier_toSphere
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k'}
    (h : P.IsDiagramOf o L) (h' : P.IsDiagramOf o' L') :
    CoarseEquivalent L.toSphere.carrier L'.toSphere.carrier := by
  obtain rfl : k = k' := h.numComponents_eq.symm.trans h'.numComponents_eq
  obtain ⟨ε, hε⟩ := h.exists_reorient o'
  obtain ⟨σ, hσ⟩ := hε.equivalent h'
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h1 := hσ.toSphere.coarseEquivalent_carrier_sphere
  rwa [Link.carrier_toSphere, Link.carrier_reindex, Link.carrier_reorient,
    ← Link.carrier_toSphere] at h1

/-- **A link and the polygons of its code.**  A homeomorphism of the sphere carries a link with
the code `P` onto a polygonal link whose diagram is `P`. -/
theorem IsDiagramOfSphere.coarseEquivalent_polygonCarrier
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {m : Fin k' → ℕ}
    {v : (j : Fin k') → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : P.IsDiagramOfSphere o K) (hv : P.IsDiagramOfPolygons v) :
    CoarseEquivalent K.carrier (stereoInv '' polygonCarrier v) := by
  obtain ⟨L, hK, hL⟩ := h
  obtain ⟨o', M, hM, hiso⟩ := hv.exists_isDiagramOf_ambientIsotopic
  obtain ⟨φ, -, -, hφ⟩ := hiso.image_stereoInv
  obtain ⟨ψ, hψ⟩ := hL.coarseEquivalent_carrier_toSphere hM
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨χ, hχ⟩ := hK.coarseEquivalent_carrier_sphere
  refine ⟨χ.trans (ψ.trans (φ 1).symm), ?_⟩
  show (fun x => (φ 1).symm (ψ (χ x))) '' K.carrier = _
  rw [← Set.image_image (⇑(φ 1).symm) (fun x => ψ (χ x)), ← Set.image_image (⇑ψ) (⇑χ), hχ, hψ,
    Link.carrier_toSphere, ← hφ]
  exact (φ 1).toEquiv.symm_image_image _

end Diagram.PD
