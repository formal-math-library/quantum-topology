/-
An ideal triangulation of the complement of a knot in the 3-sphere.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.FurtherTheory.IdealExterior.FiveTwoPoint
import Canon.Lemmas.FurtherTheory.IdealExterior.WholeMap
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FiveTwo
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Mirror
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# The complement of a closed braid of the knot `5₂`

The three tetrahedra of the ideal triangulation of the complement of `5₂`, with their corners cut
off, are glued to a compact part of the complement of any closed braid of the braid word of the
knot, with an interior that is homeomorphic to the complement.

## Main results

* `FurtherNotions.KnotTriangulations.exists_isTriangulationOf_of_isGluedPair`
* `FurtherNotions.KnotTriangulations.exists_isTriangulationOf_knotComplement`
-/

noncomputable section

open Set Topology TuraevViro QuantumTeichmuller SpineCalculus QuantisationTheory.FiveTwo FurtherTheory
open FurtherTheory.TriangulationSigns FurtherTheory.IdealExterior FurtherTheory.FiveTwoCollapse
open FurtherTheory.BraidComplexPair (fiveTwoWord)
open scoped Manifold

namespace FurtherNotions.KnotTriangulations

/-- **The complement from the H-triangulation.**  If the H-triangulation of `5₂` is glued to the
sphere with a set as the edge of the knot, then the ideal triangulation is one of a compact part of
the complement of the set, of which the interior is homeomorphic to the complement. -/
theorem exists_isTriangulationOf_of_isGluedPair
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsGluedPair fiveTwoHTriangulation K
      (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩)) :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : GluedTetrahedra ↥S)
      (φ : fiveTwoTriangulation.Tet ≃ T.Tet),
      S ⊆ Kᶜ ∧ Nonempty (interior S ≃ₜ ↥Kᶜ) ∧ T.IsIdeal ∧
        fiveTwoTriangulation.IsTriangulationOf o T φ := by
  obtain ⟨H, ψ, hg, hi, -, rfl⟩ := hK
  have hπ := tableGluing_gluedSpace (p := hPartner) hi ψ (by decide) H.perm_apex
    (fun f => (hg f).1) fun f => (hg f).2
  obtain ⟨Φ, hΦ, hr, -⟩ := exists_isOpenEmbedding hπ tableGluing_fiveTwoPoint H.homeo
  replace hr := hr.trans (congrArg compl (image_knotEdge H ψ hi))
  set K := edgePoints fiveTwoHTriangulation H ψ
    (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩)
  obtain ⟨S, hS, ⟨h⟩, ⟨e⟩⟩ := exists_homeomorph_interior (T := fiveTwoIdeal) (fun _ _ => trivial)
    (fun t a => eq_apex tableGluing_fiveTwoPoint t a) hΦ
  rw [hr] at hS
  let T := mapGlued fiveTwoIdeal h
  have hI : T.IsIdeal := ⟨fun _ _ => trivial,
    GluedTetrahedra.IsOrientedIdeal.not_hasReversedEdge (T := fiveTwoIdeal)
      isTorusCusped_fiveTwoIdeal.1⟩
  have hor := isTriangulationOf_or_reverse (T := T) isLinked_fiveTwoTriangulation
    (show HasGluing fiveTwoTriangulation T (Equiv.refl (Fin 3)) from hasGluing_fiveTwoIdeal)
    (Manifold.sphereOrientation 3)
  rcases hor with h | h
  · exact ⟨_, S, T, _, hS, ⟨e.trans (Homeomorph.setCongr hr)⟩, hI, h⟩
  · exact ⟨_, S, T, _, hS, ⟨e.trans (Homeomorph.setCongr hr)⟩, hI, isTriangulationOf_neg h⟩

/-- **An ideal triangulation of a knot complement.**  The closure of a braid, the knot `5₂`, has a
complement of which the three tetrahedra are an ideal triangulation, for one of the orientations of
the sphere. -/
theorem exists_isTriangulationOf_knotComplement :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T : GluedTetrahedra ↥S)
      (φ : fiveTwoTriangulation.Tet ≃ T.Tet),
      Braid.IsClosedBraid fiveTwoWord K ∧ S ⊆ K.toSphere.carrierᶜ ∧
        Nonempty (interior S ≃ₜ ↥K.toSphere.carrierᶜ) ∧ T.IsIdeal ∧
        fiveTwoTriangulation.IsTriangulationOf o T φ := by
  obtain ⟨K, hK⟩ : ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid fiveTwoWord K := by
    have := Braid.ClosedBraid.exists_isClosedBraid fiveTwoWord
    rwa [show Braid.ClosedBraid.numCycles (Braid.strandPerm fiveTwoWord) = 1 by decide] at this
  obtain ⟨φ, hφ⟩ := BraidComplexPair.exists_linkSet_fiveTwoWord hK (.refl _) (image_id _)
  obtain ⟨ψ, hψ⟩ := BraidTables.exists_homeomorph_of_linkSet φ
  obtain ⟨o, S, T, τ, h⟩ := exists_isTriangulationOf_of_isGluedPair
    (isGluedPair_of_fiveTwoGluing ψ)
  rw [hψ, hφ] at h
  exact ⟨K, o, S, T, τ, hK, h⟩

end FurtherNotions.KnotTriangulations

end
