/-
Knot Floer homology over the field with two elements detects the genus.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Between.Extend
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.GenusGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Step.SaddleFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.GenusOfExterior

/-!
# Detection of the genus over the field with two elements

The exterior of a Seifert surface of least positive genus has a knot end, whose isolated state has
homology at a grading at least the genus.

## Main results

* `FloerAnalysis.Grid.nontrivial_gridHomology_genus`
-/

open Metric (sphere)
open Grid (Diagram)
open Canon.Sutured (Piece)
open FurtherProofs.RationalSurgery.Canon.Sutured (sphereFlowOrientation)
open scoped Manifold DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open FurtherProofs.RationalSurgery

/-- **Hat grid homology over the field with two elements is not zero at the genus.** -/
theorem nontrivial_gridHomology_genus
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (n : ℕ) (G : Diagram n) (hG : G.Presents K) (i : Fin n) :
    Nontrivial (⨁ d : ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => ((Knot.genus K : ℤ) : ℚ)) := by
  refine nontrivial_gridHomology_genus_of_exterior (fun k F g hpos hg hF => ?_) K n G hG i
  obtain ⟨τ, E, φ, hX⟩ := Canon.Sutured.exists_isSurfaceExterior F
  obtain ⟨C⟩ := hX.nonempty_knotEnd hg hF
    (fun hψ hm hr _ => hψ.exists_vanishingPattern sphereFlowOrientation hm hr)
    fun T hψ _ _ hS hinv G hexact hG => Canon.Sutured.Piece.exists_slabExtension T hψ hS
      hinv G hexact hG
  exact ⟨C.link, C.carrier_eq, C.exists_nontrivial_gridHomology hX hpos hg hF⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
