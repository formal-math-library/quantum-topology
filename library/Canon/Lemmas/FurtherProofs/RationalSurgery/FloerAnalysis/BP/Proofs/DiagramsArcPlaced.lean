/-
Every diagram of a knot is arc placed.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStraight
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.SphereClass

/-!
# Every diagram of a knot is arc placed

The knot of a diagram is straightened at its basepoints.  The circles of the diagram bound discs
off the straight knot, so the diagram is arc placed for it, and the inverse of the straightening
diffeomorphism carries this back to the knot itself.

## Main results

* `FloerAnalysis.BP.diagramsArcPlaced`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open Canon MOV _root_.FloerAnalysis.MOV

/-- Every diagram of a knot in a connected three-manifold is arc placed. -/
theorem diagramsArcPlaced : DiagramsArcPlaced := by
  intro M _ L D z h
  obtain ⟨H₁, H₂, ι, hD, hK⟩ := h
  obtain ⟨N, Φ, T, L', h₁, h₂, hmove, hL', hdia, hst⟩ := exists_straightDiagram hD hK
  obtain ⟨hlower, hupper⟩ := exists_discs_of_straight N h₁ h₂ hdia hst
  have hplaced := isArcPlaced_of_isKnotDiagram hD hdia
    (fun j => by simpa using hlower (Fin.cast D.genus_add_k_sub_one.symm j))
    (fun j => by simpa using hupper (Fin.cast D.genus_add_k_sub_one.symm j))
  have hcomp : Φ.symm ∘ L'.toCircle 0 = L.toCircle 0 := by
    funext c
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    simp [hL']
  exact ⟨_, _, hcomp ▸ hplaced.map Φ.symm hmove.preserves.symm_diffeomorph⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
