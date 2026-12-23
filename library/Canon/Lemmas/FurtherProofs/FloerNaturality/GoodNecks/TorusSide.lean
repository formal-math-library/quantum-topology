/-
The torus side of the neck of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces

/-!
# The torus side of the neck

The model of a stabilised surface is the old surface sewn to a torus along a neck.  The torus side
of the neck is the torus off the closed disc of radius one at its puncture.

## Main definitions

* `FurtherProofs.FloerNaturality.torusSide`: the torus side, a set in the model.

## Main results

* `FurtherProofs.FloerNaturality.isOpen_torusSide`: it is open.
* `FurtherProofs.FloerNaturality.closure_torusSide_subset`: its closure is a part of the torus.
-/

open Metric Set

namespace FurtherProofs.FloerNaturality

open FloerAnalysis.Stab HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The torus side of the neck of the model: the torus off the closed unit disc at the puncture. -/
def torusSide : Set (ModelSurface c) :=
  newMap c '' ((torusCoordinates.coord 0).symm '' closedBall 0 1)ᶜ

variable (hc : (c.coord 0).target = ball 0 4)
include hc

omit [RiemannSurface X] in
/-- The torus side of the neck is open. -/
theorem isOpen_torusSide : IsOpen (torusSide c) := by
  refine (newMap c).isOpen_image_of_subset_source
    (isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl ?_
  rw [newMap_source c hc]
  exact compl_subset_compl.2 (image_mono (closedBall_subset_closedBall (by norm_num)))

/-- The closure of the torus side lies in the piece of the torus. -/
theorem closure_torusSide_subset : closure (torusSide c) ⊆ (newMap c).target := by
  have hsub : ((torusCoordinates.coord 0).symm '' ball 0 1)ᶜ ⊆ (newMap c).source := by
    rw [newMap_source c hc]
    exact compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num)))
  have hopen : IsOpen ((torusCoordinates.coord 0).symm '' ball 0 1) :=
    (torusCoordinates.coord 0).symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by norm_num)).trans torusCoordinates_target.ge)
  refine (closure_minimal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
    ((hopen.isClosed_compl.isCompact.image_of_continuousOn
      ((newMap c).continuousOn.mono hsub)).isClosed)).trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (newMap c).map_source (hsub hy)

end FurtherProofs.FloerNaturality
