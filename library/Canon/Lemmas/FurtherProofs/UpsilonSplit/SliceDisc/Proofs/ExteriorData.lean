/-
The infinite cyclic covering of the exterior of thin tori around the pushed ovals.
-/
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.DiscAssembly

/-!
# The covering of the exterior of the thin tori

For compression data of a knot with Alexander polynomial one and rims of the pushed ovals, the
open ball without the pushed surface is path connected with infinite cyclic fundamental group,
and so the exterior of the thin tori has a simply connected covering with deck group `ℤ`.
-/

open Set Metric Topology TopManifold
open scoped Manifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)

/-- The knot is not empty. -/
theorem carrier_nonempty : D.knot.toSphere.carrier.Nonempty := by
  rw [Link.carrier_toSphere]
  exact ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨0, mem_range_self 0⟩)⟩

/-- The open ball without the pushed surface is path connected. -/
theorem pathConnectedSpace_ballCompl : PathConnectedSpace D.ballCompl := by
  have := pathConnectedSpace_openBall_compl D.isPushDepth D.isSideCollar
    (isCompact_stereoInv_image D.isSeifert) D.knot.toSphere.isClosed_carrier D.carrier_nonempty
  exact D.ballComplHomeomorph.surjective.pathConnectedSpace D.ballComplHomeomorph.continuous

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
