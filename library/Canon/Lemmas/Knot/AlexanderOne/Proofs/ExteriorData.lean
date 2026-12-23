/-
The infinite cyclic covering of the exterior of thin tori around the pushed ovals.
-/
import Canon.Lemmas.Knot.AlexanderOne.Proofs.DiscAssembly
import Canon.Lemmas.Knot.AlexanderOne.RimCover

/-!
# The covering of the exterior of the thin tori

For compression data of a knot with Alexander polynomial one and rims of the pushed ovals, the
open ball without the pushed surface is path connected with infinite cyclic fundamental group,
and so the exterior of the thin tori has a simply connected covering with deck group `ℤ`.

## Main results

* `Knot.AlexanderOne.CutData.exists_cover_exterior`: the covering.
-/

open Set Metric Topology TopManifold
open scoped Manifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace Knot.AlexanderOne.CutData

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

/-- The open ball without the pushed surface has infinite cyclic group. -/
theorem nonempty_mulEquiv_int_ballCompl (x : D.ballCompl) :
    Nonempty (FundamentalGroup D.ballCompl x ≃* Multiplicative ℤ) := by
  obtain ⟨f⟩ := nonempty_mulEquiv_int_openBall D.isPushDepth D.isSideCollar
    (isCompact_stereoInv_image D.isSeifert) D.knot.toSphere.isClosed_carrier D.carrier_nonempty
    (isPathConnected_stereoInv_image_diff D.isSeifert) (D.ballComplHomeomorph.symm x)
  let E : FundamentalGroupoid D.ballCompl ≌
      FundamentalGroupoid (openBallCompl (stereoInv '' D.surface) D.depth) :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv D.ballComplHomeomorph.symm.toHomotopyEquiv
  exact ⟨(E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)).trans f⟩

variable {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- **The covering of the exterior**: simply connected, with deck group `ℤ`. -/
theorem exists_cover_exterior (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction (Multiplicative ℤ) E)
      (p : E → exterior D.ballCompl ρ), IsQuotientCoveringMap p (Multiplicative ℤ) ∧
        SimplyConnectedSpace E :=
  have := D.pathConnectedSpace_ballCompl
  Rim.exists_cover hρ hd D.isOpen_ballCompl D.nonempty_mulEquiv_int_ballCompl

end Knot.AlexanderOne.CutData
