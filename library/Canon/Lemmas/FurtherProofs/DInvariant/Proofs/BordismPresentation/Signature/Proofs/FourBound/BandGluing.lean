import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.LayeredWord
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandFoot

/-!
# The surgery between the slices of a band

The feet of the sides of a band, their discs conjugated where necessary, are oriented tubes in the
first slice, the feet of the other sides are tubes in the second, and the exit map is the surgery
gluing between them.
-/

open scoped Manifold ContDiff Topology

open Set Filter Function

open Canon

open Canon.FlowHandle (boxFlow boxDomain boxOrbits boxExtend IsFlowBox)

open Canon.BorromeanTubes (squeeze)

open Canon.Link (discFlip)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {φ : ℝ → X → X} {Y Y' : BordismB.ClosedOrientedManifold 3}
  {κ : Y.carrier → X} {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier]

omit [IsManifold (𝓡 4) ∞ X] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
/-- The foot of a box with its second plane conjugated is the foot at the conjugated point. -/
theorem sideCoord_discFlip (c : ℂ × ℂ → X) (b : Bool) (q : Circle × ℂ) :
    sideCoord φ κ (fun p => c (p.1, discFlip b p.2)) q =
      sideCoord φ κ c (q.1, discFlip b q.2) := by
  have hn : ‖discFlip b q.2‖ = ‖q.2‖ := by cases b <;> simp [discFlip]
  simp only [sideCoord, sidePoint, squeeze_one, map_smul, hn]

end FurtherProofs.DInvariant.BordismPresentation.Signature

end
