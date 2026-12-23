import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Proofs.FourBound.BandFoot

/-!
# The orbits of a band of saddles

Two invariant parts of a flow, left through two slices, differ by the cocores of finitely many
boxes whose sides are crossed by the orbits of the first slice. Every orbit of the first slice
reaches the second or ends at the centre of a box; the feet of the sides are tubes in the two
slices and the orbit map between the slices is defined off the cores.
-/

open scoped Manifold ContDiff Topology

open Set Filter Function

open Canon

open Canon.FlowHandle (boxFlow boxDomain boxOrbits boxExtend IsFlowBox)

open Canon.BorromeanTubes (squeeze)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {φ : ℝ → X → X} {Y Y' : BordismB.ClosedOrientedManifold 3}
  {κ' : Y'.carrier → X}

omit [IsManifold (𝓡 4) ∞ X] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
/-- The orbits of the reversed flow are those of the flow. -/
theorem range_orbitPoint_reverse :
    range (orbitPoint (fun t => φ (-t)) κ') = range (orbitPoint φ κ') := by
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨(-t, y), rfl⟩
  · rintro ⟨⟨t, y⟩, rfl⟩
    exact ⟨(-t, y), congrArg (fun s => φ s (κ' y)) (neg_neg t)⟩

omit [IsManifold (𝓡 4) ∞ X] in
/-- The orbit map of the reversed flow is a local diffeomorphism when that of the flow is. -/
theorem isLocalDiffeomorph_orbitPoint_reverse
    (hE : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint φ κ')) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitPoint (fun t => φ (-t)) κ') :=
  fun p => IsLocalDiffeomorphAt.comp (𝓡 4) X (Filling.isLocalDiffeomorph_flip p) (hE _)

end FurtherProofs.DInvariant.BordismPresentation.Signature

end
