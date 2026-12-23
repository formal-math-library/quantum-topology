/-
Paired curves on a surface with one boundary circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.PairedCurves.Proofs.CutModel

/-!
# Paired loops on a bordered surface

A smooth oriented surface of genus `g` with one boundary circle is the standard surface less a cap,
so the standard paired curves give `2 g` paired curves off its boundary.

## Main results

* `Surface.exists_pairedLoops`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Surface

open _root_.Surface

/-- A smooth oriented surface of genus `g` with one boundary circle has paired curves off the
boundary. -/
theorem exists_pairedLoops {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : IsOfType S g 1 0) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, S), IsPairedCurves (𝓡∂ 2) c ∧
      ∀ i z, c i z ∉ (𝓡∂ 2).boundary S := by
  obtain ⟨j, hj, hje, hjd, hrange, hbd⟩ := exists_embedding_standardCut o hS
  obtain ⟨c, hc, hoff, -⟩ := exists_lift_standardPairs hj hje hjd hrange hbd
  exact ⟨c, hc, hoff⟩

end FurtherProofs.RationalSurgery.Surface

end
