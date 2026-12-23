/-
Borders of monopole trajectories which are given by conditions on the variations of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveBorder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Spread

/-!
# Borders given by conditions

Conditions on the variations of pairs at one time make the linearised monopole equations along a
flow line an isomorphism.  Then they orient the trajectory of the blow-up above the flow line.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsGivenAt`: the borders of the trajectory which are
  positive where the conditions are.
-/

open Set Filter UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable (D : SliceDatum)

/-- The conditions `Λ` on the variations at the time `t₀` orient the border `b` of the trajectory
above the flow line `z`: the operator `S` consists of the linearised equation of pairs and these
conditions, and `b` is positive on solutions on which `Λ` is positive. -/
structure IsGivenAt {k : ℕ} (z : ℝ → MonopoleFloer.Field D.Slice) (t₀ : ℝ)
    (Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ)
    (S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      MeasureTheory.Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ))
    (b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)) : Prop where
  corner_eq : corner S = D.operator (D.pathEquiv (0, z))
  snd_eq (J) : (S (J, 0)).2 = Λ (D.pairs.slicePath (D.pairJets J) t₀)
  isInvertible : S.IsInvertible
  isFraming : b.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation
    (fun t => blowUp D.frame (z t)) fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice)
      (evalForms D.Slice)
  m_eq : b.m = 0
  exists_isPositiveOn : ∃ w : Fin k → ExtendedPath D.Slice, IsPositiveOn b w ∧
    (∀ j, w j ∈ weightedPaths D.Slice ∧ pathOperator D.isLocalFrameOn D.field D.perturbation
      (fun t => blowUp D.frame (z t)) (fun _ => 0) (w j) = 0) ∧
    ∃ v : Fin k → FrameFields D.isLocalFrameOn SpinorPair,
      (∀ j, extendedSection (spread D.frame (blowUp D.frame (z t₀)) (w j t₀)) = ⇑(v j)) ∧
        0 < (Matrix.of fun i j =>
          Λ (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i).det

end FurtherProofs.MonopoleKnot.SliceDatum
