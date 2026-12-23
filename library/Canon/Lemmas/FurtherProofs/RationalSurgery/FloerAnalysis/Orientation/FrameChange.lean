/-
The change between two frames along one map, moved in time, acts on decaying sections.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Changing the frame of a representative

## Main definitions

* `FloerAnalysis.Orientation.IsLinearizedAt`: the linearised equation at one point.
-/

open scoped Manifold ContDiff Topology Pointwise
open Set Filter HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- At the point `p` the operator of `r` for the path `J` carries `ξ` to the derivative at the map
of the equation of `J`, in the chart there. -/
@[reducible] def IsLinearizedAt (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Prop :=
  r.frame p (r.operator J ξ p) =
    fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
      (show Fin d → ℂ from J p.1 (r.map p)
        (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
      fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p) (p.1, z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
        (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1))

/-- The second component in the trivialisation at `z` is the derivative of the chart at `z`. -/
theorem trivializationAt_snd_eq {z q : X} (hq : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (v : Fin d → ℂ) :
    (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
        (⟨q, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v := by
  rw [extChartAt_source] at hq
  have h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q := mdifferentiableAt_extChartAt hq
  rw [TangentBundle.trivializationAt_apply, h.mfderiv]
  rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Orientation
