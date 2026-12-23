/-
Lemmas of `FingerRegions`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# The small triangles along a short shift

The lemmas of `FloerApplications.Signs.Finger.Proofs.FingerRegions`
that the proofs of the Floer groups use.

## Main results

* `FarFloer.Signs.HasWaveRegion'`
-/

open Set Filter Topology Function Complex HeegaardFloer Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.HS

open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The points `x` and `y` of the strand `a k` and of the waves `v` and `v'` in the band `i` are
the first two vertices of a triangular region at the top of the waves, which keeps the margin `ε`
from the angle opposite to the top. -/
def HasWaveRegion' (G : Fin d → ℝ × ℝ → S) (a : Fin d → Circle → S) (ε : ℝ) (v v' : ℝ × ℝ)
    (k i : Fin d) (x y : S) : Prop :=
  ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
    IsTranslateRegion (circleSet a) (a k) (bandCurve G v i) (bandCurve G v' i) K E Φ Ψ φ ∧
    K ⊆ G i '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' i)} ∧
    Ψ (-I) = x ∧ Ψ I = y ∧ Ψ (-1) = topPoint G v v' i

end FarFloer.Signs

end
