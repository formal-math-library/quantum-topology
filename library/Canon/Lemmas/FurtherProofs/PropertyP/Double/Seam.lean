/-
The angle of a double from a point of the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Fibres of the double

The fibres of the map of a double to the circle, as fibres over `1`.

## Main definitions

* `FurtherProofs.PropertyP.IsFold.seam`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.IsFold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {r : ℝ} (H : IsFold 3 E r)

/-- The angle of a double from the point `exp (i τ)`. -/
def seam (τ : ℝ) (y : H.Double) : ℂ := Complex.exp (-τ * Complex.I) * H.angle y

theorem isCircleMap_seam [IsManifold (𝓡 3) ∞ N] (τ : ℝ) : IsCircleMap (H.seam τ) := by
  have h := (IsCircleMap.exp (f := fun _ : H.Double => -τ) contMDiff_const).mul
    ⟨H.contMDiff_angle, H.norm_angle⟩
  rwa [Complex.ofReal_neg] at h

end FurtherProofs.PropertyP.IsFold
