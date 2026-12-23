/-
Extensions of a smooth path of pointed curves near a time, and the locality of covariant
constancy.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.LocalExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections
import Canon.Lemmas.FurtherProofs.LevelVacua.Vacua
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Extensions of a path near a time

Near a time a smooth path of pointed curves extends by fixed further points off its points, with
coordinates there normalised for given directions.  A change of time which is the identity near
that time makes the extension a path on the whole line, and motions and covariant constancy at
the time depend on the path near it alone.

## Main results

* `LevelVacua.IsHorizontal.hasDerivAt_of_eventuallyEq`: so is covariant
  constancy.
-/

noncomputable section

open BordismB CFT Set Filter Manifold Function FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

namespace LevelVacua

variable {S : MarkedSurface} {m : ℕ}

/-- **Covariant constancy at a time depends on the path near it alone.** -/
theorem IsHorizontal.hasDerivAt_of_eventuallyEq {D : LevelData} {l : S.points → D.Label}
    {Φ : PointedCurve S m → Module.Dual ℂ (StateSpace D l m)} {c c' : ℝ → PointedCurve S m} {t₀ : ℝ}
    (h : IsHorizontal D c' l fun t => Φ (c' t)) (he : c' =ᶠ[𝓝 t₀] c)
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ σ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t₀ V ℓ) (hσ : IsNormalisedConnectionAt (c t₀) σ)
    (u : StateSpace D l m) :
    HasDerivAt (fun t => Φ (c t) u) (Φ (c t₀) (connectionOperator D l ℓ σ u)) t₀ := by
  have hd := h t₀ V ℓ σ (hV.congr_of_eventuallyEq he) (he.eq_of_nhds ▸ hσ) u
  simp only [he.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq (he.symm.mono fun t ht => congrArg (fun a => Φ a u) ht)

end LevelVacua

end
