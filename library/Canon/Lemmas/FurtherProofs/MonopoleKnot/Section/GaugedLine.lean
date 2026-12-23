/-
Gauge transforms of regular flow lines.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Transverse

/-!
# Gauge transforms of regular flow lines

## Main result

* `FurtherProofs.MonopoleKnot.IsRegularLine.gaugeField`
-/

open Set Manifold MonopoleFloer SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

/-- **Gauge transforms of regular flow lines** are regular. -/
theorem IsRegularLine.gaugeField (h : IsRegularLine he u q x y z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame he u q) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hx : IsSmoothField x)
    (hy : IsSmoothField y) (hz : IsSmoothFamily z) :
    IsRegularLine he u q (gaugeField he u g x) (gaugeField he u g y)
      fun t => gaugeField he u g (z t) := fun k hk ⟨R, hR⟩ => by
  obtain ⟨h', h1, h2⟩ := h _ (isSmoothFamily_turnField hn (inv_mem_gaugeGroup hg) hk)
    ⟨R, fun t ht => by
      rw [hR t ht]
      exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])⟩
  exact ⟨_, h1.turnField hn hu0 hg hx hy, funext fun t => by
    rw [pairFlow_turnField hn hu0 hg hq hz h1.1, h2, turnField_inv hu0 hg]⟩

end FurtherProofs.MonopoleKnot
