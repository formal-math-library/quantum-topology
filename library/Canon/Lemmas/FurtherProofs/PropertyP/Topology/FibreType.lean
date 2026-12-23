/-
A connected regular fibre of a map to the circle is a closed surface.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# The type of a fibre

A regular fibre of a map of a closed oriented three-manifold to the circle has a collar, so it is
orientable; if it is connected it has a genus.

## Main results

* `InstantonKnot.exists_isOfType_fibre`: a connected regular fibre is a closed surface.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP (IsCircleMap)

/-- A connected regular fibre of a map of a closed oriented three-manifold to the circle is a closed
surface of some genus. -/
theorem exists_isOfType_fibre {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (o : Manifold.Orientation (𝓡 3) N) {E : N → ℂ} (hE : IsCircleMap E)
    (hd : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsConnected {x | E x = 1}) :
    ∃ n, Surface.IsOfType {x | E x = 1} n 0 0 := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    PropertyP.exists_isCollar hE.contMDiff hE.norm_eq_one hd hc
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  obtain ⟨n, hS⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent
    { carrier := S, orientation := o' } (Classical.arbitrary S)
  exact ⟨n, hS.of_homeomorph (((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ _)).trans (Homeomorph.Set.univ S)).trans e)⟩

end FurtherProofs.InstantonKnot
