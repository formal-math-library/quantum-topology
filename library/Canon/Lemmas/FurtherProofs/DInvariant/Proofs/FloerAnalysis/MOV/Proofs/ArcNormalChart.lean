import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ArcNormalChart.HalfDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MOV.Proofs.NormalChartExists

/-!
# Normal charts of arcs

An arc of a knot in a collared side, straight at its two ends, has a normal chart over any
parametrised plane to whose shadow it is homotopic in the side off the knot.  In particular the
arc cut off by an embedded disc between the surface and the knot has one.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.MOV.exists_arcNormalChart`.
-/

noncomputable section

open Set Filter Function Metric Topology

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerAnalysis.MOV

open _root_.FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {A : Set M.carrier} {u : S × ℝ → M.carrier}

/-- The arc which an embedded disc between the surface and a straight knot cuts off has a normal
chart over the shadow of a parametrised plane, inside any open set about the disc. -/
theorem exists_arcNormalChart (hu : Bridge.IsSideBicollar A u)
    (L : Knot.Link (𝓡 3) M.carrier 1) {D : closedBall (0 : ℂ) 1 → M.carrier} (hD : IsEmbedding D)
    (hDA : range D ⊆ A) (hDs : ∀ x, D x ∈ frontier A ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDK : ∀ x, D x ∈ range (L 0) ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hst : ∀ p, u (p, 0) ∈ range (L 0) → IsStraightAt u (range (L 0)) p) {U : Set M.carrier}
    (hU : IsOpen U) (hDU : range D ⊆ U) :
    ∃ σ η ψ, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      FloerAnalysis.MOV.IsNormalChart u A σ η (D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤
          0}) ψ ∧ range ψ ⊆ U ∧
        ∀ x : closedBall (0 : ℂ) 1, ((x : ℂ) = -1 → u (σ !₂[-1, 0], 0) = D x) ∧
          ((x : ℂ) = 1 → u (σ !₂[1, 0], 0) = D x) := by
  obtain ⟨σ, η, α, G, hσ, hσi, hη, hα, hαi, hαd, hend, hαI, hG, hG0, hG1, hGm, hGa, him, hcor⟩ :=
    exists_arcHalfDisc hu hD hDA hDs hDK hst hU hDU
  obtain ⟨η', ψ, hN, hr⟩ := exists_normalChart (Manifold.Orientation.ofOther M.orientation) hu hσ hσi hη hα hαi
    (fun t _ => hαd t) hend hαI hG hG0 hG1
    (fun q hq => (hGm hq).2) hGa hU (fun q hq => (hGm hq).1)
  exact ⟨σ, η', ψ, hσ, hσi, him ▸ hN, hr, hcor⟩

end FurtherProofs.DInvariant.FloerAnalysis.MOV

end
