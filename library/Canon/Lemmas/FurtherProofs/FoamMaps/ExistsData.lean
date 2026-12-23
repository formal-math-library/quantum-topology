/-
Auxiliary choices on the cobordism of a foam exist.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamMetric
import Canon.Lemmas.FurtherProofs.FoamMaps.BallPath
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism

/-!
# Choices on the cobordism of a foam

Between any data at the ends of a foam there are a path of balls and a Riemannian bifold on the
completed cobordism.

## Main result

* `FurtherProofs.FoamMaps.exists_foamCobordism`
-/

open scoped Manifold ContDiff
open Set InstantonWeb FoamBifolds GaugeAnalysis.WebProductCylinder

noncomputable section

namespace FurtherProofs.FoamMaps

/-- **Auxiliary choices on the cobordism of a foam exist.** -/
theorem exists_foamCobordism {K₀ K₁ : Web} (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁) :
    ∃ (ρ : ℝ → ℝ) (X : CylinderCobordism a.data.metric a.data.perturbation b.data.metric
        b.data.perturbation (foamSharpSet F ρ) (markedTube ρ) (hopfBand ρ)),
      IsBallPath F a.radius b.radius ρ ∧ (∀ i, Convex ℝ (X.atlas.domain i)) ∧
        (∀ p ∈ foamSharpSet F ρ, X.atlas.IsConicalAt p) ∧
          ∀ q ∈ F.tetrahedralPoints, X.metric.IsTetrahedralAt F q := by
  obtain ⟨ρ, hρ, hc⟩ := exists_isBallPath F a.ball.2 b.ball.2
  obtain ⟨A, g, hA, hAc, ⟨e₀⟩, ⟨e₁⟩, hg⟩ := exists_isTetrahedralAt hρ hc a.orientedData.2.2
    b.orientedData.2.2 a.orientedData.2.1 b.orientedData.2.1 a.data.convex_domain
      b.data.convex_domain a.data.metric b.data.metric
  refine ⟨ρ,
    { atlas := A
      isOriented := hA
      convex_domain := hAc
      metric := g
      left := e₀
      right := e₁
      marking_left := fun t ht => ?_
      marking_right := fun t ht => ?_
      leftCollar := 1
      rightCollar := 1
      collar_pos := ⟨one_pos, one_pos⟩
      leftPerturbation := endPerturbation _ _ _
      rightPerturbation := endPerturbation _ _ _ }, hρ, hAc, hg⟩
  · rw [show a.radius = ρ t from (hρ.2.2.1 t ht.le).symm]
    exact ⟨rfl, rfl⟩
  · rw [show b.radius = ρ t from (hρ.2.2.2.1 t ht.le).symm]
    exact ⟨rfl, rfl⟩

end FurtherProofs.FoamMaps
