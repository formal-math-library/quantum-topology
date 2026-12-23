/-
The closure of a knot exterior by an annulus caps the Seifert surface of a Seifert map.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.CappedFun
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Exterior
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Capping

/-!
# The capped Seifert surface of a Seifert map

The extension of a Seifert map of a knot of a closed oriented 3-manifold over the closure of the
exterior by an annulus is dual to the Seifert surface capped off.

## Main results

* `GaugeAnalysis.KnotClosure.isSeifertCapping_cappedFun`: the extension is dual to the surface capped
  off.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {oM : Manifold.Orientation (𝓡 3) M}

/-- **The extension of a Seifert map over the closure by an annulus is dual to the Seifert surface
capped off by the strip over a radius.** -/
theorem isSeifertCapping_cappedFun (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {F : Set M} {δ : ℝ} {θ : M → ℂ} (hF : Knot.IsSeifertSurface K F) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ) (hθn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hθF : ∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F)
    (hθd : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hθT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)) :
    (annulusClosure hT hY).IsSeifertCapping K Shell.val F (cappedFun T θ (collapse δ)) oM := by
  refine ⟨T, radius, ⟨Shell.range_val, hT⟩, ⟨⟨isKnotExterior_meridianSutures hT, hF⟩,
      meetsTubeInRadii_of_seifertMap hF hδ hδ1 hθF hθT⟩, ⟨isEmbedding_radius, fun s => ?_, ?_⟩,
    isRegularFibre_cappedFun hδ hδ1 hθ hθn hθF hθd hθT, ?_⟩
  · show ((1 : Circle), s) ∈ TopManifold.boundary 2 (Circle × unitInterval) ↔ _
    rw [TopManifold.boundary_circle_prod_unitInterval]
    exact Iff.rfl
  · exact ⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one,
      ⟨turnPoint 0 1, Prod.ext (turnPoint_turnPoint 0 1) rfl⟩,
      ⟨turnPoint 1 1, Prod.ext (turnPoint_turnPoint 1 1) rfl⟩⟩
  · show Sutured.SuturedManifold.TurnsPositively T Shell.val fun x : Shell T =>
      cappedFun T θ (collapse δ) (inclM x)
    rw [funext (cappedFun_inclM hθT)]
    exact turnsPositively_of_seifertMap Shell.val hδ hδ1 hθT

end GaugeAnalysis.KnotClosure

end
