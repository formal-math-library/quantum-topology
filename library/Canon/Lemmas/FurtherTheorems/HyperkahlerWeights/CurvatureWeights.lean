import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.Coordinates
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx

/-!
# The weight system of the curvature exists

The Levi-Civita connection of a hyper-Kähler metric is a connection of type `(1, 0)` whose lowered
curvature is symmetric, so the forms of the diagrams satisfy IHX up to exact forms. The manifold
need not be compact.

* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler.exists_isCurvatureWeightSystem`: this fact.
-/

open Bundle Manifold RozanskyWitten
open scoped Manifold ContDiff

namespace FurtherTheorems.HyperkahlerWeights

/-- The curvature of every hyper-Kähler metric has a weight system. -/
theorem IsHyperkahler.exists_isCurvatureWeightSystem {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coord m) X] [IsManifold 𝓘(ℂ, Coord m) ω X]
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m) fun x : X =>
      TangentSpace 𝓘(ℝ, Coord m) x}
    {J : X → Coord m →L[ℝ] Coord m}
    {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ} (h : IsHyperkahler g J σ) :
    ∃ W, IsCurvatureWeightSystem g σ W := by
  have hσ := h.isHolomorphicSymplecticForm.1
  have hΓ := (isChartMetric_metricInChart (g := g)).isConnectionOneZero
    (isComplexParallel_metricInChart h.isParallel_I)
  have hs : IsSymmetricSlot (slotOfForm (thetaForm σ (symbols (metricInChart g)))) :=
    fun x u p a => h.thetaForm_comp_perm x (fun _ => u) a p
  obtain ⟨W, hW⟩ := exists_linearMap_of_ihx hσ (h.isThetaRepresentative.isClosedSlot hσ) hs
    (orderedField_ihx hσ hΓ hs)
  refine ⟨W, fun k D => ?_⟩
  obtain ⟨c⟩ := nonempty_choices D
  obtain ⟨a, ha⟩ := exists_class_weightForm hσ h.isThetaRepresentative c
  refine ⟨_, a, ⟨_, h.isCurvatureForm, c, rfl⟩, ha, hW k D c a ?_⟩
  rwa [weightForm_eq_orderedField] at ha

end FurtherTheorems.HyperkahlerWeights
