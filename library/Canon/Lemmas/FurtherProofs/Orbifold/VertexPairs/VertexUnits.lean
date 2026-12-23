/-
Sections of norm one extend over balls round the vertices of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Surgery
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexChart

/-!
# Sections of norm one near a vertex

Sections of norm one of a twisted bundle of quaternion algebras over a collar round a vertex of a
three-orbifold extend over the vertex, after a change near the inner end of the collar.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart.extendsUnits`
-/

open scoped Manifold ContDiff Quaternion
open Metric Set

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T}
  {φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞}
  {R : ℝ}

/-- **Sections of norm one extend** from a collar round a vertex to the ball. -/
theorem IsVertexChart.extendsUnits (h : F.IsVertexChart φ R) {a r : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hrR : r ≤ R) {O : Set X} (hO : ∀ z ∈ ball 0 r, a < ‖z‖ → proj (φ z) ∈ O) :
    F.ExtendsUnits O ((fun z => proj (φ z)) '' ball 0 r) := fun u hu => by
  obtain ⟨s, has, hsr⟩ := exists_between har
  obtain ⟨v, hv, hvu⟩ := h.exists_extension ha has hsr hrR (f := u) fun z hz haz =>
    hu _ ⟨hO z hz haz, z, hz, rfl⟩
  have hsb : closedBall (0 : EuclideanSpace ℝ (Fin 3)) s ⊆ ball 0 r := closedBall_subset_ball hsr
  refine ⟨v, (fun z => proj (φ z)) '' closedBall 0 s, ?_, image_mono hsb, ?_, ?_, fun x hx =>
    hvu x fun h => hx.2 (image_mono ball_subset_closedBall h)⟩
  · exact ((isCompact_closedBall _ _).image_of_continuousOn (continuous_proj.comp_continuousOn
      (φ.contMDiffOn_toFun.continuousOn.mono
        (h.source_eq ▸ hsb.trans (ball_subset_ball hrR))))).isClosed
  · rintro _ ⟨⟨z, hz, rfl⟩, h1⟩
    exact hO z hz (has.trans (by simpa using fun h2 => h1 ⟨z, h2, rfl⟩))
  · rintro _ ⟨z, hz, rfl⟩
    exact hv z hz

end FurtherProofs.Orbifold.QuaternionBundle
