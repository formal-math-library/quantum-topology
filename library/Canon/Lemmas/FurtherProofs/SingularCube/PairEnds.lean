/-
The ends of the orbifold of a pair of vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularCube.FamilySlices
import Canon.Lemmas.FurtherProofs.SingularCube.LastTimes
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice

/-!
# The ends of the orbifold of a pair of vertices

Before the first piece of the cobordism between two vertices, and after the last one, the frames of
the singular connections are those of the vertices.

## Main results

* `FurtherProofs.SingularCube.isReadAt_inl`, `FurtherProofs.SingularCube.isReadAt_inr`: the
  frames on the ends.
-/

open Manifold Set SingularInstanton
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {τ : P.Crossing → ℝ} {A : PairPath} {R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {W : F.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum}
  (hF : IsCobordism (pairSlices X h τ) (pairMetrics X h τ) A R F
    fun q : ConeManifold D => (q.1, toQuaternion q.2))
include hF

/-- **The frames on the first end** are those of the vertex `v`. -/
theorem isReadAt_inl (hW : ∀ p : ℝ × K₁.Space, p.1 < 0 →
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) ((W.endAt (.inl 0)).map p) =
        (p.1 + -lastTime (differing v u) (-τ), S₁.point p.2)) :
    QuaternionBundle.Ends.IsReadAt W (.inl 0) (pairSlices X h τ) R
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (X.ball v).arcLink.complement S₁.matrix
        S₁.point (-lastTime (differing v u) (-τ)) := by
  have h1 (t : ℝ) (ht : 0 < -1 * t) {i} (hi : i ∈ differing v u) :
      t + -lastTime (differing v u) (-τ) ≤ τ i := by
    linarith [le_lastTime (τ := -τ) hi, show (-τ) i = -τ i from rfl]
  refine hF.isReadAt S₁.isCarriedFrom.isSphere (fun p hp => hW p ?_) fun t ht => ?_
  · have h2 : 0 < -1 * p.1 := hp
    linarith
  · rw [pairSlices, sliceComplement_moved X h fun i hi => .inl (h1 t ht hi),
      sliceVertex_of_le fun i hi => h1 t ht hi]

/-- **The frames on the last end** are those of the vertex `u`. -/
theorem isReadAt_inr (hW : ∀ p : ℝ × K₀.Space, 0 < p.1 →
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) ((W.endAt (.inr 0)).map p) =
        (p.1 + (lastTime (differing v u) τ + 1), S₀.point p.2)) :
    QuaternionBundle.Ends.IsReadAt W (.inr 0) (pairSlices X h τ) R
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (X.ball u).arcLink.complement S₀.matrix
        S₀.point (lastTime (differing v u) τ + 1) := by
  have h1 (t : ℝ) (ht : 0 < 1 * t) {i} (hi : i ∈ differing v u) :
      τ i + 1 < t + (lastTime (differing v u) τ + 1) := by
    linarith [le_lastTime (τ := τ) hi]
  refine hF.isReadAt S₀.isCarriedFrom.isSphere (fun p hp => hW p ?_) fun t ht => ?_
  · have h2 : 0 < 1 * p.1 := hp
    linarith
  · rw [pairSlices, sliceComplement_moved X h fun i hi => .inr (h1 t ht hi).le,
      sliceVertex_of_lt fun i hi => (lt_add_one _).trans (h1 t ht hi)]

end FurtherProofs.SingularCube
