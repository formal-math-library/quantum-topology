/-
Metrics which are carried to the pieces of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Relative

/-!
# Metrics which are carried to pieces

An orbifold is cut along a neck of another metric `G`.  A metric on this orbifold, which is the
given one on the neck, gives a metric on each piece.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_stretch_source`
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- **Metrics are carried to a piece** of an orbifold with the metric `G`, if they are the given one
off a closed part of the piece. -/
theorem MetricFrame.IsIdentification.exists_stretch_source {G : T.Stretch}
    (h : T'.IsIdentification (T.stretch G) j) (G₁ : T.Stretch) {C : Set X'} (hC : IsClosed C)
    (hCj : C ⊆ j.source) (hG₁ : ∀ x ∈ j.source, x ∉ C → G₁.toFun (j x) = 1) :
    ∃ G' : T'.Stretch, (∀ x ∈ j.source, G'.toFun x = G₁.toFun (j x)) ∧ ∀ x ∉ C, G'.toFun x = 1 := by
  have h1 (x : X) : (G.relative (G₁ * G)).toFun x = G₁.toFun x := by
    show (G₁ * G).toFun x * (G.toFun x)⁻¹ = _
    rw [Stretch.mul_toFun, Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos x).ne'.isUnit]
  obtain ⟨G', h2, h3⟩ := h.symm.exists_stretch (G.relative (G₁ * G)) hC hCj fun y hy hyC => by
    rw [h1, ← j.right_inv hy]
    exact hG₁ _ (j.map_target hy) hyC
  refine ⟨G', fun x hx => ?_, h3⟩
  rw [← h1, ← h2 _ (j.map_source hx)]
  exact congrArg G'.toFun (j.left_inv hx).symm

end FurtherProofs.Orbifold
