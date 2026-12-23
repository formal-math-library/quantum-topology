/-
The flat connection `diag (i θ / 2, -i θ / 2) dt` on the circle is not gauge equivalent to the
trivial connection.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleRotation
import Canon.Lemmas.Gauge.ReidemeisterTorsion.GaugeInvariance
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Gauge.SU2

/-!
# The connection with holonomy on the circle is not trivial

A gauge transformation conjugates the parallel sections of the adjoint bundle, so it carries a
system of frames to a system of frames with the same transition matrices.  The trivial
connection has constant frames, with identity transition matrices, and the connection
`Gauge.circleRotationConnection θ` has none when `cos θ ≠ 1`.

* `Gauge.not_gaugeEquivalent_trivial_circleRotationConnection`,
  `Gauge.not_gaugeEquivalent_circleRotationConnection_trivial`: the two connections are not gauge
  equivalent, either way round.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

/-- On the circle triangulated by the boundary of a triangle the trivial `SU(2)`-connection has a
system of frames with identity transition matrices: the constant frames. -/
theorem isFrameSystem_trivial_circleTriangulation_one :
    IsFrameSystem (Connection.trivial (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (traceForm 2) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => rotatedFrame 1 j)
      (fun _ _ => 1) := by
  have hF := isFrameSystem_trivial (I := 𝓡 1) (M := FlatTorus 1) circleTriangulation
    (fun _ => 1) (fun _ => by simp)
  have h1 : (fun _ _ : Finset (Fin circleTriangulation.numVertices) =>
      ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1)) = fun _ _ => 1 := by
    funext _ _
    simp
  rw [h1] at hF
  exact hF

/-- **The connection with holonomy is not trivial.**  When `cos θ ≠ 1`, no gauge transformation
carries the trivial connection on the circle to the connection `diag (i θ / 2, -i θ / 2) dt`:
conjugation by it would turn the constant frames of the trivial connection into a system of
frames with identity transition matrices. -/
theorem not_gaugeEquivalent_trivial_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    ¬ GaugeEquivalent (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (circleRotationConnection θ) := by
  rintro ⟨g, hg⟩
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ Ring.inverse a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha
  exact not_isFrameSystem_circleRotationConnection_one hθ _
    ((g.conjugates hG hg).isFrameSystem (g.conjugates_symm hG hg)
      (fun x X _ Y _ => traceForm_conj (Ring.mul_inverse_cancel _ (hG _ (g.mem' x)).1) X Y)
      isFrameSystem_trivial_circleTriangulation_one)

/-- When `cos θ ≠ 1`, no gauge transformation carries the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle to the trivial connection. -/
theorem not_gaugeEquivalent_circleRotationConnection_trivial {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    ¬ GaugeEquivalent (circleRotationConnection θ) (Connection.trivial (𝓡 1) (FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  rintro ⟨g, hg⟩
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ Ring.inverse a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun a ha => isUnit_and_inverse_mem_specialUnitaryGroup ha
  exact not_isFrameSystem_circleRotationConnection_one hθ _
    ((g.conjugates_symm hG hg).isFrameSystem (g.conjugates hG hg)
      (fun x X _ Y _ => traceForm_conj (Ring.inverse_mul_cancel _ (hG _ (g.mem' x)).1) X Y)
      isFrameSystem_trivial_circleTriangulation_one)

end Gauge
