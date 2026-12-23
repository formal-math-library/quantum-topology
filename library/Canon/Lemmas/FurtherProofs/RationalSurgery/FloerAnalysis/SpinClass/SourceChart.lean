/-
Coordinates about a source in which a given trajectory is the positive axis.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.CapTurning
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates about a source

Near a standard zero of index zero the flow multiplies the coordinates by exponentials, so
points with positively proportional coordinates are on one trajectory.  The coordinates can be
turned so that a given trajectory is the positive axis of `ℝ × ℂ` and that a trivialisation of
the tangent bundle reads the linear field with positive determinant.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function EulerVect PoleDegree ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

namespace SpinClass

open _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

omit [T2Space M] in
/-- A trivialisation in the coordinates of a chart followed by a linear change. -/
def chartReading (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)
    (e : OpenPartialHomeomorph M R3) (ℓ : (ℝ × ℂ) ≃L[ℝ] R3) (Y : ℝ × ℂ) :
    (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.toContinuousLinearMap ((L (e.symm (ℓ Y))).comp
    ((show R3 →L[ℝ] TangentSpace (𝓡 3) (e.symm (ℓ Y)) from
      mfderiv (𝓡 3) (𝓡 3) e.symm (ℓ Y)).toLinearMap.comp ℓ.toLinearEquiv.toLinearMap))

/-- The rotation of a spinor has positive determinant. -/
theorem det_spinorRotation {s : ℂ × ℂ} (hs : s ≠ 0) :
    0 < LinearMap.det (spinorRotation s).toLinearMap := by
  have h : LinearMap.det (spinorRotation s).toLinearMap =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 3 := by
    have e := triple_map (spinorRotation s).toLinearMap (1, 0) (0, 1) (0, Complex.I)
    have e1 : triple ((1, 0) : ℝ × ℂ) (0, 1) (0, Complex.I) = 1 := by simp [triple]
    rw [e1, mul_one] at e
    rw [← e]
    simp [triple, spinorRotation_apply, Complex.normSq_apply, pow_succ]
    ring
  rw [h]
  exact pow_pos (normSq_add_pos hs) 3

variable {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The chart of a linear field is differentiable both ways. -/
theorem IsLinearIn.mDifferentiable {e : OpenPartialHomeomorph M R3} {ε : Fin 3 → ℝ}
    (he : IsLinearIn w e ε) : e.MDifferentiable (𝓡 3) (𝓡 3) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp)⟩

end SpinClass

end FurtherProofs.RationalSurgery.FloerAnalysis
