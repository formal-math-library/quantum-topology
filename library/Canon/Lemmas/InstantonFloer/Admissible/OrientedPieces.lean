/-
Oriented parametrisations of the parts of an open set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Oriented pieces of an open set

The parts of an open set of `ℝᵏ` are parametrised, and the partial derivatives have a sign at each
point.  They serve the tests of integrals through parametrised pieces.

## Main definition

* `InstantonFloer.IsOrientedPiece`: an oriented piece of an open set.
-/

open Set

noncomputable section

namespace InstantonFloer

variable {k : ℕ} {U V : Set (EuclideanSpace ℝ (Fin k))}

/-- The map `φ` on the open set `V` parametrises a part of the open set `U` of `ℝᵏ`; its partial
derivatives `v` are a basis, and `σ` is the sign of their determinant. -/
def IsOrientedPiece (U V : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k) → Fin k → EuclideanSpace ℝ (Fin k))
    (σ : EuclideanSpace ℝ (Fin k) → ℤ) : Prop :=
  IsOpen V ∧ InjOn φ V ∧ MapsTo φ V U ∧ ContDiffOn ℝ 1 φ V ∧
    ∀ s ∈ V, (∀ j, v s j = fderiv ℝ φ s (EuclideanSpace.single j 1)) ∧
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det (v s) ≠ 0 ∧
      σ s = SignType.sign ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det (v s))

/-- The determinant of the standard basis. -/
theorem det_single : (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det
    (fun j => EuclideanSpace.single j (1 : ℝ)) = 1 := by
  have h : (fun j : Fin k => EuclideanSpace.single j (1 : ℝ)) =
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis := funext fun j => by simp
  rw [h, Module.Basis.det_self]

/-- A part of an open set with the identity is an oriented piece. -/
theorem isOrientedPiece_id (hV : IsOpen V) (h : V ⊆ U) :
    IsOrientedPiece U V id (fun _ j => EuclideanSpace.single j 1) 1 := by
  refine ⟨hV, injOn_id V, h, contDiff_id.contDiffOn, fun s _ => ⟨fun j => by simp, ?_⟩⟩
  rw [det_single]
  simp

end InstantonFloer
