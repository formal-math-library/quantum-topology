/-
The logarithms of the changes of the preferred frames by matrices of periods.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor.GhostFactor

/-!
# Logarithms of the changes of frame

The logarithm of the change of frame between two Lagrangian subgroups is their frame exponent, which
is read off a matrix of periods.  So diffeomorphisms carry the logarithms.

## Main results

* `FarTopology.ConformalBlocks.isFrameExponent_frameLogarithm`: the values.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.frameLogarithm_eq`: diffeomorphisms carry the
  logarithms.
-/

open AlgebraicTopology BordismB FurtherNotions

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

/-- The logarithms of the changes of frame of a pointed curve have their defining properties. -/
theorem isFrameLogarithm_frameLogarithm (c : PointedCurve S m) :
    IsFrameLogarithm c (frameLogarithm c) :=
  (existsUnique_isFrameLogarithm c).choose_spec.1

/-- A function with these properties gives the logarithms of the changes of frame. -/
theorem IsFrameLogarithm.eq_frameLogarithm {c : PointedCurve S m}
    {Λ : LagrangianSubgroup S → LagrangianSubgroup S → ℂ} (h : IsFrameLogarithm c Λ) :
    Λ = frameLogarithm c :=
  (existsUnique_isFrameLogarithm c).choose_spec.2 Λ h

/-- **The logarithms of the changes of frame are the frame exponents.** -/
theorem isFrameExponent_frameLogarithm (c : PointedCurve S m) (A B : LagrangianSubgroup S) :
    letI := c.complexStructure.chartedSpace
    IsFrameExponent S.surface A.1 B.1 (frameLogarithm c A B) := by
  obtain ⟨x, hx⟩ := Ghost.exists_exponents c.complexStructure
  rw [← (isFrameLogarithm_of_isFrameExponent c hx).eq_frameLogarithm]
  exact hx A B

/-- The frame of a subgroup differs from itself by the logarithm zero. -/
theorem frameLogarithm_self (c : PointedCurve S m) (A : LagrangianSubgroup S) :
    frameLogarithm c A A = 0 := by
  have h := (isFrameLogarithm_frameLogarithm c).2 A A A
  rw [MarkedSurface.wallIndex_self_left, Int.cast_zero, mul_zero, add_zero] at h
  exact add_eq_left.1 h

/-- **Diffeomorphisms of marked surfaces carry the logarithms** on a curve to those on its image. -/
theorem PointedCurve.IsImage.frameLogarithm_eq {T : MarkedSurface}
    {φ : MarkedSurface.Morphism.MarkedDiffeo S T} {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') (A B : LagrangianSubgroup S) :
    frameLogarithm c' ⟨_, isCupLagrangian_push (Quot.mk _ φ) A.2⟩
      ⟨_, isCupLagrangian_push (Quot.mk _ φ) B.2⟩ = frameLogarithm c A B :=
  (isFrameExponent_frameLogarithm c' _ _).unique
    (h.isFrameExponent (isFrameExponent_frameLogarithm c A B))

end FarTopology.ConformalBlocks

end
