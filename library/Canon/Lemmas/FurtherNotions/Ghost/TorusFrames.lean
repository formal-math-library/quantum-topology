/-
The action of the identity of a torus between two Lagrangian subgroups on the powers of the ghost
theory.
-/
import Canon.Lemmas.Bordism.MarkedTorusIdentity
import Canon.Lemmas.FurtherNotions.Ghost.GhostFactor

/-!
# The identity of the torus between two Lagrangian subgroups

The identity of the torus, as a morphism between two Lagrangian subgroups, acts on the powers of the
ghost theory by the frame exponent of the two subgroups.

## Main results

* `FarTopology.ConformalBlocks.ghostFactor_torusIdentity`
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Manifold.FlatTorus

noncomputable section

namespace FarTopology.ConformalBlocks

variable {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
  (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') (s : ℤ)

/-- **The action of the identity of the torus**: a frame exponent `Λ` of the two subgroups at a curve
gives `exp (α Λ) exp (-π i α s / 2)`. -/
theorem ghostFactor_torusIdentity (α : ℂ) {m : ℕ}
    (c : PointedCurve (markedTorus ∅ single_zero_one_ne_zero hL') m) {Λ : ℂ}
    (h : @IsFrameExponent flatTorus c.complexStructure.chartedSpace L L' Λ) :
    ghostFactor α (torusIdentity hL hL' s) c =
      Complex.exp (α * Λ) * Complex.exp (-(Real.pi * Complex.I * α * s) / 2) := by
  rw [ghostFactor_eq α (Λ := Λ) ?_, ← Complex.exp_add]
  · congr 1
    simp only [torusIdentity]
    ring
  · exact (congrArg (fun M => @IsFrameExponent flatTorus c.complexStructure.chartedSpace M L' Λ)
      (push_torusIdentity hL hL' s)).mpr h

end FarTopology.ConformalBlocks

end
