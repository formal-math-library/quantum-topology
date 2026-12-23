/-
The laws of the action of the morphisms of marked surfaces on the powers of the ghost theory.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.FurtherNotions.Ghost.FrameLogarithm

/-!
# The action of morphisms on the powers of the ghost theory

The integers of morphisms and the logarithms of the changes of frame both compose with Wall's index,
so the actions of morphisms on a power of the ghost theory multiply.

## Main results

* `FarTopology.ConformalBlocks.ghostFactor_eq`: the action by a matrix of periods.
* `FarTopology.ConformalBlocks.ghostFactor_comp`: the actions multiply.
* `FarTopology.ConformalBlocks.ghostFactor_of_isotopyClass_eq`,
  `FarTopology.ConformalBlocks.ghostFactor_of_push_eq`: the action of the integer.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T U : MarkedSurface} {m : ℕ} (α : ℂ)

/-- **The action by a matrix of periods**: the logarithm of the change of frame is the frame
exponent. -/
theorem ghostFactor_eq {f : S.Morphism T} {c : PointedCurve T m} {Λ : ℂ}
    (h : letI := c.complexStructure.chartedSpace
      IsFrameExponent T.surface (Morphism.push f.isotopyClass S.lagrangian) T.lagrangian Λ) :
    ghostFactor α f c = Complex.exp (α * (Λ - Real.pi * Complex.I / 2 * f.weight)) := by
  rw [← (isFrameExponent_frameLogarithm c ⟨_, isCupLagrangian_push _ S.isIntegralLagrangian⟩
    ⟨_, T.isIntegralLagrangian⟩).unique h]
  rfl

/-- **The actions of morphisms multiply**: at the image of a curve under the second morphism. -/
theorem ghostFactor_comp (f : S.Morphism T) {g : T.Morphism U} {ψ : Morphism.MarkedDiffeo T U}
    (hψ : Quot.mk _ ψ = g.isotopyClass) {c : PointedCurve T m} {c' : PointedCurve U m}
    (h : PointedCurve.IsImage ψ c c') :
    ghostFactor α (g.comp f) c' = ghostFactor α f c * ghostFactor α g c' := by
  have hf := h.frameLogarithm_eq ⟨_, isCupLagrangian_push f.isotopyClass S.isIntegralLagrangian⟩
    ⟨_, T.isIntegralLagrangian⟩
  simp only [hψ, ← Morphism.push_compClass] at hf
  have key := (isFrameLogarithm_frameLogarithm c').2
    ⟨_, isCupLagrangian_push (Morphism.compClass g.isotopyClass f.isotopyClass)
      S.isIntegralLagrangian⟩ ⟨_, isCupLagrangian_push g.isotopyClass T.isIntegralLagrangian⟩
    ⟨_, U.isIntegralLagrangian⟩
  have hw : (g.comp f).weight = g.weight + f.weight - _ := rfl
  have hc : (g.comp f).isotopyClass = Morphism.compClass g.isotopyClass f.isotopyClass := rfl
  simp only [ghostFactor, hw, hc]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  linear_combination α * hf - α * key

/-- **The action of the integer**: morphisms of one class differ by the exponential of
`-π i α / 2` times the difference of their integers. -/
theorem ghostFactor_of_isotopyClass_eq {f g : S.Morphism T} (h : f.isotopyClass = g.isotopyClass)
    (c : PointedCurve T m) :
    ghostFactor α f c =
      Complex.exp (-(Real.pi * Complex.I * α) / 2 * ((f.weight - g.weight : ℤ) : ℂ)) *
        ghostFactor α g c := by
  simp only [ghostFactor, h]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **A morphism which keeps the Lagrangian subgroup** acts by its integer alone. -/
theorem ghostFactor_of_push_eq {f : S.Morphism T}
    (h : Morphism.push f.isotopyClass S.lagrangian = T.lagrangian) (c : PointedCurve T m) :
    ghostFactor α f c = Complex.exp (-(Real.pi * Complex.I * α * f.weight) / 2) := by
  simp only [ghostFactor, h, frameLogarithm_self]
  congr 1
  ring

/-- A morphism which keeps the Lagrangian subgroup, with the integer `0`, acts by `1`. -/
theorem ghostFactor_eq_one {f : S.Morphism T}
    (h : Morphism.push f.isotopyClass S.lagrangian = T.lagrangian) (hf : f.weight = 0)
    (c : PointedCurve T m) : ghostFactor α f c = 1 := by
  simp [ghostFactor_of_push_eq α h, hf]

/-- Without first cohomology a morphism acts by its integer alone. -/
theorem ghostFactor_of_subsingleton [Subsingleton (singularCohomologyB ℤ T.surface.carrier ℤ 1)]
    (f : S.Morphism T) (c : PointedCurve T m) :
    ghostFactor α f c = Complex.exp (-(Real.pi * Complex.I * α * f.weight) / 2) :=
  ghostFactor_of_push_eq α (Submodule.ext fun a => by simp [Subsingleton.elim a 0]) c

end FarTopology.ConformalBlocks

end
