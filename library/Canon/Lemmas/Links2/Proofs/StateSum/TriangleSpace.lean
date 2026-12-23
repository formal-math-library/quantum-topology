import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron
import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.Algebra.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# The state spaces of the two oriented triangles

In a finite semisimple spherical category the state space of a positive triangle with labels `a`,
`b`, `c` is the space of morphisms `b ⟶ a ⊗ c`, and the state space of the negative triangle is
its dual: these are the spaces `triangleStateSpace`.  The morphisms `a ⊗ c ⟶ b`, which form
`Canon.StateSum.dualTriangleSpace`, are this dual space: a morphism sends a state of the positive
triangle to the trace of the composite.

## Main results

* `Published2.Links.StateSum.dualTriangleSpaceEquiv`: the linear isomorphism.
* `Published2.Links.StateSum.dualTriangleSpaceEquiv_apply`: it is given by the trace.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published2.Links.StateSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [Canon.PivotalCategory C] [Canon.IsFiniteSemisimpleSpherical k C]

/-- The state spaces of the positive triangles of a finite semisimple spherical category: the
morphisms `b ⟶ a ⊗ c`, brought to the universe of the field. -/
noncomputable def stateSpaces (a b c : C) : ModuleCat.{w} k :=
  haveI := Module.Finite.small.{w} k (b ⟶ a ⊗ c)
  ModuleCat.of k (Shrink.{w} (b ⟶ a ⊗ c))

/-- The states of a positive triangle are the morphisms `b ⟶ a ⊗ c`. -/
noncomputable def triangleSpaceEquiv (a b c : C) :
    Canon.StateSum.triangleSpace a b c ≃ₗ[k] triangleStateSpace (stateSpaces k) 1 a b c :=
  haveI := Module.Finite.small.{w} k (b ⟶ a ⊗ c)
  (Shrink.linearEquiv k (b ⟶ a ⊗ c)).symm

/-- The states of a negative triangle, the linear forms on the states of the positive one, are the
morphisms `a ⊗ c ⟶ b`. -/
noncomputable def dualTriangleSpaceEquiv (a b c : C) :
    Canon.StateSum.dualTriangleSpace a b c ≃ₗ[k] triangleStateSpace (stateSpaces k) (-1) a b c :=
  (LinearEquiv.ofBijective _ (Canon.StateSum.homTracePairing_flip_bijective k b (a ⊗ c))).trans
    (triangleSpaceEquiv k a b c).symm.dualMap

/-- As a linear form on the states of the positive triangle, a morphism `y : a ⊗ c ⟶ b` sends the
state `x : b ⟶ a ⊗ c` to the trace of `x ≫ y`. -/
theorem dualTriangleSpaceEquiv_apply {a b c : C} (y : Canon.StateSum.dualTriangleSpace a b c)
    (x : Canon.StateSum.triangleSpace a b c) :
    (show Module.Dual k (triangleStateSpace (stateSpaces k) 1 a b c) from
        dualTriangleSpaceEquiv k a b c y) (triangleSpaceEquiv k a b c x) =
      Canon.endScalar k (Canon.catTrace (x ≫ y)) :=
  congrArg (fun z => Canon.StateSum.homTracePairing k b (a ⊗ c) z y)
    ((triangleSpaceEquiv k a b c).symm_apply_apply x)

end Published2.Links.StateSum
