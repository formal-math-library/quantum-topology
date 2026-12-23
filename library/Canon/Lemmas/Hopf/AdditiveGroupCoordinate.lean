/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The coordinate ring of the additive group

The polynomial ring `k[X]` with `X` primitive, `Δ X = X ⊗ 1 + 1 ⊗ X`, `ε X = 0`, `S X = -X`:
the Hopf algebra of the additive group `𝔾_a` over a commutative ring `k`.  The structure is a
definition, not a global instance: a file that uses it declares
`HopfPoint.AdditiveGroup.bialgebra` and `HopfPoint.AdditiveGroup.hopfAlgebra` local instances.

* `HopfPoint.AdditiveGroup.comul_X`, `HopfPoint.AdditiveGroup.counit_X`: the structure maps on
  the coordinate.
* `HopfPoint.AdditiveGroup.isCocomm`: the additive group is commutative.
-/

open Polynomial TensorProduct

noncomputable section

namespace HopfPoint

namespace AdditiveGroup

variable (k : Type) [CommRing k]

/-- The comultiplication `X ↦ X ⊗ 1 + 1 ⊗ X` of `k[X]`, as an algebra map. -/
def comulAlgHom : k[X] →ₐ[k] k[X] ⊗[k] k[X] := aeval (X ⊗ₜ 1 + 1 ⊗ₜ X)

/-- The counit `X ↦ 0` of `k[X]`, as an algebra map. -/
def counitAlgHom : k[X] →ₐ[k] k := aeval 0

/-- The antipode `X ↦ -X` of `k[X]`, as an algebra map. -/
def antipodeAlgHom : k[X] →ₐ[k] k[X] := aeval (-X)

/-- The bialgebra `k[X]` of the additive group: the coordinate `X` is primitive. -/
@[instance_reducible]
def bialgebra : Bialgebra k k[X] :=
  Bialgebra.ofAlgHom (comulAlgHom k) (counitAlgHom k)
    (by
      apply Polynomial.algHom_ext
      simp [comulAlgHom, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (by
      apply Polynomial.algHom_ext
      simp [comulAlgHom, counitAlgHom])
    (by
      apply Polynomial.algHom_ext
      simp [comulAlgHom, counitAlgHom])

attribute [local instance] bialgebra

/-- The coordinate of the additive group is primitive: `Δ X = X ⊗ 1 + 1 ⊗ X`. -/
theorem comul_X : Coalgebra.comul (R := k) (X : k[X]) = X ⊗ₜ[k] 1 + 1 ⊗ₜ X := by
  change comulAlgHom k X = _
  simp [comulAlgHom]

/-- The coordinate of the additive group vanishes at the unit: `ε X = 0`. -/
theorem counit_X : Coalgebra.counit (R := k) (X : k[X]) = 0 := by
  change counitAlgHom k X = _
  simp [counitAlgHom]

/-- The Hopf algebra `k[X]` of the additive group, with antipode `X ↦ -X`. -/
@[instance_reducible]
def hopfAlgebra : HopfAlgebra k k[X] :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom k)
    (by
      apply Polynomial.algHom_ext
      simp [antipodeAlgHom, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_X, counit_X])
    (by
      apply Polynomial.algHom_ext
      simp [antipodeAlgHom, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_X, counit_X])

/-- The additive group is commutative: its Hopf algebra is cocommutative. -/
theorem isCocomm : Coalgebra.IsCocomm k k[X] where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm k k[X] k[X]).toAlgHom.comp (comulAlgHom k) =
        comulAlgHom k := by
      apply Polynomial.algHom_ext
      simp [comulAlgHom, add_comm]
    exact congrArg AlgHom.toLinearMap h

end AdditiveGroup

end HopfPoint
