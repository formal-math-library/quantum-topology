/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.Satake.Cohomology

/-!
# The action of a class on the levels by cup product

Classes on the levels that commute with the pushforwards from one level to the next act on the
cohomology functor of the Satake category by cup product. For the determinant classes this is
`MatrixRealisation.cohomologyCupMap`.

## Main definitions

* `MatrixRealisation.classCupMap`: the action of a family of classes by cup product.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {a : ℕ}
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) a}

/-- The action of the classes `c n` on the cohomology functor, by cup product at every level. -/
def classCupMap (hc : ρ.CommutesWithCup γ c) : ρ.cohomology P γ ⟶ ρ.cohomology P γ :=
  Functor.whiskerLeft (ρ.IsSatakeSystem P).ι
    (StableSystemCat.descendMap (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (c n)) hc)

theorem cohomologyCupMap_eq {j : Fin ρ.count}
    (hc : ρ.CommutesWithCup γ fun n => ρ.determinantClass j n) :
    ρ.cohomologyCupMap P hc = ρ.classCupMap P hc :=
  rfl

end LanglandsStatement.MatrixRealisation

end
