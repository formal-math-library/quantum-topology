import Canon.LieSuper.Metrized
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Superalgebra

/-!
# Lie superalgebras: two structures that agree

Over a field, `Canon.FiniteType.LieSuperalgebra K L` and `LieSuperalgebraB K L` hold the same data
on a vector space `L`, an even and an odd part and a bracket, with the same laws.

## Main results

* `official`: the bijection between the two types, which keeps the parts and the bracket.
* `isMetric_iff`: the same bilinear forms metrise a Lie superalgebra.
* `nonempty_equiv_iff`: two Lie superalgebras are isomorphic in one sense exactly when they are in
  the other.
-/

namespace Published3.Links.LieSuper

open Canon.FiniteType

variable {K L L' : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']

/-- A Lie superalgebra `Canon.FiniteType.LieSuperalgebra K L` is the same as a Lie superalgebra
`LieSuperalgebraB K L`. -/
def official : LieSuperalgebra K L ≃ LieSuperalgebraB K L where
  toFun g :=
    { part := g.part
      isCompl := g.isCompl
      bracket := g.bracket
      bracket_mem := fun _ _ x y hx hy => g.bracket_mem x hx y hy
      bracket_skew := fun _ _ x y hx hy => g.skew x hx y hy
      jacobi := fun _ _ _ x y z hx hy hz => g.jacobi x hx y hy z hz }
  invFun g :=
    { part := g.part
      isCompl := g.isCompl
      bracket := g.bracket
      bracket_mem := fun i j x hx y hy => g.bracket_mem i j x y hx hy
      skew := fun i j x hx y hy => g.bracket_skew i j x y hx hy
      jacobi := fun i j k x hx y hy z hz => g.jacobi i j k x y z hx hy hz }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem official_part (g : LieSuperalgebra K L) : (official g).part = g.part :=
  rfl

@[simp]
theorem official_bracket (g : LieSuperalgebra K L) : (official g).bracket = g.bracket :=
  rfl

/-- The bilinear forms that metrise a Lie superalgebra are the same in both definitions. -/
theorem isMetric_iff (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L) :
    g.IsMetric B ↔ (official g).IsMetrized B := by
  constructor
  · intro h
    exact ⟨h.nondegenerate, fun x hx y hy =>
      ⟨h.even zero_ne_one x hx y hy, h.even one_ne_zero y hy x hx⟩,
      fun i j x y hx hy => h.supersymm x hx y hy, fun x y z => h.invariant x z y⟩
  · intro h
    refine ⟨?_, fun i j x hx y hy => h.supersymmetric i j x y hx hy,
      fun x y z => h.invariant x z y, h.nondegenerate⟩
    intro i j hij x hx y hy
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (h.even x hx y hy).1
    · exact (h.even y hy x hx).2
    · exact absurd rfl hij

/-- An isomorphism `Canon.FiniteType.LieSuperalgebra.Equiv` of two Lie superalgebras exists exactly
when they are isomorphic in the sense of `LieSuperalgebraB.IsIsomorphic`. -/
theorem nonempty_equiv_iff (g : LieSuperalgebra K L) (g' : LieSuperalgebra K L') :
    Nonempty (g.Equiv g') ↔ (official g).IsIsomorphic (official g') :=
  ⟨fun ⟨e⟩ => ⟨e.toLinearEquiv, fun _ x hx => e.map_mem x hx, e.map_bracket⟩,
    fun ⟨e, h, h'⟩ => ⟨⟨e, fun i x hx => h i x hx, h'⟩⟩⟩

end Published3.Links.LieSuper
