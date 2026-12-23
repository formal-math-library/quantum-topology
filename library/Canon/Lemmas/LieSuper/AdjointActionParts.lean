import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The adjoint action on the symmetric algebra, in degrees zero and one

For every Lie superalgebra `g` the adjoint action of `g` on the symmetric algebra `S(g)` has
values in the kernel of the counit, the projection onto the component of degree zero, and on the
component of degree one it is the bracket of `g`.

## Main statements

* `LieSuper.counit_adjointAction_apply`: the counit vanishes on `x · u`.
* `LieSuper.linearPart_adjointAction_apply`: the component of degree one of `x · u` is the
  bracket of `x` with the component of degree one of `u`.
* `LieSuper.adjointAction_zero`: the zero element acts by zero.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The adjoint action of the zero element of `g` on the symmetric algebra is zero. -/
theorem adjointAction_zero : adjointAction g 0 = 0 := by
  have h := adjointAction_add (g := g) 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- For a homogeneous `x ∈ g`, the adjoint action of `x` on the symmetric algebra has values in
the kernel of the counit. -/
theorem counit_adjointAction_of_mem_part {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (u : SuperSymmetricAlgebra g) :
    counit (LieSuperalgebraB.abelian g.part g.isCompl) (adjointAction g x u) = 0 := by
  induction u using UniversalEnveloping.induction_left_of_mem_part with
  | one => rw [adjointAction_one, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a ha => rw [map_smul, map_smul, ha, smul_zero]
  | ι_mul j y hy v _ =>
    rw [adjointAction_ι_mul hx hy, map_add, map_smul, map_mul, map_mul, counit_ι, counit_ι,
      zero_mul, zero_mul, smul_zero, add_zero]

/-- The adjoint action of `g` on the symmetric algebra has values in the kernel of the counit. -/
theorem counit_adjointAction_apply (x : L) (u : SuperSymmetricAlgebra g) :
    counit (LieSuperalgebraB.abelian g.part g.isCompl) (adjointAction g x u) = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
  rw [adjointAction_add, LinearMap.add_apply, map_add, counit_adjointAction_of_mem_part ha,
    counit_adjointAction_of_mem_part hb, add_zero]

/-- For a homogeneous `x ∈ g`, the component of degree one of `x · u` is the bracket of `x` with
the component of degree one of `u`. -/
theorem linearPart_adjointAction_of_mem_part {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    (u : SuperSymmetricAlgebra g) :
    linearPart g (adjointAction g x u) = g.bracket x (linearPart g u) := by
  induction u using UniversalEnveloping.induction_left_of_mem_part with
  | one => rw [adjointAction_one, map_zero, linearPart_one, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul, map_smul]
  | ι_mul j y hy v _ =>
    rw [adjointAction_ι_mul hx hy, map_add, map_smul, linearPart_ι_mul_eq_counit_smul,
      linearPart_ι_mul_eq_counit_smul, linearPart_ι_mul_eq_counit_smul,
      counit_adjointAction_of_mem_part hx, zero_smul, smul_zero, add_zero, map_smul]

/-- The component of degree one of `x · u` is the bracket of `x` with the component of degree
one of `u`. -/
theorem linearPart_adjointAction_apply (x : L) (u : SuperSymmetricAlgebra g) :
    linearPart g (adjointAction g x u) = g.bracket x (linearPart g u) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
  rw [adjointAction_add, LinearMap.add_apply, map_add, linearPart_adjointAction_of_mem_part ha,
    linearPart_adjointAction_of_mem_part hb, map_add, LinearMap.add_apply]

end LieSuper
