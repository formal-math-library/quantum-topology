/-
Central comoment maps and the families of groups of morphisms out of and into the unit.
-/
import Canon.Lemmas.Hamiltonian.Constructions
import Canon.Lemmas.Hamiltonian.Plane

/-!
# Morphisms out of and into the unit

A Hamiltonian action of one group as a morphism `1 → G` and as one `G → 1`, the plane and the point
with a level as such morphisms for `𝔾_m`, and Poisson algebras as morphisms `1 → 1`.

## Main definitions

* `HamiltonianWitness.outgoing a`, `HamiltonianWitness.incoming a`: an action of one group as a
  morphism out of the unit and into it.
* `HamiltonianWitness.incomingPoint G`: the point as a morphism into the unit.
* `HamiltonianWitness.planeOut`: the plane as a morphism out of the unit.
* `HamiltonianWitness.levelOut c`, `HamiltonianWitness.levelIn c`: the point with comoment map
  `c` times the standard form.
* `HamiltonianWitness.closed P`: a Poisson algebra as a morphism of the unit.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace HamiltonianWitness

/-- The empty family of groups. -/
abbrev noGroup : Empty → ComplexAlgebraicGroup := fun i ↦ i.elim

/-- The family consisting of the torus. -/
abbrev oneTorus : Unit → ComplexAlgebraicGroup := fun _ ↦ multiplicativeGroup

/-- A Poisson algebra as a morphism from the unit to itself. -/
def closed {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) :
    HamiltonianAlgebra (Sum.elim noGroup noGroup) :=
  trivial _ P

/-- A Hamiltonian action of one group as a morphism from the unit to the group. -/
def outgoing {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {G : ComplexAlgebraicGroup} (a : HamiltonianAction P G) :
    HamiltonianAlgebra (Sum.elim noGroup fun _ : Unit ↦ G) where
  carrier := A
  poisson := P
  action
    | .inl i => i.elim
    | .inr _ => a
  act_comm
    | .inl i, _, _ => i.elim
    | .inr _, .inl j, _ => j.elim
    | .inr _, .inr _, h => absurd rfl h
  act_comoment
    | .inl i, _, _ => i.elim
    | .inr _, .inl j, _ => j.elim
    | .inr _, .inr _, h => absurd rfl h

/-- A Hamiltonian action of one group as a morphism from the group to the unit. -/
def incoming {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {G : ComplexAlgebraicGroup} (a : HamiltonianAction P G) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) noGroup) where
  carrier := A
  poisson := P
  action
    | .inl _ => a
    | .inr i => i.elim
  act_comm
    | .inr i, _, _ => i.elim
    | .inl _, .inr j, _ => j.elim
    | .inl _, .inl _, h => absurd rfl h
  act_comoment
    | .inr i, _, _ => i.elim
    | .inl _, .inr j, _ => j.elim
    | .inl _, .inl _, h => absurd rfl h

/-- The point as a morphism from a group to the unit. -/
def incomingPoint (G : ComplexAlgebraicGroup) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) noGroup) :=
  incoming (trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G)

/-- The symplectic plane as a morphism from the unit to the torus. -/
def planeOut : HamiltonianAlgebra (Sum.elim noGroup oneTorus) :=
  outgoing planeAction

/-- The point of level `c` as a morphism from the unit to the torus. -/
def levelOut (c : ℂ) : HamiltonianAlgebra (Sum.elim noGroup oneTorus) :=
  outgoing (levelAction c)

/-- The point of level `c` as a morphism from the torus to the unit. -/
def levelIn (c : ℂ) : HamiltonianAlgebra (Sum.elim oneTorus noGroup) :=
  incoming (levelAction c)

end HamiltonianWitness

end
