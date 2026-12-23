/-
Trivial Hamiltonian algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Lemmas.Hamiltonian.TrivialAction
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Examples of Hamiltonian algebras

## Main definitions

* `HamiltonianWitness.trivial G P`: every Poisson algebra with trivial actions and zero comoment
  maps.
* `HamiltonianWitness.onePoint G`: the one-point Hamiltonian scheme.
-/

noncomputable section

namespace HamiltonianWitness

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A Poisson algebra with trivial actions of a family of groups. -/
def trivial {ι : Type} (G : ι → ComplexAlgebraicGroup) (P : PoissonAlgebra ℂ A) :
    HamiltonianAlgebra G where
  carrier := A
  poisson := P
  action i := trivialAction P (G i)
  act_comm i j _ g h x := by simp only [act_trivialAction]
  act_comoment i j _ g ξ := act_trivialAction P (G i) g _

/-- The point. -/
def onePoint {ι : Type} (G : ι → ComplexAlgebraicGroup) : HamiltonianAlgebra G :=
  trivial G (PoissonPlane.zeroBracket ℂ ℂ)

end HamiltonianWitness

end
