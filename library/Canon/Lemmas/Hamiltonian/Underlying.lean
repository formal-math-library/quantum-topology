/-
The Hamiltonian Poisson scheme underlying a symplectic variety.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra

/-!
# Underlying Hamiltonian Poisson schemes

## Main definitions

* `HamiltonianAlgebra.underlying`: the Hamiltonian Poisson scheme of a Hamiltonian algebra.

## Main results

* `HamiltonianAlgebra.underlying_eq`: a Hamiltonian Poisson scheme underlies itself.
-/

noncomputable section

namespace HamiltonianAlgebra

variable {ι : Type} {G : ι → ComplexAlgebraicGroup}

/-- The Hamiltonian Poisson scheme underlying a Hamiltonian algebra. -/
abbrev underlying {symplectic : Prop} (X : HamiltonianAlgebra G symplectic) :
    HamiltonianAlgebra G where
  carrier := X.carrier
  poisson := X.poisson
  action := X.action
  act_comm := X.act_comm
  act_comoment := X.act_comoment

/-- A Hamiltonian Poisson scheme underlies itself. -/
theorem underlying_eq (X : HamiltonianAlgebra G) : X.underlying = X := by
  obtain ⟨A, P, a, h₁, h₂, h₃, s, h₄, h₅⟩ := X
  have hs : s = False.elim := funext fun h ↦ h.elim
  subst hs
  rfl

end HamiltonianAlgebra

end
