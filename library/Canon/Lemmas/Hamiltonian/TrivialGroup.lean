/-
The trivial group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic

/-!
# The trivial group

## Main definitions

* `HamiltonianWitness.trivialGroup`: the trivial group.
-/

noncomputable section

open HopfAlgebra

namespace HamiltonianWitness

/-- The trivial group. -/
def trivialGroup : ComplexAlgebraicGroup where
  functions := ℂ

/-- The trivial group has no tangent vector. -/
theorem eq_zero_of_trivialGroup (ξ : trivialGroup.LieAlg) : ξ = 0 := by
  refine PointDerivation.ext fun (a : ℂ) ↦ ?_
  have h := (PointDerivation.toForm ℂ trivialGroup.functions ξ).map_smul a 1
  rw [PointDerivation.toForm_one, smul_zero] at h
  refine ((congrArg (PointDerivation.toForm ℂ trivialGroup.functions ξ) (mul_one a).symm).trans
    h).trans ?_
  exact (LinearMap.congr_fun (map_zero (PointDerivation.toForm ℂ trivialGroup.functions)) _).symm

/-- The only endomorphism of the functions on the trivial group. -/
theorem algHom_trivialGroup {A : Type} [Semiring A] [Algebra ℂ A]
    (f g : trivialGroup.functions →ₐ[ℂ] A) : f = g :=
  Subsingleton.elim (α := ℂ →ₐ[ℂ] A) f g

end HamiltonianWitness

end
