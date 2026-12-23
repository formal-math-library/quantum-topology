/-
Trivial actions on Poisson algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.InvariantTheory.Comodule.TensorPoisson
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Trivial actions

## Main definitions

* `HamiltonianWitness.trivialAction P G`: the trivial action with zero comoment map.

## Main results

* `HamiltonianWitness.rid_bracket`: the product of a Poisson algebra with the point.
-/

noncomputable section

open HopfAlgebra TensorProduct

namespace HamiltonianWitness

variable {G : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]

/-- The trivial coaction acts on an element through the value of a form at one. -/
theorem formAction_trivialAlgebra (φ : G.functions →ₗ[ℂ] ℂ) (a : A) :
    (RightComodule.trivialAlgebra ℂ G.functions A).formAction φ a = φ 1 • a := by
  simp [RightComodule.formAction_apply]

/-- The trivial action with zero comoment map. -/
def trivialAction (P : PoissonAlgebra ℂ A) (G : ComplexAlgebraicGroup) :
    HamiltonianAction P G where
  coaction := RightComodule.trivialAlgebra ℂ G.functions A
  coact_one := by simp [Algebra.TensorProduct.one_def]
  coact_mul a b := by simp
  act_bracket g a b := by
    simp only [formAction_trivialAlgebra, AlgHom.toLinearMap_apply, map_one, one_smul]
  comoment := 0
  comoment_lie ξ η := by simp
  comoment_adjoint g ξ := by simp
  bracket_comoment ξ a := by
    simp [formAction_trivialAlgebra, PointDerivation.toForm_one]

/-- The trivial action moves nothing. -/
theorem act_trivialAction (P : PoissonAlgebra ℂ A) (G : ComplexAlgebraicGroup) (g : G.Point)
    (a : A) : (trivialAction P G).act g a = a := by
  simp [HamiltonianAction.act_apply, trivialAction, formAction_trivialAlgebra]

/-- The bracket of a product with the point is that of the first factor. -/
theorem rid_bracket (P : PoissonAlgebra ℂ A) (u v : A ⊗[ℂ] ℂ) :
    Algebra.TensorProduct.rid ℂ ℂ A
        ((P.tensorProduct (PoissonPlane.zeroBracket ℂ ℂ)).bracket u v) =
      P.bracket (Algebra.TensorProduct.rid ℂ ℂ A u) (Algebra.TensorProduct.rid ℂ ℂ A v) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
  | tmul a r =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul b s =>
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
        PoissonPlane.zeroBracket_apply, map_smul, smul_smul, mul_comm]

end HamiltonianWitness

end
