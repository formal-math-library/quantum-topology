/-
Equivariance of a comoment map at the points gives its bracket law.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.Hopf.CartierReduced
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The infinitesimal form of equivariance

A linear map from the Lie algebra of a complex algebraic group to a comodule that is equivariant
for the complex points is equivariant for the Lie algebra, the group being reduced.  So among the
laws of a Hamiltonian action the comoment map is a homomorphism of Lie algebras as soon as it is
equivariant and generates the action.

## Main results

* `HamiltonianAction.formAction_of_adjoint`: equivariance for the Lie algebra.
* `HamiltonianAction.map_lie_of_adjoint`: the bracket law.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {G : ComplexAlgebraicGroup}

/-- A map from the Lie algebra that is equivariant for the points is equivariant for the Lie
algebra. -/
theorem formAction_of_adjoint (c : RightComodule ℂ G.functions A) (φ : G.LieAlg →ₗ[ℂ] A)
    (h : ∀ (g : G.Point) (ξ : G.LieAlg),
      c.formAction g.toLinearMap (φ ξ) = φ (PointDerivation.adjoint g ξ)) (ξ η : G.LieAlg) :
    c.formAction (PointDerivation.toForm ℂ G.functions ξ) (φ η) = φ ⁅ξ, η⁆ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  have key (f : G.functions →ₗ[ℂ] ℂ) (z : G.LieAlg ⊗[ℂ] G.functions) :
      TensorProduct.rid ℂ A (f.lTensor A (φ.rTensor _ z)) =
        φ (TensorProduct.rid ℂ _ (f.lTensor _ z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hc : c.coact (φ η) = φ.rTensor _ (Φ η) := tensor_ext_of_points fun g => by
    rw [key, hΦ, ← h]
    rfl
  rw [RightComodule.formAction_apply, hc, key, hΦ']

/-- The bracket law of a comoment map follows from its equivariance and the action that it
generates. -/
theorem map_lie_of_adjoint {P : PoissonAlgebra ℂ A} (c : RightComodule ℂ G.functions A)
    (φ : G.LieAlg →ₗ[ℂ] A)
    (h : ∀ (g : G.Point) (ξ : G.LieAlg),
      c.formAction g.toLinearMap (φ ξ) = φ (PointDerivation.adjoint g ξ))
    (h' : ∀ (ξ : G.LieAlg) (a : A),
      P.bracket (φ ξ) a = c.formAction (PointDerivation.toForm ℂ G.functions ξ) a)
    (ξ η : G.LieAlg) : φ ⁅ξ, η⁆ = P.bracket (φ ξ) (φ η) := by
  rw [h', formAction_of_adjoint c φ h]

end HamiltonianAction

end
