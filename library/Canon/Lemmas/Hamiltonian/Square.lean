/-
The line with the square of the coordinate as moment map.
-/
import Canon.Lemmas.Hamiltonian.Level

/-!
# The square

The torus fixes the affine line with zero bracket, and `x ↦ x²` is a moment map for this action.
Its zero fibre is the doubled origin.

## Main definitions

* `HamiltonianWitness.central a`: zero bracket, tori fixing every function, comoments `a i`.
* `HamiltonianWitness.squareOut`: the line as a morphism from the unit to the torus.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace HamiltonianWitness

/-- The torus fixing a scheme with zero bracket, with moment map the function `a`. -/
def centralAction {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    HamiltonianAction (PoissonPlane.zeroBracket ℂ A) multiplicativeGroup :=
  { trivialAction (PoissonPlane.zeroBracket ℂ A) multiplicativeGroup with
    comoment := LinearMap.toSpanSingleton ℂ _ a ∘ₗ levelComoment 1
    comoment_lie := fun ξ η ↦ by
      have h : levelComoment 1 ⁅ξ, η⁆ = 0 :=
        ((levelAction 1).comoment_lie ξ η).trans (PoissonPlane.zeroBracket_apply _ _)
      simp [h, PoissonPlane.zeroBracket_apply]
    comoment_adjoint := fun g ξ ↦ by
      rw [adjoint_eq]
      simp [trivialAction, formAction_trivialAlgebra]
    bracket_comoment := fun ξ b ↦ by
      simp [trivialAction, formAction_trivialAlgebra, PointDerivation.toForm_one,
        PoissonPlane.zeroBracket_apply] }

/-- The points of the torus fix the functions. -/
theorem act_centralAction {A : Type} [CommRing A] [Algebra ℂ A] (a : A)
    (g : multiplicativeGroup.Point) (x : A) : (centralAction a).act g x = x := by
  rw [HamiltonianAction.act_apply]
  simp [centralAction, trivialAction, formAction_trivialAlgebra]

/-- The comoment map of the standard tangent vector is the function. -/
theorem comoment_centralAction_tangent {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    (centralAction a).comoment (tangent 1) = a := by
  change levelComoment 1 (tangent 1) • a = a
  rw [levelComoment_apply, toForm_tangent, mul_one, one_smul]

/-- Tori fixing a scheme with zero bracket, the moment map of the factor `i` being `a i`. -/
def central {α A : Type} [CommRing A] [Algebra ℂ A] (a : α → A) :
    HamiltonianAlgebra fun _ : α ↦ multiplicativeGroup where
  carrier := A
  poisson := PoissonPlane.zeroBracket ℂ A
  action i := centralAction (a i)
  act_comm i j _ g h x := by simp only [act_centralAction]
  act_comoment i j _ g ξ := by simp only [act_centralAction]

/-- The torus fixing the line with zero bracket, with moment map the square of the coordinate. -/
def squareAction :
    HamiltonianAction (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) multiplicativeGroup :=
  centralAction (Polynomial.X ^ 2)

/-- The line with zero bracket, fixed by the torus, with moment map the square of the
coordinate, as a morphism out of the unit. -/
def squareOut : HamiltonianAlgebra (Sum.elim noGroup oneTorus) :=
  outgoing squareAction

end HamiltonianWitness

end
