/-
The symplectic plane as a Hamiltonian algebra.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Lemmas.Hamiltonian.Scaling

/-!
# The symplectic plane

## Main definitions

* `HamiltonianWitness.plane`: the Hamiltonian algebra of the plane with the action of the torus.
* `HamiltonianWitness.planeVariety a b`: the plane as a symplectic variety with scaling.
-/

noncomputable section

namespace HamiltonianWitness

/-- The symplectic plane as a Hamiltonian algebra of the torus. -/
def plane : HamiltonianAlgebra fun _ : Unit ↦ multiplicativeGroup where
  carrier := PoissonPlane.Plane ℂ
  poisson := planePoisson
  action _ := planeAction
  act_comm i j h := absurd (Subsingleton.elim i j) h
  act_comoment i j h := absurd (Subsingleton.elim i j) h

/-- The symplectic plane with the torus and a scaling of its coordinates. -/
def planeVariety (a b : ℤ) (h : a + b = 2) :
    HamiltonianAlgebra (fun _ : Unit ↦ multiplicativeGroup) True :=
  { plane with
    isSymplectic := fun _ ↦ isHolomorphicSymplecticVariety_plane
    scaling := fun _ ↦ planeScaling a b h
    scale_act := fun _ _ t g p ↦ planeScaling_act_act h t g p
    scale_comoment := fun _ _ t ξ ↦ planeScaling_comoment h t ξ }

end HamiltonianWitness

end
