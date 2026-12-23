/-
The symplectic plane with its scalings as a Hamiltonian algebra of trivial groups.
-/
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling

/-!
# Scaled planes

The coordinates of the symplectic plane may have any two weights with sum two.

## Main definitions

* `HamiltonianWitness.scaledPlane a b`: the plane with coordinates of weights `a` and `b`.
-/

noncomputable section

open HamiltonianAlgebra

namespace HamiltonianWitness

/-- The plane with trivial actions of trivial groups, as a symplectic variety whose coordinates
`ℂ^×` scales with weights `a` and `b`. -/
def scaledPlane {ι : Type} (a b : ℤ) (h : a + b = 2) :
    HamiltonianAlgebra (fun _ : ι ↦ trivialGroup) True :=
  { trivial (fun _ : ι ↦ trivialGroup) planePoisson with
    isSymplectic := fun _ ↦ isHolomorphicSymplecticVariety_plane
    scaling := fun _ ↦ planeScaling a b h
    scale_act := fun _ _ _ g x ↦ (congrArg _ (act_trivialAction planePoisson _ g x)).trans
      (act_trivialAction planePoisson _ g _).symm
    scale_comoment := fun _ _ _ ξ ↦ by
      rw [eq_zero_of_trivialGroup ξ, map_zero, smul_zero, map_zero] }

open FurtherTheorems.MooreTachikawa MvPolynomial in
/-- Planes scaled with weights `(2, 0)` and `(1, 1)` are not isomorphic: the point `-1` of `ℂ^×`
fixes all functions on the first. -/
theorem not_isomorphic_scaledPlane {ι : Type} :
    ¬ (scaledPlane (ι := ι) 2 0 rfl).Isomorphic (scaledPlane 1 1 rfl) := by
  rintro ⟨e, -, -, -, hs⟩
  let f : PoissonPlane.Plane ℂ ≃ₐ[ℂ] PoissonPlane.Plane ℂ := e
  have h1 : (planeScaling 1 1 rfl).act (scalingPoint (-1)) (X 0) = -X 0 :=
    (planeScaling_act rfl _ _).trans (by simp [weightAct_X, scalingPoint_T])
  have h2 : weightAct (planeWeight 2 0) (scalingPoint (-1)) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun u ↦ by fin_cases u <;> simp [weightAct_X, scalingPoint_T]
  have h : f (f.symm (X 0)) = (planeScaling 1 1 rfl).act (scalingPoint (-1)) (f (f.symm (X 0))) :=
    (congrArg f ((planeScaling_act rfl _ _).trans (DFunLike.congr_fun h2 _))).symm.trans
      (hs ⟨⟩ (scalingPoint (-1)) (f.symm (X 0)))
  rw [f.apply_symm_apply, h1, self_eq_neg] at h
  exact X_ne_zero 0 h

end HamiltonianWitness

end
