/-
Weighted scalings of the symplectic plane.
-/
import Canon.Lemmas.Hamiltonian.MultiplicativeGroup
import Canon.Lemmas.Hamiltonian.PlanePoints
import Canon.Lemmas.Hamiltonian.WeightComodule
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Scalings of the symplectic plane

Weights on the coordinates of the symplectic plane that add up to `2` scale its form with weight
`-2`.

## Main definitions

* `HamiltonianWitness.planeScaling a b`: the scalings of the symplectic plane.

## Main results

* `HamiltonianWitness.isHolomorphicSymplecticVariety_plane`: the plane is a symplectic variety.
* `FurtherTheorems.MooreTachikawa.isHolonomic_plane`: the symplectic plane is holonomic.
-/

noncomputable section

open TensorProduct MvPolynomial
open LaurentPolynomial (T)
open FurtherTheorems.MooreTachikawa (Scaling)

namespace FurtherTheorems.MooreTachikawa

open GarsideBaxter.MooreTachikawa HamiltonianWitness

/-- The bracket of the symplectic plane spans all tangent vectors. -/
theorem isHolonomic_plane : IsHolonomic planePoisson :=
  isHolonomic_of_bracket_eq (x := fun i : Fin 2 ↦ X i) (h := ![-X 1, X 0]) adjoin_range_X
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [PoissonPlane.planeBracket_apply]

end FurtherTheorems.MooreTachikawa

namespace HamiltonianWitness

/-- The plane is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_plane : planePoisson.IsHolomorphicSymplecticVariety :=
  ⟨inferInstanceAs (Algebra.FiniteType ℂ (PoissonPlane.Plane ℂ)),
    inferInstanceAs (IsReduced (PoissonPlane.Plane ℂ)), fun m hm _ ↦ plane_nondegenerate m hm⟩

variable {a b : ℤ}

/-- Weights adding up to two scale the bracket of the plane with weight `-2`. -/
theorem planeScaling_bracket (h : a + b = 2) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (p q : PoissonPlane.Plane ℂ) :
    t (T 2) • (weightComodule (planeWeight a b)).formAction t.toLinearMap
        (planePoisson.bracket p q) =
      planePoisson.bracket ((weightComodule (planeWeight a b)).formAction t.toLinearMap p)
        ((weightComodule (planeWeight a b)).formAction t.toLinearMap q) := by
  rw [formAction_weightComodule, formAction_weightComodule, formAction_weightComodule]
  refine bracket_weightAct planePoisson _ t (fun u v ↦ ?_) p q
  fin_cases u <;> fin_cases v <;>
    simp [weightAct_X, PoissonPlane.planeBracket_apply, point_monomial_two t h, smul_smul,
      mul_comm]

/-- The scaling of the plane with weights `a` and `b` adding up to two. -/
def planeScaling (a b : ℤ) (h : a + b = 2) : Scaling planePoisson where
  coaction := weightComodule (planeWeight a b)
  coact_one := (RightComodule.isAlgebraCoaction_ofAlgHom _ _).coact_one
  coact_mul := (RightComodule.isAlgebraCoaction_ofAlgHom _ _).coact_mul
  scale_bracket := planeScaling_bracket h

/-- The scaling multiplies the coordinates. -/
theorem planeScaling_act (h : a + b = 2) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (p : PoissonPlane.Plane ℂ) :
    (planeScaling a b h).act t p = weightAct (planeWeight a b) t p :=
  ((planeScaling a b h).act_apply t p).trans (formAction_weightComodule _ t p)

/-- Every scaling of the coordinates commutes with the torus. -/
theorem planeScaling_act_act (h : a + b = 2) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (g : multiplicativeGroup.Point) (p : PoissonPlane.Plane ℂ) :
    (planeScaling a b h).act t (planeAction.act g p) =
      planeAction.act g ((planeScaling a b h).act t p) := by
  have hg : ∀ p, planeAction.act g p = planeAct g p := fun p ↦
    (planeAction.act_apply g p).trans (formAction_point g p)
  rw [planeScaling_act, planeScaling_act, hg, hg]
  refine DFunLike.congr_fun (f := (weightAct (planeWeight a b) t).comp (planeAct g))
    (g := (planeAct g).comp (weightAct (planeWeight a b) t))
    (MvPolynomial.algHom_ext fun u ↦ ?_) p
  fin_cases u <;> simp [weightAct_X, planeAct, smul_smul, mul_comm]

/-- The moment map `x y` has weight two. -/
theorem planeScaling_comoment (h : a + b = 2) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (ξ : multiplicativeGroup.LieAlg) :
    (planeScaling a b h).act t (planeAction.comoment ξ) = t (T 2) • planeAction.comoment ξ := by
  rw [planeScaling_act, show planeAction.comoment ξ = planeComoment ξ from rfl,
    planeComoment_apply, map_smul, map_mul, weightAct_X, weightAct_X, smul_mul_smul_comm, smul_comm]
  exact congrArg (· • _) (point_monomial_two t h).symm

end HamiltonianWitness

end
