/-
The symplectic plane as a morphism between two tori.
-/
import Canon.Lemmas.Hamiltonian.Level
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Smooth.Basic

/-!
# The plane between two tori

The torus acts on the plane as one factor of a pair, the other torus fixing it.

## Main definitions

* `HamiltonianWitness.planeFrom`: the plane with the standard action of the outgoing torus.
* `HamiltonianWitness.planeTo`: the plane with the standard action of the incoming torus.
* `HamiltonianWitness.torusIntegral`: the coefficient at the trivial character.

## Main results

* `HamiltonianWitness.smooth_multiplicativeGroup`: the torus is smooth.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace HamiltonianWitness

/-- The functions on the torus are smooth. -/
theorem smooth_multiplicativeGroup : Algebra.Smooth ℂ multiplicativeGroup.functions := by
  have h₁ : Algebra.Smooth ℂ (Polynomial ℂ) := ⟨inferInstance, inferInstance⟩
  have h₂ : Algebra.Smooth (Polynomial ℂ) (LaurentPolynomial ℂ) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℂ)
  have : IsScalarTower ℂ (Polynomial ℂ) (LaurentPolynomial ℂ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by simp
  have h : Algebra.Smooth ℂ (LaurentPolynomial ℂ) := Algebra.Smooth.comp ℂ (Polynomial ℂ) _
  exact h

/-- The plane between two tori, the incoming one fixing it. -/
def planeFrom : HamiltonianAlgebra (Sum.elim oneTorus oneTorus) where
  carrier := PoissonPlane.Plane ℂ
  poisson := planePoisson
  action
    | .inl _ => trivialAction planePoisson multiplicativeGroup
    | .inr _ => planeAction
  act_comm
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inl _, .inr _, _ => fun g k x ↦
      (act_trivialAction planePoisson _ g _).trans
        (congrArg (planeAction.act k) (act_trivialAction planePoisson _ g x).symm)
    | .inr _, .inl _, _ => fun g k x ↦
      (congrArg (planeAction.act g) (act_trivialAction planePoisson _ k x)).trans
        (act_trivialAction planePoisson _ k _).symm
  act_comoment
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inl _, .inr _, _ => fun g _ ↦ act_trivialAction planePoisson _ g _
    | .inr _, .inl _, _ => fun _ _ ↦ map_zero _

/-- The plane between two tori, the outgoing one fixing it. -/
def planeTo : HamiltonianAlgebra (Sum.elim oneTorus oneTorus) where
  carrier := PoissonPlane.Plane ℂ
  poisson := planePoisson
  action
    | .inl _ => planeAction
    | .inr _ => trivialAction planePoisson multiplicativeGroup
  act_comm
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inr _, .inl _, _ => fun g k x ↦
      (act_trivialAction planePoisson _ g _).trans
        (congrArg (planeAction.act k) (act_trivialAction planePoisson _ g x).symm)
    | .inl _, .inr _, _ => fun g k x ↦
      (congrArg (planeAction.act g) (act_trivialAction planePoisson _ k x)).trans
        (act_trivialAction planePoisson _ k _).symm
  act_comoment
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inr _, .inl _, _ => fun g _ ↦ act_trivialAction planePoisson _ g _
    | .inl _, .inr _, _ => fun _ _ ↦ map_zero _

/-- The coefficient at the trivial character. -/
def torusIntegral : multiplicativeGroup.functions →ₗ[ℂ] ℂ :=
  Finsupp.lapply (0 : ℤ) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The coefficient at the trivial character is invariant. -/
theorem torusIntegral_spec (f : multiplicativeGroup.functions) :
    torusIntegral 1 = 1 ∧
      TensorProduct.rid ℂ multiplicativeGroup.functions
        (torusIntegral.lTensor multiplicativeGroup.functions (Coalgebra.comul f)) =
          torusIntegral f • 1 := by
  have hchar : ∀ n : ℤ, torusIntegral (character n) = if n = 0 then 1 else 0 := fun n ↦
    (Finsupp.single_apply (a := n) (a' := (0 : ℤ)) (b := (1 : ℂ)))
  refine ⟨(congrArg torusIntegral character_zero).symm.trans ((hchar 0).trans (if_pos rfl)), ?_⟩
  have hs : ∀ (n : ℤ) (r : ℂ), (AddMonoidAlgebra.single n r : multiplicativeGroup.functions) =
      r • character n := fun n r ↦
    ((AddMonoidAlgebra.smul_single r n (1 : ℂ)).trans (by rw [smul_eq_mul, mul_one])).symm
  let L : multiplicativeGroup.functions →ₗ[ℂ] multiplicativeGroup.functions :=
    (TensorProduct.rid ℂ _).toLinearMap ∘ₗ torusIntegral.lTensor _ ∘ₗ Coalgebra.comul
  have key : ∀ u : AddMonoidAlgebra ℂ ℤ,
      L (show multiplicativeGroup.functions from u) =
        torusIntegral (show multiplicativeGroup.functions from u) •
          (1 : multiplicativeGroup.functions) := by
    intro u
    induction u using AddMonoidAlgebra.induction_linear with
    | zero =>
      exact (map_zero L).trans ((congrArg (· • (1 : multiplicativeGroup.functions))
        (map_zero torusIntegral)).trans (zero_smul ℂ _)).symm
    | add x y hx hy =>
      exact ((map_add L x y).trans (congrArg₂ (· + ·) hx hy)).trans
        ((add_smul _ _ (1 : multiplicativeGroup.functions)).symm.trans
          (congrArg (· • (1 : multiplicativeGroup.functions)) (map_add torusIntegral x y).symm))
    | single n r =>
      change L (AddMonoidAlgebra.single n r : multiplicativeGroup.functions) =
        torusIntegral (AddMonoidAlgebra.single n r : multiplicativeGroup.functions) • 1
      rw [hs]
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, comul_character,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hchar]
      split_ifs with h
      · rw [h, character_zero]; simp
      · simp
  exact key f

end HamiltonianWitness

end
