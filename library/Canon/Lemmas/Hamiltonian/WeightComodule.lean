/-
Polynomial algebras with a weight for each variable as comodules of the functions on `ℂ^×`.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Weights on the variables

Integer weights `w` on the variables give the action of `ℂ^×` with `t ∙ X u = t ^ w u • X u` on
polynomials.  It scales a bracket with weight `-2` as soon as it does so on the variables.

## Main definitions

* `HamiltonianWitness.weightComodule w`: the coaction with weights `w`.

## Main results

* `HamiltonianWitness.bracket_weightAct`: scaling of brackets is checked on the variables.
-/

noncomputable section

open TensorProduct MvPolynomial
open LaurentPolynomial (T)

namespace HamiltonianWitness

variable {σ : Type}

/-- The algebra map of the coaction with weights `w`. -/
def weightCoact (w : σ → ℤ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⊗[ℂ] LaurentPolynomial ℂ :=
  aeval fun u ↦ X u ⊗ₜ T (w u)

/-- The coaction on a variable. -/
theorem weightCoact_X (w : σ → ℤ) (u : σ) : weightCoact w (X u) = X u ⊗ₜ T (w u) :=
  aeval_X _ u

/-- The comodule of the weights `w`. -/
def weightComodule (w : σ → ℤ) : RightComodule ℂ (LaurentPolynomial ℂ) (MvPolynomial σ ℂ) :=
  RightComodule.ofAlgHom (weightCoact w)
    (by
      have key : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ (MvPolynomial σ ℂ) (LaurentPolynomial ℂ)
            (LaurentPolynomial ℂ)).toAlgHom.comp
          (Algebra.TensorProduct.map (weightCoact w) (AlgHom.id ℂ _))).comp (weightCoact w) =
          (Algebra.TensorProduct.map (AlgHom.id ℂ (MvPolynomial σ ℂ))
            (Bialgebra.comulAlgHom ℂ (LaurentPolynomial ℂ))).comp (weightCoact w) :=
        MvPolynomial.algHom_ext fun u ↦ by simp [weightCoact_X]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)
    (by
      have key : ((Algebra.TensorProduct.rid ℂ ℂ (MvPolynomial σ ℂ)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ (MvPolynomial σ ℂ))
            (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)))).comp (weightCoact w) =
          AlgHom.id ℂ _ :=
        MvPolynomial.algHom_ext fun u ↦ by simp [weightCoact_X]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)

/-- A point of `ℂ^×` as an automorphism of the polynomials. -/
def weightAct (w : σ → ℤ) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun u ↦ t (T (w u)) • X u

/-- A point at a variable. -/
theorem weightAct_X (w : σ → ℤ) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (u : σ) :
    weightAct w t (X u) = t (T (w u)) • X u :=
  aeval_X _ u

/-- A point acts through the coaction as it does on variables. -/
theorem formAction_weightComodule (w : σ → ℤ) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (p : MvPolynomial σ ℂ) :
    (weightComodule w).formAction t.toLinearMap p = weightAct w t p := by
  have key : ((Algebra.TensorProduct.rid ℂ ℂ (MvPolynomial σ ℂ)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ _) t)).comp (weightCoact w) = weightAct w t :=
    MvPolynomial.algHom_ext fun u ↦ by simp [weightAct_X, weightCoact_X]
  rw [← key, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]
  change TensorProduct.rid ℂ _ (t.toLinearMap.lTensor _ (weightCoact w p)) = _
  induction weightCoact w p using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

/-- A scaling of the variables scales every bracket as it scales those of the variables. -/
theorem bracket_weightAct_of (P : PoissonAlgebra ℂ (MvPolynomial σ ℂ)) (w : σ → ℤ)
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (c₀ : ℂ)
    (h : ∀ u v, c₀ • weightAct w t (P.bracket (X u) (X v)) =
      P.bracket (weightAct w t (X u)) (weightAct w t (X v)))
    (p q : MvPolynomial σ ℂ) :
    c₀ • weightAct w t (P.bracket p q) =
      P.bracket (weightAct w t p) (weightAct w t q) := by
  have hC : ∀ (a : MvPolynomial σ ℂ) (c : ℂ), P.bracket a (C c) = 0 := fun a c ↦ by
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul,
      show P.bracket a 1 = 0 by simpa using P.leibniz a 1 1, smul_zero]
  have hX : ∀ u q, c₀ • weightAct w t (P.bracket (X u) q) =
      P.bracket (weightAct w t (X u)) (weightAct w t q) := fun u q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [hC, map_zero, smul_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, hC]
    | add p q hp hq => simp only [map_add, smul_add, hp, hq]
    | mul_X p v hp =>
      simp only [P.leibniz, map_add, map_mul, smul_add, ← hp, ← h, smul_mul_assoc, mul_smul_comm]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [P.bracket_skew_and_leibniz.1 q, hC, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, P.bracket_skew_and_leibniz.1 _ (C c), hC, neg_zero, map_zero,
      smul_zero]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, smul_add, hp, hq]
  | mul_X p u hp =>
    simp only [P.bracket_skew_and_leibniz.2, map_add, map_mul, smul_add, ← hp, ← hX,
      mul_smul_comm]

/-- The form is scaled with weight `-2` as soon as it is on the variables. -/
theorem bracket_weightAct (P : PoissonAlgebra ℂ (MvPolynomial σ ℂ)) (w : σ → ℤ)
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (h : ∀ u v, t (T 2) • weightAct w t (P.bracket (X u) (X v)) =
      P.bracket (weightAct w t (X u)) (weightAct w t (X v)))
    (p q : MvPolynomial σ ℂ) :
    t (T 2) • weightAct w t (P.bracket p q) =
      P.bracket (weightAct w t p) (weightAct w t q) :=
  bracket_weightAct_of P w t _ h p q

/-- The weights `a`, `b` of the coordinates of the plane. -/
abbrev planeWeight (a b : ℤ) : Fin 2 → ℤ := ![a, b]

/-- A point sends the second power of the variable to the product of two powers adding up to
it. -/
theorem point_monomial_two (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) {a b : ℤ} (h : a + b = 2) :
    t (T 2) = t (T a) * t (T b) := by
  rw [← map_mul, ← LaurentPolynomial.T_add, h]

end HamiltonianWitness

end
