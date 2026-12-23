import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Universal
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Coaction

/-!
# Unital actions on polynomials

The proofs let a Hopf algebra act on polynomials by the functionals of a matrix coaction. Let these
functionals be compatible with the products, as those of the dual of the coordinate algebra are.
Then the polynomials are a module algebra exactly when the functionals take the value of the counit
at the unit.

## Main results

* `Published3.Links.UnitalAction.isUnital_iff`
* `Published3.Links.UnitalAction.exists_moduleAlgebra`
-/

universe u

namespace Published3.Links.UnitalAction

open GarsideBaxter.FiniteGeneration MvPolynomial Coalgebra
open scoped TensorProduct

section

variable {k H O : Type u} [Field k] [Ring H] [HopfAlgebra k H] [CommRing O] [Bialgebra k O]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Unital actions agree.** Let the functionals of a matrix coaction be compatible with the
coproduct of `H`. They are unital exactly when the polynomials in any number of copies of the
variables are an `H`-module algebra. -/
theorem isUnital_iff (c : MatrixCoaction k H O ι) (hc : ∀ (h : H) (a b : O),
      c.functional h (a * b) = ∑ i ∈ (ℛ k h).index,
        c.functional ((ℛ k h).left i) a * c.functional ((ℛ k h).right i) b)
    (U : Type*) [Fintype U] [DecidableEq U] :
    c.IsUnital ↔
      ∃ M : Bialgebra.ModuleAlgebra k H (MvPolynomial (ι × U) k), M.act = c.act U := by
  have h1 (h : H) : c.act U h 1 = C (c.functional h 1) := by
    rw [c.act_apply, Substitution.op_apply, map_one, ← C_1, C_apply,
      Substitution.coeffMap_monomial]
    rfl
  refine ⟨fun hu => ⟨⟨c.act U, fun h f g => ?_, fun h => ?_⟩, rfl⟩, ?_⟩
  · have hmul (P Q : MvPolynomial (ι × U) O) :
        Substitution.coeffMap (c.functional h).ofConv (P * Q) = ∑ i ∈ (ℛ k h).index,
          Substitution.coeffMap (c.functional ((ℛ k h).left i)).ofConv P *
            Substitution.coeffMap (c.functional ((ℛ k h).right i)).ofConv Q := by
      classical
      ext d
      simp only [coeff_sum, coeff_mul, Substitution.coeff_coeffMap, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => hc h _ _
    rw [← (ℛ k h).eq]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
      LinearMap.mul'_apply]
    simp only [c.act_apply, Substitution.op_apply, map_mul]
    exact hmul _ _
  · rw [h1, hu h, smul_eq_C_mul, mul_one]
  · rintro ⟨M, hM⟩ h
    have h2 := M.act_one h
    rwa [hM, h1, smul_eq_C_mul, mul_one, C_inj] at h2

end

/-- The distributions of a Frobenius kernel of the general linear group act on the polynomials as on
a module algebra. -/
theorem exists_moduleAlgebra (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ)
    [Fact p.Prime] [CharP k p] (r : ℕ) (U : Type*) [Fintype U] [DecidableEq U] :
    ∃ M : Bialgebra.ModuleAlgebra k (GeneralLinear.Distribution k ι p r)
      (MvPolynomial (ι × U) k), M.act = (GeneralLinear.coaction k ι p r).act U := by
  refine (isUnital_iff _ (fun h a b => ?_) U).1 fun _ => rfl
  have h1 := Hopf.Dual.dualDistrib_comul_tmul k _ h a b
  rw [show Hopf.Dual.comul k _ h = comul h from rfl, ← (ℛ k h).eq] at h1
  simp only [map_sum, LinearMap.sum_apply, Hopf.Dual.dualDistrib_tmul] at h1
  exact h1.symm

end Published3.Links.UnitalAction
