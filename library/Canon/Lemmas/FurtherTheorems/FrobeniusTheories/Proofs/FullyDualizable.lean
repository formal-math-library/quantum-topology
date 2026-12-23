/-
Fully dualizable algebras are separable.
-/
import Canon.Frobenius.Separable
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.EvaluationAdjoints
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.StandardForm

/-!
# Fully dualizable algebras are separable

Let `A` be a fully dualizable object of the Morita bicategory. The evaluation of `A` against its
opposite algebra has a right adjoint and a left adjoint. The left adjoint gives a finite dual basis
of `A` over `A ⊗ Aᵒᵖ`, and with it a separability element.

## Main statements

* `FurtherTheorems.FrobeniusTheories.exists_adjointPairing`
* `FurtherTheorems.FrobeniusTheories.isSeparableAlgebra_of_isFullyDualizableObject`
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open CobordismGeneral.Algebras
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The evaluation of a fully dualizable algebra is isomorphic to a bimodule with a left and a right
adjoint. -/
theorem exists_adjoints (h : (symMonBicat k).monoidal.IsFullyDualizableObject A) :
    ∃ (f : tensorObj A (opAlg A) ⟶ of k k) (L R : of k k ⟶ tensorObj A (opAlg A)),
      Nonempty (L ⊣ f) ∧ Nonempty (f ⊣ R) ∧ Nonempty (f ≅ stdEv A) := by
  obtain ⟨f, ⟨Q, hQ, hf⟩, i⟩ := exists_hasAllAdjoints_iso_ev (stdPair A) h
  obtain ⟨⟨L, -, adj⟩, R, -, adj'⟩ := hQ f hf
  exact ⟨f, L, R, adj, adj', i⟩

/-- The evaluation of a fully dualizable algebra has a right adjoint. -/
theorem exists_adjointPairing (h : (symMonBicat k).monoidal.IsFullyDualizableObject A) :
    ∃ R : of k k ⟶ tensorObj A (opAlg A), Nonempty (AdjointPairing (stdEv A) R) := by
  obtain ⟨f, -, R, -, ⟨adj⟩, ⟨i⟩⟩ := exists_adjoints h
  exact ⟨R, nonempty_adjointPairing (adj.ofIsoLeft i)⟩

variable (A) in
/-- The algebra `A ⊗ Aᵒᵖ` as the module `A ⊗ A`. -/
def unopRight : A.carrier ⊗[k] A.carrierᵐᵒᵖ →ₗ[k] A.carrier ⊗[k] A.carrier :=
  TensorProduct.map LinearMap.id (opLinearEquiv k).symm.toLinearMap

theorem unopRight_mul_left (w : A.carrier) (t : A.carrier ⊗[k] A.carrierᵐᵒᵖ) :
    unopRight A ((w ⊗ₜ[k] (1 : A.carrierᵐᵒᵖ)) * t) =
      (w ⊗ₜ[k] (1 : A.carrier)) * unopRight A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [unopRight]
  | add u v hu hv => simp only [mul_add, map_add, hu, hv]

theorem unopRight_mul_right (w : A.carrier) (t : A.carrier ⊗[k] A.carrierᵐᵒᵖ) :
    unopRight A (((1 : A.carrier) ⊗ₜ[k] op w) * t) =
      unopRight A t * ((1 : A.carrier) ⊗ₜ[k] w) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [unopRight]
  | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv]

theorem mul'_unopRight (t : A.carrier ⊗[k] A.carrierᵐᵒᵖ) :
    LinearMap.mul' k A.carrier (unopRight A t) = (stdEv A).str.lsmul t (evOne A) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
  | tmul x y => exact (lsmul_evOne x y.unop).symm
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]; rfl

/-- A fully dualizable algebra is separable. -/
theorem isSeparableAlgebra_of_isFullyDualizableObject
    (h : (symMonBicat k).monoidal.IsFullyDualizableObject A) :
    Frobenius.IsSeparableAlgebra k A.carrier := by
  obtain ⟨f, L, -, ⟨adj⟩, -, ⟨i⟩⟩ := exists_adjoints h
  obtain ⟨P⟩ := nonempty_adjointPairing adj
  let κ : f.carrier →ₗ[k] L.carrier →ₗ[k] A.carrier ⊗[k] A.carrierᵐᵒᵖ := P.pair
  let y : Fin P.r → f.carrier := P.y
  let v : Fin P.r → A.carrier := fun j => i.hom (y j)
  let s : A.carrier → A.carrier ⊗[k] A.carrierᵐᵒᵖ := fun a =>
    ∑ j, κ (i.inv a) (P.x j) * (v j ⊗ₜ[k] 1)
  have hs : ∀ (a b : A.carrier), s (a * b) = (a ⊗ₜ[k] op b) * s 1 := fun a b => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    refine congrArg (· * _) (Eq.trans ?_ (P.pair_lsmul (a ⊗ₜ[k] op b) (i.inv (evOne A)) (P.x j)))
    rw [← map_lsmul i.inv, lsmul_evOne]
  have hv : ∀ j, (stdEv A).str.lsmul (v j ⊗ₜ[k] 1) (evOne A) = i.hom (y j) := fun j =>
    (lsmul_evOne (v j) 1).trans (mul_one (v j))
  have hμ : ∀ a : A.carrier, (stdEv A).str.lsmul (s a) (evOne A) = a := fun a => by
    have h₁ : (stdEv A).str.lsmul (s a) (evOne A) =
        ∑ j, i.hom (f.str.lsmul (κ (i.inv a) (P.x j)) (y j)) := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Module.End.mul_apply, hv, map_lsmul i.hom]
    rw [h₁, ← map_sum]
    exact (congrArg i.hom (P.sum_lsmul (i.inv a))).trans (inv_hom_apply i a)
  refine ⟨unopRight A (s (1 : A.carrier)), fun w => ?_, (mul'_unopRight _).trans (hμ 1)⟩
  rw [← unopRight_mul_left, ← unopRight_mul_right, ← op_one, ← hs, ← hs, mul_one, one_mul]

end FurtherTheorems.FrobeniusTheories
