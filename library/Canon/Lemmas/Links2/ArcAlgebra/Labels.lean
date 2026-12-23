/-
The state sums of Khovanov's Frobenius algebra in the basis of labellings.
-/
import Canon.Khovanov.ArcAlgebra.Surface
import Canon.Lemmas.Frobenius.StateSumMaps
import Canon.Lemmas.Khovanov.ArcAlgebra.LabelTensor
import Canon.Lemmas.Khovanov.FrobeniusLaw

/-!
# Surfaces and labellings

For Khovanov's Frobenius algebra `ℤ[X]/(X²)` the maps of surfaces are given in the basis of the
labellings of circles by `1` and `X` by the matrices `KhovanovArc.surfaceCoeff`.
-/

open scoped TensorProduct DualNumber

namespace Published2.ArcAlgebra

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

/-- The coproduct of one in terms of labels. -/
theorem sum_vec_tmul_vec : ∑ b : Bool, LabelTensor.vec (!b) ⊗ₜ[ℤ] LabelTensor.vec b =
    Coalgebra.comul (R := ℤ) (1 : ℤ[ε]) := by
  change _ = KhovanovB.comul ℤ 1
  simp [LabelTensor.vec, KhovanovB.comul, add_comm]

/-- The handle element is twice the generator. -/
theorem handleElement_eq : FrobeniusAlgebra.handleElement ℤ ℤ[ε] = 2 * ε := by
  rw [FrobeniusAlgebra.handleElement_eq_sum_mul_of_comul_one ℤ ℤ[ε] _ _ sum_vec_tmul_vec]
  simp [LabelTensor.vec, two_mul]

/-- A product of labels is a power of the generator. -/
theorem prod_vec {I : Type*} (s : Finset I) (ℓ : I → Bool) :
    ∏ i ∈ s, LabelTensor.vec (ℓ i) = (ε : ℤ[ε]) ^ (s.filter fun i => ℓ i = true).card := by
  simp [LabelTensor.vec, Finset.prod_ite]

/-- The trace of a product of handles and generators. -/
theorem counit_pow_mul_pow (g t : ℕ) :
    Coalgebra.counit (R := ℤ) ((2 * ε : ℤ[ε]) ^ g * ε ^ t) = KhovanovArc.pieceValue g t := by
  change KhovanovB.counit ℤ _ = _
  rw [mul_pow, mul_assoc, ← pow_add, KhovanovArc.pieceValue]
  have h1 : ((2 : ℤ[ε]) ^ g) = algebraMap ℤ ℤ[ε] (2 ^ g) := by simp
  rw [h1, ← Algebra.smul_def, map_smul]
  rcases h : g + t with _ | _ | m
  · simp [KhovanovB.counit]
  · simp [KhovanovB.counit]
  · rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps]
    simp

variable {C C' K : Type*} [Fintype C] [Fintype C'] [Fintype K] [DecidableEq C'] [DecidableEq K]

/-- **The map of a surface on a labelling**, for Khovanov's Frobenius algebra. -/
theorem stateSum_pure (ι : C → K) (ο : C' → K) (g : K → ℕ) (ℓ : C → Bool) :
    FrobeniusAlgebra.stateSum ℤ ℤ[ε] ι ο g (LabelTensor.pure ℓ) =
      ∑ ℓ' : C' → Bool, (∏ k, KhovanovArc.pieceValue (g k)
        ((Finset.univ.filter fun x => ι x = k ∧ ℓ x = true).card +
          (Finset.univ.filter fun y => ο y = k ∧ ℓ' y = false).card)) • LabelTensor.pure ℓ' := by
  refine (FrobeniusAlgebra.stateSum_tprod ℤ ℤ[ε] _ _ sum_vec_tmul_vec ι ο g _).trans
    (Finset.sum_congr rfl fun ℓ' _ => congrArg (· • LabelTensor.pure ℓ') ?_)
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [handleElement_eq, prod_vec, prod_vec, mul_assoc, ← pow_add, counit_pow_mul_pow]
  simp [Finset.filter_filter]

/-- The tensor powers of Khovanov's algebra in the basis of the labellings. -/
def tensorPowerEquiv (C : Type*) [Fintype C] [DecidableEq C] :
    (⨂[ℤ] _ : C, ℤ[ε]) ≃ₗ[ℤ] ((C → Bool) → ℤ) where
  toFun x ℓ := LabelTensor.evalAt ℓ x
  map_add' x y := funext fun ℓ => map_add _ _ _
  map_smul' r x := funext fun ℓ => map_smul _ _ _
  invFun f := ∑ ℓ, f ℓ • LabelTensor.pure ℓ
  left_inv := LabelTensor.sum_evalAt_smul_pure
  right_inv f := funext fun ℓ => by
    simp only [map_sum, map_smul, LabelTensor.evalAt_pure]
    simp

/-- The rank of a tensor power of Khovanov's algebra. -/
theorem finrank_tensorPower (C : Type*) [Fintype C] :
    Module.finrank ℤ (⨂[ℤ] _ : C, ℤ[ε]) = 2 ^ Fintype.card C := by
  classical
  rw [(tensorPowerEquiv C).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
    Fintype.card_bool]

end Published2.ArcAlgebra
