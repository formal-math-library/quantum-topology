import Canon.ClassicalLanglands.AdjointComodule
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.Comodule.Dimension
import Canon.Published3.Comodule.Character
import Canon.QuantumGroup.OqSL.VectorComodule
import Mathlib.LinearAlgebra.Trace

/-!
# Characters of comodules as traces

A linear form on the coalgebra takes on the character of a comodule the trace of its action.  So the
character is the sum of the diagonal coefficients in every basis, and it is compatible with maps of
coalgebras.  The character of a tensor product is the product of the characters.
-/

namespace Published3

universe u v

open CategoryTheory TensorProduct

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
  (M : FDComod k A)

/-- A linear form on the coalgebra takes on the sum of the diagonal coefficients in a basis the
trace of its action. -/
theorem apply_sum_comoduleCoefficient {ι : Type*} [Fintype ι] (b : Module.Basis ι k M)
    (ψ : A →ₗ[k] k) :
    ψ (∑ i, comoduleCoefficient M (b.coord i) (b i)) =
      LinearMap.trace k M (FDComod.act ψ M) := by
  classical
  rw [map_sum, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact (FDComod.apply_act M (b.coord i) ψ (b i)).symm

/-- A linear form on the coalgebra takes on the character the trace of its action. -/
theorem apply_comoduleCharacter (ψ : A →ₗ[k] k) :
    ψ (comoduleCharacter M) = LinearMap.trace k M (FDComod.act ψ M) :=
  apply_sum_comoduleCoefficient M (Module.finBasis k M) ψ

/-- The character is the sum of the diagonal coefficients in any basis. -/
theorem comoduleCharacter_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    comoduleCharacter M = ∑ i, comoduleCoefficient M (b.coord i) (b i) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ψ
  rw [map_sub, apply_comoduleCharacter, apply_sum_comoduleCoefficient, sub_self]

/-- A map of coalgebras sends the coefficients of a comodule to those of the comodule over the
target. -/
theorem comoduleCoefficient_restrict {B : Type v} [AddCommGroup B] [Module k B] [Coalgebra k B]
    (f : A →ₗc[k] B) (φ : Module.Dual k M) (v : M) :
    comoduleCoefficient (M.restrict f) φ v = f (comoduleCoefficient M φ v) := by
  change TensorProduct.lid k B (φ.rTensor B (f.toLinearMap.lTensor M (M.coact v))) =
    f.toLinearMap (TensorProduct.lid k A (φ.rTensor A (M.coact v)))
  induction M.coact v with
  | zero => simp only [map_zero]
  | tmul m a => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A map of coalgebras sends the character of a comodule to that of the comodule over the
target. -/
theorem comoduleCharacter_restrict {B : Type v} [AddCommGroup B] [Module k B] [Coalgebra k B]
    (f : A →ₗc[k] B) : comoduleCharacter (M.restrict f) = f (comoduleCharacter M) := by
  rw [comoduleCharacter_eq_sum _ (Module.finBasis k M : Module.Basis _ k M), comoduleCharacter,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => comoduleCoefficient_restrict M f _ _

/-- Isomorphic comodules have the same character. -/
theorem comoduleCharacter_congr {M N : FDComod k A} (e : M ≅ N) :
    comoduleCharacter M = comoduleCharacter N := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ψ
  have h : FDComod.act ψ N = (FDComod.linearEquivOfIso e).conj (FDComod.act ψ M) :=
    LinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := (FDComod.linearEquivOfIso e).surjective w
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact (LinearMap.congr_fun (FDComod.act_comm ψ e.hom) v).symm
  rw [map_sub, apply_comoduleCharacter, apply_comoduleCharacter, h, LinearMap.trace_conj', sub_self]

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] (M N : FDComod k A)

/-- The coefficient of a tensor product of forms and vectors is the product of the coefficients. -/
theorem comoduleCoefficient_tensor (φ : Module.Dual k M) (ψ : Module.Dual k N) (v : M) (w : N) :
    comoduleCoefficient (FDComod.tensorObj M N)
        (TensorProduct.lid k k ∘ₗ TensorProduct.map φ ψ) (v ⊗ₜ[k] w) =
      comoduleCoefficient M φ v * comoduleCoefficient N ψ w := by
  have h (s : M ⊗[k] A) (t : N ⊗[k] A) : TensorProduct.lid k A
      ((TensorProduct.lid k k ∘ₗ TensorProduct.map φ ψ).rTensor A
        (FDComod.mulTensor k M N A (s ⊗ₜ t))) =
      TensorProduct.lid k A (φ.rTensor A s) * TensorProduct.lid k A (ψ.rTensor A t) := by
    induction s with
    | zero => simp
    | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs', add_mul]
    | tmul m a =>
      induction t with
      | zero => simp
      | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht', mul_add]
      | tmul n b =>
        simp only [FDComod.mulTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul,
          smul_mul_smul_comm]
  exact h _ _

/-- The character of a tensor product is the product of the characters. -/
theorem comoduleCharacter_tensor :
    comoduleCharacter (FDComod.tensorObj M N) = comoduleCharacter M * comoduleCharacter N := by
  let b := Module.finBasis k M
  let c := Module.finBasis k N
  rw [comoduleCharacter_eq_sum _ (b.tensorProduct c : Module.Basis _ k (M ⊗[k] N)),
    comoduleCharacter_eq_sum M b, comoduleCharacter_eq_sum N c, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (b.tensorProduct c).coord (i, j) =
      (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map (b.coord i) (c.coord j) :=
    TensorProduct.ext' fun v w => by
      simp [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  rw [← comoduleCoefficient_tensor, h, Module.Basis.tensorProduct_apply]

end Bialgebra

/-- The coefficients of the vector comodule of `O_q(SL_n)` are its generators. -/
theorem comoduleCoefficient_vectorComodule {k : Type u} [Field k] (q : kˣ) (n : ℕ) (i j : Fin n) :
    comoduleCoefficient (_root_.QuantumGroup.OqSL.vectorComodule q n) (LinearMap.proj i)
      (Pi.single j 1 : Fin n → k) = _root_.QuantumGroup.OqSL.x i j := by
  rw [comoduleCoefficient, _root_.QuantumGroup.OqSL.vectorComodule_coact,
    _root_.QuantumGroup.OqSL.vectorCoact_single]
  simp [Pi.single_apply]

/-- The character of the vector comodule of `O_q(SL_n)` is the sum of the diagonal generators. -/
theorem comoduleCharacter_vectorComodule {k : Type u} [Field k] (q : kˣ) (n : ℕ) :
    comoduleCharacter (_root_.QuantumGroup.OqSL.vectorComodule q n) =
      ∑ i, _root_.QuantumGroup.OqSL.x i i := by
  rw [comoduleCharacter_eq_sum _ (Pi.basisFun k (Fin n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← comoduleCoefficient_vectorComodule q n i i, Pi.basisFun_apply]
  rfl

end Published3
