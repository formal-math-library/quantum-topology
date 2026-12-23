/-
The diagonal coaction on a tensor product of Poisson comodule algebras.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Canon.RingTheory.Poisson.TensorProduct

/-!
# The diagonal Hamiltonian action on a product

If coactions on `A` and `B` preserve the brackets then so does the diagonal coaction on `A ⊗ B`
with the tensor product bracket, and the sum of two comoments is a comoment for it.

## Main results

* `RightComodule.IsAlgebraCoaction.tensor_coact_bracket`: the diagonal coaction preserves the
  bracket of the tensor product.
* `RightComodule.IsAlgebraCoaction.bracket_comoment_tensor`: the sum of comoments.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule.IsAlgebraCoaction

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {P : RightComodule k H A} {Q : RightComodule k H B}

set_option maxHeartbeats 400000 in
-- four inductions on tensors, one inside the other
/-- The diagonal coaction preserves the bracket of the tensor product. -/
theorem tensor_coact_bracket (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    (brA : PoissonAlgebra k A) (brB : PoissonAlgebra k B)
    (hA : ∀ a c, P.coact (brA.bracket a c) =
      TensorProduct.map (TensorProduct.lift brA.bracket) (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k A H A H (P.coact a ⊗ₜ P.coact c)))
    (hB : ∀ b d, Q.coact (brB.bracket b d) =
      TensorProduct.map (TensorProduct.lift brB.bracket) (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k B H B H (Q.coact b ⊗ₜ Q.coact d)))
    (x y : A ⊗[k] B) :
    (hP.tensor hQ).coact ((brA.tensorProduct brB).bracket x y) =
      TensorProduct.map (TensorProduct.lift (brA.tensorProduct brB).bracket)
        (LinearMap.mul' k H) (TensorProduct.tensorTensorTensorComm k (A ⊗[k] B) H (A ⊗[k] B) H
          ((hP.tensor hQ).coact x ⊗ₜ (hP.tensor hQ).coact y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_tmul, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    | tmul c d =>
      rw [show (brA.tensorProduct brB).bracket (a ⊗ₜ b) (c ⊗ₜ d) =
          brA.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ brB.bracket b d from
        PoissonAlgebra.tensorProductBracket_tmul brA brB a c b d]
      simp only [map_add, tensor_coact_tmul, hP.coact_mul, hQ.coact_mul, hA, hB]
      generalize P.coact a = z, P.coact c = z', Q.coact b = w, Q.coact d = w'
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
        simp only [add_tmul, map_add, add_mul] at hp hq ⊢
        linear_combination (norm := abel) hp + hq
      | tmul a₀ a₁ =>
        induction z' using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq =>
          simp only [tmul_add, map_add, add_mul, mul_add] at hp hq ⊢
          linear_combination (norm := abel) hp + hq
        | tmul c₀ c₁ =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq =>
            simp only [add_tmul, map_add, add_mul, mul_add] at hp hq ⊢
            linear_combination (norm := abel) hp + hq
          | tmul b₀ b₁ =>
            induction w' using TensorProduct.induction_on with
            | zero => simp
            | add p q hp hq =>
              simp only [tmul_add, map_add, mul_add] at hp hq ⊢
              linear_combination (norm := abel) hp + hq
            | tmul d₀ d₁ =>
              simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
                TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
                TensorProduct.lift.tmul, LinearMap.mul'_apply, AlgHom.coe_id, id_eq,
                Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
                one_mul, mul_one, add_tmul]
              congr 2 <;> ring

/-- The sum of two comoments generates the diagonal infinitesimal action. -/
theorem bracket_comoment_tensor (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    (brA : PoissonAlgebra k A) (brB : PoissonAlgebra k B) {ξ : H →ₗ[k] k}
    (hξ : IsPointDerivation ξ) {m : A} {n : B}
    (hm : ∀ a, brA.bracket m a = P.infinitesimal ξ a)
    (hn : ∀ b, brB.bracket n b = Q.infinitesimal ξ b) (x : A ⊗[k] B) :
    (brA.tensorProduct brB).bracket (m ⊗ₜ 1 + 1 ⊗ₜ n) x =
      (hP.tensor hQ).infinitesimal ξ x := by
  have oneA : ∀ a, brA.bracket 1 a = 0 := fun a ↦ by
    simpa using brA.bracket_skew_and_leibniz.2 1 1 a
  have oneB : ∀ b, brB.bracket 1 b = 0 := fun b ↦ by
    simpa using brB.bracket_skew_and_leibniz.2 1 1 b
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    generalize m ⊗ₜ[k] (1 : B) + (1 : A) ⊗ₜ[k] n = u at hx hy ⊢
    simp only [map_add, hx, hy]
  | tmul a b =>
    rw [hP.infinitesimal_tensor_tmul hQ hξ, map_add, LinearMap.add_apply,
      show (brA.tensorProduct brB).bracket (m ⊗ₜ 1) (a ⊗ₜ b) = _ from
        PoissonAlgebra.tensorProductBracket_tmul brA brB m a 1 b,
      show (brA.tensorProduct brB).bracket (1 ⊗ₜ n) (a ⊗ₜ b) = _ from
        PoissonAlgebra.tensorProductBracket_tmul brA brB 1 a n b]
    simp [hm, hn, oneA, oneB]

end RightComodule.IsAlgebraCoaction
