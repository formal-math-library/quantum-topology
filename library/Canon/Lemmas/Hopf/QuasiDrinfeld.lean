/-
The expression `∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` of the Drinfel'd element of a quasi-Hopf algebra:
its value in a Hopf algebra and on function algebras of finite sets.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.FunAlg

/-!
# The Drinfel'd element of a quasi-Hopf algebra: two computations

In a quasi-Hopf algebra with antipode `(S, α, β)`, inverse associator `ϕ = ∑ ϕ¹ ⊗ ϕ² ⊗ ϕ³` and
R-matrix `R = ∑ r¹ ⊗ r²`, the Drinfel'd element is `∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹`. This file
evaluates that expression, written with `Hopf.mulInsertTwo`, in two cases.

* In a Hopf algebra, with `ϕ = 1` and `α = β = 1`, it is Drinfel'd's `∑ S(r²) r¹`
  (`Hopf.drinfeld_antipode_one`).
* On the algebra of functions on a finite set, with `S` the pullback along a map `σ` and
  tensors given by their values, its value at `g` is
  `ϕ(g, σ g, σ (σ g)) β(σ g) r(g, σ g) α(g)` (`Hopf.FunAlg.drinfeld_apply`).

It also records that `R⁻¹ (R⁻¹)'` is the inverse of `R' R` for an invertible two-tensor `R`,
the prime being the flip (`Hopf.inverse_mul_comm_inverse`).
-/

namespace Hopf

open TensorProduct

universe u v

section Hopf

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `∑ S(r²) r¹`, written with `mulInsertTwo`, is the Drinfel'd element of the two-tensor. -/
theorem mulInsertTwo_antipode_comm (X : A ⊗[k] A) :
    mulInsertTwo (HopfAlgebra.antipode k) 1 LinearMap.id (TensorProduct.comm k A A X) =
      drinfeldElement k X := by
  induction X with
  | zero => simp [drinfeldElement]
  | tmul a b => simp [drinfeldElement]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; simp [drinfeldElement]

/-- In a Hopf algebra, with `ϕ = 1` and `α = β = 1`, the expression
`∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` is Drinfel'd's `∑ S(r²) r¹`. -/
theorem drinfeld_antipode_one (R : A ⊗[k] A) :
    mulInsertTwo (HopfAlgebra.antipode k)
      (mulInsertTwo (HopfAlgebra.antipode k) 1 LinearMap.id (TensorProduct.comm k A A R))
      LinearMap.id (TensorProduct.comm k A A
        ((mulInsertTwo LinearMap.id 1 (HopfAlgebra.antipode k)).lTensor A
          (TensorProduct.assoc k A A A 1))) = drinfeldElement k R := by
  rw [mulInsertTwo_antipode_comm, Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
  simp

/-- For an invertible two-tensor `R`, the product `R⁻¹ (R⁻¹)'` of the inverse and its flip is
the inverse of `R' R`. -/
theorem inverse_mul_comm_inverse {R : A ⊗[k] A} (hR : IsUnit R) :
    Ring.inverse R * TensorProduct.comm k A A (Ring.inverse R) =
      Ring.inverse (TensorProduct.comm k A A R * R) := by
  obtain ⟨U, rfl⟩ := hR
  have h : TensorProduct.comm k A A (U : A ⊗[k] A) =
      ↑(Units.map (Algebra.TensorProduct.comm k A A).toAlgHom.toMonoidHom U) := rfl
  have h' : TensorProduct.comm k A A ((U⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) =
      ↑(Units.map (Algebra.TensorProduct.comm k A A).toAlgHom.toMonoidHom U)⁻¹ := rfl
  rw [Ring.inverse_unit, h, h', ← Units.val_mul, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev]

end Hopf

namespace FunAlg

variable {k : Type u} [CommRing k] {M : Type v}

/-- Evaluating a flipped two-fold tensor evaluates the tensor at the exchanged points. -/
theorem evalTwo_comm (a b : M) (x : (M → k) ⊗[k] (M → k)) :
    evalTwo k a b (TensorProduct.comm k (M → k) (M → k) x) = evalTwo k b a x := by
  induction x with
  | zero => simp
  | tmul f h => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- The evaluations of `∑ ϕ¹ ⊗ ϕ² β S(ϕ³)`, where `S` is the pullback along `σ`. -/
theorem evalTwo_lTensor_mulInsertTwo_assoc (σ : M → M) (β : M → k) (a b : M)
    (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalTwo k a b ((mulInsertTwo LinearMap.id β (pull k σ).toLinearMap).lTensor
      (M → k) (TensorProduct.assoc k (M → k) (M → k) (M → k) x)) =
      evalThree k a b (σ b) x * β b := by
  induction x with
  | zero => simp
  | tmul t h =>
    induction t with
    | zero => simp
    | tmul f f' => simp; ring
    | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

variable [Fintype M] [DecidableEq M]

/-- The values of `∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` for tensors given by their values and `S` the
pullback along `σ`: at `g` it is `ϕ(g, σ g, σ (σ g)) β(σ g) r(g, σ g) α(g)`. -/
theorem drinfeld_apply (σ : M → M) (α β : M → k) (ϕ : M → M → M → k) (r : M → M → k) (g : M) :
    mulInsertTwo (pull k σ).toLinearMap
      (mulInsertTwo (pull k σ).toLinearMap α LinearMap.id
        (TensorProduct.comm k (M → k) (M → k) (tensorTwo r))) LinearMap.id
      (TensorProduct.comm k (M → k) (M → k)
        ((mulInsertTwo LinearMap.id β (pull k σ).toLinearMap).lTensor (M → k)
          (TensorProduct.assoc k (M → k) (M → k) (M → k) (tensorThree ϕ)))) g =
      ϕ g (σ g) (σ (σ g)) * β (σ g) * r g (σ g) * α g := by
  rw [id_eq_pull, mulInsertTwo_pull_apply, mulInsertTwo_pull_apply, evalTwo_comm, evalTwo_comm,
    ← id_eq_pull, evalTwo_lTensor_mulInsertTwo_assoc]
  simp
  ring

end FunAlg

end Hopf
