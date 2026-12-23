/-
The rules for the right Fox derivatives of the group ring of a free group.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Published3.GroupTheory.RightFoxDerivative

/-!
# Rules for the right Fox derivatives

* `Published3.rightFoxDerivative_mul`: the product rule `∂(u v) = (∂u) v + ε(u) ∂v`.
* `Published3.rightFoxDerivative_of_of`: the values on the generators.
* `Published3.eq_rightFoxDerivative_of_mul`: the product rule and these values determine the right
  Fox derivative.
-/

namespace Published3

variable {α : Type*}

theorem reverseWord_one : reverseWord (1 : FreeGroup α) = 1 := by simp [reverseWord]

theorem reverseWord_mul (u v : FreeGroup α) :
    reverseWord (u * v) = reverseWord v * reverseWord u := by
  simp [reverseWord]

theorem reverseWord_of (a : α) : reverseWord (FreeGroup.of a) = FreeGroup.of a := by
  simp [reverseWord]

theorem reverseWord_reverseWord (w : FreeGroup α) : reverseWord (reverseWord w) = w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [reverseWord]
  | of a => simp [reverseWord]
  | inv_of a _ => simp [reverseWord]
  | mul u v hu hv => rw [reverseWord_mul, reverseWord_mul, hu, hv]

/-- The reversal of words on the group ring is an anti-automorphism. -/
theorem mapDomainLinearMap_reverseWord_mul (x y : MonoidAlgebra ℤ (FreeGroup α)) :
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord (x * y) =
      MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord y *
        MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord x := by
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    induction y using MonoidAlgebra.induction_on with
    | of v => simp [MonoidAlgebra.of_apply, reverseWord_mul]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, add_mul]
    | smul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, smul_mul_assoc]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, mul_add]
  | smul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, mul_smul_comm]

/-- The reversal of words on the group ring is an involution. -/
theorem mapDomainLinearMap_reverseWord_self (x : MonoidAlgebra ℤ (FreeGroup α)) :
    MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of u => simp [MonoidAlgebra.of_apply, reverseWord_reverseWord]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]

/-- The reversal of words keeps the sum of the coefficients. -/
theorem sum_coeff_reverseWord (x : MonoidAlgebra ℤ (FreeGroup α)) :
    ((MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord x).coeff.sum fun _ c => c) =
      x.coeff.sum fun _ c => c := by
  induction x using MonoidAlgebra.induction_on with
  | of u => simp [MonoidAlgebra.of_apply]
  | add a b ha hb => rw [map_add, FreeGroup.sum_coeff_add, FreeGroup.sum_coeff_add, ha, hb]
  | smul r a ha => rw [map_smul, FreeGroup.sum_coeff_smul, FreeGroup.sum_coeff_smul, ha]

variable [DecidableEq α]

/-- The right Fox derivative is the mirror image of the left one. -/
theorem rightFoxDerivative_apply (j : α) (u : MonoidAlgebra ℤ (FreeGroup α)) :
    rightFoxDerivative j u = MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord u)) := rfl

/-- The product rule of the right Fox derivatives: `∂(u v) = (∂u) v + ε(u) ∂v`, where `ε` is the sum
of the coefficients. -/
theorem rightFoxDerivative_mul (j : α) (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    rightFoxDerivative j (u * v) =
      rightFoxDerivative j u * v + (u.coeff.sum fun _ c => c) • rightFoxDerivative j v := by
  rw [rightFoxDerivative_apply, mapDomainLinearMap_reverseWord_mul, FreeGroup.foxDerivative_mul,
    sum_coeff_reverseWord, map_add, map_smul, mapDomainLinearMap_reverseWord_mul,
    mapDomainLinearMap_reverseWord_self, add_comm]
  rfl

/-- The right Fox derivatives of the generators. -/
theorem rightFoxDerivative_of_of (j a : α) :
    rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) =
      if a = j then 1 else 0 := by
  have h : MonoidAlgebra.mapDomainLinearMap ℤ ℤ reverseWord
      (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) =
      MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a) := by
    simp [MonoidAlgebra.of_apply, reverseWord_of]
  rw [rightFoxDerivative_apply, h, FreeGroup.foxDerivative_of_of]
  split_ifs
  · simp [MonoidAlgebra.one_def, reverseWord_one]
  · exact map_zero _

/-- The product rule on group elements: `∂(u v) = (∂u) v + ∂v`. -/
theorem rightFoxDerivative_of_mul (j : α) (u v : FreeGroup α) :
    rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) u) *
          MonoidAlgebra.of ℤ (FreeGroup α) v +
        rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) v) := by
  rw [map_mul, rightFoxDerivative_mul, FreeGroup.sum_coeff_of, one_smul]

/-- The right Fox derivative of an inverse: `∂(u⁻¹) = -(∂u) u⁻¹`. -/
theorem rightFoxDerivative_of_inv (j : α) (u : FreeGroup α) :
    rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) u) *
        MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) := by
  have h1 := rightFoxDerivative_of_mul j (1 : FreeGroup α) 1
  rw [mul_one, map_one, mul_one, left_eq_add] at h1
  have h := rightFoxDerivative_of_mul j u u⁻¹
  rw [mul_inv_cancel, map_one, h1] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- A linear map that satisfies the product rule `D(u v) = (D u) v + D v` on group elements and
takes the values `δ_{aj}` on the generators is the right Fox derivative. -/
theorem eq_rightFoxDerivative_of_mul (j : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hmul : ∀ u v : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      D (MonoidAlgebra.of ℤ (FreeGroup α) u) * MonoidAlgebra.of ℤ (FreeGroup α) v +
        D (MonoidAlgebra.of ℤ (FreeGroup α) v))
    (hof : ∀ a, D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) = if a = j then 1 else 0) :
    D = rightFoxDerivative j := by
  have h1 : D (MonoidAlgebra.of ℤ (FreeGroup α) 1) = 0 := by
    have h := hmul 1 1
    rwa [mul_one, map_one, mul_one, left_eq_add] at h
  have h1' : rightFoxDerivative j (MonoidAlgebra.of ℤ (FreeGroup α) 1) = 0 := by
    have h := rightFoxDerivative_of_mul j (1 : FreeGroup α) 1
    rwa [mul_one, map_one, mul_one, left_eq_add] at h
  have hinv : ∀ u : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(D (MonoidAlgebra.of ℤ (FreeGroup α) u) * MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) :=
    fun u => by
    have h := hmul u u⁻¹
    rw [mul_inv_cancel, h1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  refine LinearMap.ext fun u => ?_
  induction u using MonoidAlgebra.induction_on with
  | of w =>
    induction w using FreeGroup.induction_on with
    | C1 => rw [h1, h1']
    | of a => rw [hof, rightFoxDerivative_of_of]
    | inv_of a ih => rw [hinv, rightFoxDerivative_of_inv, ih]
    | mul x y ihx ihy => rw [hmul, rightFoxDerivative_of_mul, ihx, ihy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

end Published3
