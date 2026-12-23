/-
Criteria for a subalgebra of a Hopf algebra to be normal.
-/
import Canon.Hopf.NormalSubalgebra
import Canon.Lemmas.Hopf.Adjoint

/-!
# Normal subalgebras: criteria

* `Hopf.adjointRightAux`: the linear map `a ⊗ b ↦ S a * y * b`, whose value at `Δ x` is the
  right adjoint action of `x` on `y`.
* `Hopf.adjointRight_mul_left`: the right adjoint action of a product.
* `Hopf.adjointAux_mem`, `Hopf.adjointRightAux_mem`: on the tensor square of a subalgebra stable
  under the antipode the auxiliary maps take values in the subalgebra.
* `Hopf.isNormalSubalgebra_of_adjoin_eq_top`: normality is tested on generators of the Hopf
  algebra.
-/

open HopfAlgebra
open scoped TensorProduct

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

variable (R) in
/-- The linear map `a ⊗ b ↦ S a * y * b`, whose value at the coproduct of `x` is the right
adjoint action of `x` on `y`. -/
noncomputable def adjointRightAux (y : A) : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y ∘ₗ antipode R) LinearMap.id

/-- The auxiliary map on pure tensors. -/
@[simp]
theorem adjointRightAux_tmul (y a b : A) :
    adjointRightAux R y (a ⊗ₜ[R] b) = antipode R a * y * b := by
  simp [adjointRightAux]

/-- The right adjoint action is the auxiliary map evaluated at the coproduct. -/
theorem adjointRight_apply (x y : A) :
    adjointRight R x y = adjointRightAux R y (Coalgebra.comul x) := rfl

/-- The auxiliary map at a fixed tensor is additive in `y`. -/
theorem adjointRightAux_add (y y' : A) (t : A ⊗[R] A) :
    adjointRightAux R (y + y') t = adjointRightAux R y t + adjointRightAux R y' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht']; abel
  | tmul a b => simp [mul_add, add_mul]

/-- The auxiliary map at a fixed tensor is `0` at `y = 0`. -/
theorem adjointRightAux_zero (t : A ⊗[R] A) : adjointRightAux R (0 : A) t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [map_add, ht, ht', add_zero]
  | tmul a b => simp

/-- The auxiliary map turns products of tensors into iterated actions. -/
theorem adjointRightAux_mul (y : A) (s t : A ⊗[R] A) :
    adjointRightAux R y (s * t) = adjointRightAux R (adjointRightAux R y s) t := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, adjointRightAux_zero]
  | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', adjointRightAux_add]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht']
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- The right adjoint action of a product: first `x`, then `x'`. -/
theorem adjointRight_mul_left (x x' y : A) :
    adjointRight R (x * x') y = adjointRight R x' (adjointRight R x y) := by
  rw [adjointRight_apply, Bialgebra.comul_mul, adjointRightAux_mul, ← adjointRight_apply,
    ← adjointRight_apply]

/-- The unit acts trivially from the right. -/
theorem adjointRight_one_left (y : A) : adjointRight R (1 : A) y = y := by
  rw [adjointRight_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    adjointRightAux_tmul]
  simp

variable {K : Subalgebra R A}

/-- On the tensor square of a subalgebra stable under the antipode the map `a ⊗ b ↦ a y S b`
takes values in the subalgebra, for `y` in it. -/
theorem adjointAux_mem (hS : ∀ x ∈ K, antipode R x ∈ K) {y : A} (hy : y ∈ K) {t : A ⊗[R] A}
    (ht : t ∈ (Algebra.TensorProduct.map K.val K.val).range) : adjointAux R y t ∈ K := by
  obtain ⟨u, rfl⟩ := ht
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simpa only [map_add] using K.add_mem hu hu'
  | tmul a b =>
    simpa using K.mul_mem (K.mul_mem a.2 hy) (hS _ b.2)

/-- On the tensor square of a subalgebra stable under the antipode the map `a ⊗ b ↦ S a y b`
takes values in the subalgebra, for `y` in it. -/
theorem adjointRightAux_mem (hS : ∀ x ∈ K, antipode R x ∈ K) {y : A} (hy : y ∈ K)
    {t : A ⊗[R] A} (ht : t ∈ (Algebra.TensorProduct.map K.val K.val).range) :
    adjointRightAux R y t ∈ K := by
  obtain ⟨u, rfl⟩ := ht
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simpa only [map_add] using K.add_mem hu hu'
  | tmul a b =>
    simpa using K.mul_mem (K.mul_mem (hS _ a.2) hy) b.2

/-- A subalgebra is normal as soon as both adjoint actions of a generating set of the Hopf
algebra stabilise it. -/
theorem isNormalSubalgebra_of_adjoin_eq_top {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ K, adjoint R x y ∈ K ∧ adjointRight R x y ∈ K) :
    IsNormalSubalgebra K := by
  intro x
  have hx : x ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r =>
    intro y hy
    constructor
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, adjoint_one_left]
      exact K.smul_mem hy r
    · rw [adjointRight_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
        ← adjointRight_apply, adjointRight_one_left]
      exact K.smul_mem hy r
  | add a b _ _ ha hb =>
    intro y hy
    constructor
    · rw [map_add, LinearMap.add_apply]
      exact K.add_mem (ha y hy).1 (hb y hy).1
    · rw [adjointRight_apply, map_add, map_add]
      exact K.add_mem (ha y hy).2 (hb y hy).2
  | mul a b _ _ ha hb =>
    intro y hy
    constructor
    · rw [adjoint_mul_left]
      exact (ha _ (hb y hy).1).1
    · rw [adjointRight_mul_left]
      exact (hb _ (ha y hy).2).2

end Hopf
