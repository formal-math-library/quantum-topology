/-
The commutator of a quadratic generator with an element and its conjugate.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Module

/-!
# The commutator that exchanges two consecutive Jucys–Murphy elements

Let `T` be an element of an algebra with `T ^ 2 = (t - 1) T + t`, let `x` be any element and
`y = T x T`, and suppose that `x` and `y` commute. In the Hecke algebra this is the situation of
a generator `T` and two consecutive multiplicative Jucys–Murphy elements `x`, `y`
(`HeckeAlgebraB.jmMul_succ`). The commutator `Ψ = T x - x T` then exchanges `x` and `y` up to the
scalar `t`:

* `HeckeAlgebraB.conj_mul_commutator`: `y Ψ = t Ψ x`;
* `HeckeAlgebraB.commutator_mul_conj`: `Ψ y = t x Ψ`;
* `HeckeAlgebraB.smul_commutator_mul_self`: `t Ψ ^ 2 = (t ^ 2 x - y) (y - x)`.

So `Ψ` carries a joint eigenvector of `x` and `y` with eigenvalues `α` and `β` to a joint
eigenvector of `t x` and `y` with eigenvalues `β` and `t α`, and `t Ψ ^ 2` multiplies it by
`(t ^ 2 α - β) (β - α)`: `HeckeAlgebraB.mul_commutator_eigen`, for eigenvectors under
multiplication on the right. No other relation of the Hecke algebra is used.

The file also holds the value of a polynomial in `x` on an eigenvector of `x`
(`HeckeAlgebraB.aeval_mul_of_mul_eq_smul`, `HeckeAlgebraB.mul_aeval_of_mul_eq_smul`).
-/

namespace HeckeAlgebraB

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {t : k} {T x y : A}

/-- For `T ^ 2 = (t - 1) T + t` and `y = T x T`: `y T = (t - 1) y + t T x`. -/
theorem conj_mul_quadratic (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y) :
    y * T = (t - 1) • y + t • (T * x) := by
  rw [← hy, mul_assoc (T * x), hT]
  simp only [mul_add, mul_smul_comm, mul_one, mul_assoc]

/-- For `T ^ 2 = (t - 1) T + t` and `y = T x T`: `T y = (t - 1) y + t x T`. -/
theorem quadratic_mul_conj (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y) :
    T * y = (t - 1) • y + t • (x * T) := by
  rw [← hy, ← mul_assoc, ← mul_assoc, hT]
  simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc]

/-- For `T ^ 2 = (t - 1) T + t` and `y = T x T` commuting with `x`, the commutator
`Ψ = T x - x T` satisfies `y Ψ = t Ψ x`. -/
theorem conj_mul_commutator (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y)
    (hxy : x * y = y * x) : y * (T * x - x * T) = t • ((T * x - x * T) * x) := by
  have e : y * (T * x - x * T) = y * T * x - x * (y * T) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← hxy, mul_assoc x y T]
  rw [e, conj_mul_quadratic hT hy]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_assoc]
  rw [hxy]
  module

/-- For `T ^ 2 = (t - 1) T + t` and `y = T x T` commuting with `x`, the commutator
`Ψ = T x - x T` satisfies `Ψ y = t x Ψ`. -/
theorem commutator_mul_conj (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y)
    (hxy : x * y = y * x) : (T * x - x * T) * y = t • (x * (T * x - x * T)) := by
  have e : (T * x - x * T) * y = T * y * x - x * (T * y) := by
    rw [sub_mul, mul_assoc, mul_assoc, hxy, ← mul_assoc T y x]
  rw [e, quadratic_mul_conj hT hy]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, mul_assoc]
  rw [hxy]
  module

/-- For `T ^ 2 = (t - 1) T + t` and `y = T x T` commuting with `x`, the commutator
`Ψ = T x - x T` satisfies `t Ψ ^ 2 = (t ^ 2 x - y) (y - x)`. -/
theorem smul_commutator_mul_self (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y)
    (hxy : x * y = y * x) :
    t • ((T * x - x * T) * (T * x - x * T)) = (t ^ 2 • x - y) * (y - x) := by
  have e1 : T * x * (T * x) = y * x := by rw [← mul_assoc, hy]
  have e2 : x * T * (x * T) = x * y := by rw [mul_assoc, ← mul_assoc T, hy]
  have e3 : x * T * (T * x) = (t - 1) • (x * T * x) + t • (x * x) := by
    rw [mul_assoc, ← mul_assoc T, hT]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  have e4 : t • (T * x * (x * T)) = y * y - (t - 1) • (x * y * T) := by
    have h : y * y = T * x * (T * T) * x * T := by
      rw [← hy]
      simp only [mul_assoc]
    rw [h, hT, hxy, ← hy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, mul_assoc]
    module
  have e5 : x * y * T = (t - 1) • (x * y) + t • (x * T * x) := by
    rw [mul_assoc, conj_mul_quadratic hT hy]
    simp only [mul_add, mul_smul_comm, mul_assoc]
  have e : t • ((T * x - x * T) * (T * x - x * T)) =
      t • (T * x * (T * x)) - t • (T * x * (x * T)) - t • (x * T * (T * x)) +
        t • (x * T * (x * T)) := by
    simp only [mul_sub, sub_mul, smul_sub]
    module
  rw [e, e1, e2, e3, e4, e5]
  simp only [mul_sub, sub_mul, smul_mul_assoc, smul_add, smul_smul]
  rw [hxy]
  module

/-- **The commutator exchanges the eigenvalues.** For `T ^ 2 = (t - 1) T + t` and `y = T x T`
commuting with `x`, let `w x = α w` and `w y = β w` (multiplication on the right).
Then `u = w (T x - x T)` satisfies `t u x = β u` and `u y = t α u`, and
`t u (T x - x T) = (t ^ 2 α - β) (β - α) w`. -/
theorem mul_commutator_eigen (hT : T * T = (t - 1) • T + t • 1) (hy : T * x * T = y)
    (hxy : x * y = y * x) {w : A} {α β : k} (hx : w * x = α • w) (hyw : w * y = β • w) :
    t • (w * (T * x - x * T) * x) = β • (w * (T * x - x * T)) ∧
      w * (T * x - x * T) * y = (t * α) • (w * (T * x - x * T)) ∧
      t • (w * (T * x - x * T) * (T * x - x * T)) = ((t ^ 2 * α - β) * (β - α)) • w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_smul_comm, ← conj_mul_commutator hT hy hxy, ← mul_assoc, hyw,
      smul_mul_assoc]
  · rw [mul_assoc, commutator_mul_conj hT hy hxy, mul_smul_comm, ← mul_assoc, hx,
      smul_mul_assoc, smul_smul]
  · have h1 : w * (t ^ 2 • x - y) = (t ^ 2 * α - β) • w := by
      rw [mul_sub, mul_smul_comm, hx, hyw, sub_smul, smul_smul]
    have h2 : w * (y - x) = (β - α) • w := by rw [mul_sub, hx, hyw, sub_smul]
    rw [mul_assoc, ← mul_smul_comm, smul_commutator_mul_self hT hy hxy, ← mul_assoc, h1,
      smul_mul_assoc, h2, smul_smul]

/-- A polynomial in `x` multiplies an eigenvector of the left multiplication by `x` by its
value at the eigenvalue. -/
theorem aeval_mul_of_mul_eq_smul {u : A} {c : k} (h : x * u = c • u) (P : Polynomial k) :
    Polynomial.aeval x P * u = P.eval c • u := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, add_mul, hp, hp', Polynomial.eval_add, add_smul]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul]
    congr 1
    induction j with
    | zero => rw [pow_zero, pow_zero, one_mul, one_smul]
    | succ j ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm]

/-- A polynomial in `x` multiplies an eigenvector of the right multiplication by `x` by its
value at the eigenvalue. -/
theorem mul_aeval_of_mul_eq_smul {u : A} {c : k} (h : u * x = c • u) (P : Polynomial k) :
    u * Polynomial.aeval x P = P.eval c • u := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, mul_add, hp, hp', Polynomial.eval_add, add_smul]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_smul]
    congr 1
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
    | succ j ih => rw [pow_succ', ← mul_assoc, h, smul_mul_assoc, ih, smul_smul, pow_succ']

end HeckeAlgebraB
