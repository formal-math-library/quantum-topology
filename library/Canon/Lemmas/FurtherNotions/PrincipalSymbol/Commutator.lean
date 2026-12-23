import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Iterated commutators of a differential operator with functions

For an operator `P` of order at most `p` on a commutative algebra `A` the iterated commutator
`σ_p(P)(f₁, …, f_p) = [… [[P, f₁], f₂] …, f_p]` has order zero, so it is a function. It is a
derivation in the first argument, its value at a point depends on the differentials of the `fᵢ`
alone, and it vanishes for all `f₁, …, f_p` only when `P` has order less than `p`. In characteristic
zero the functions `(1 / p!) σ_p(P)(f, …, f)` are multiplicative in `P` and determine `σ_p(P)`.

## Main results

* `FurtherNotions.PrincipalSymbol.commutatorForm`: the function `σ_p(P)(f₁, …, f_p)`.
* `FurtherNotions.PrincipalSymbol.apply_commutatorForm_congr`: the dependence on differentials.
* `FurtherNotions.PrincipalSymbol.isDifferentialOperatorLE_of_symbolAlong_eq_zero`: the order drops
  when the functions `(1 / p!) σ_p(P)(f, …, f)` vanish.
* `FurtherNotions.PrincipalSymbol.symbolAlong_mul`: symbols are multiplicative.
-/

namespace FurtherNotions.PrincipalSymbol

open DerivedGeometry

section Ring

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

variable (k A) in
/-- The commutator `P ↦ [P, f]` with a function, linear in both arguments. -/
def commutatorWith : A →ₗ[k] Module.End k (Module.End k A) :=
  LinearMap.mk₂ k (fun f P => scalarCommutator P f)
    (fun f g P => LinearMap.ext fun x => by
      simp only [scalarCommutator_apply, LinearMap.add_apply, smul_eq_mul, add_mul, map_add]
      ring)
    (fun c f P => LinearMap.ext fun x => by simp [smul_sub])
    (fun f P Q => LinearMap.ext fun x => by
      simp only [scalarCommutator_apply, LinearMap.add_apply, smul_eq_mul, mul_add]
      ring)
    (fun c f P => LinearMap.ext fun x => by simp [smul_sub])

/-- The commutator of `P` with `f` sends `x` to `P (f x) - f P x`. -/
@[simp]
theorem commutatorWith_apply (f : A) (P : Module.End k A) (x : A) :
    commutatorWith k A f P x = P (f * x) - f * P x :=
  rfl

/-- The commutator with a function is the one by which the order of an operator is defined. -/
theorem commutatorWith_eq_scalarCommutator (f : A) (P : Module.End k A) :
    commutatorWith k A f P = scalarCommutator P f :=
  rfl

/-- The commutators with two functions can be taken in either order. -/
theorem commutatorWith_commute (f g : A) :
    Commute (commutatorWith k A f) (commutatorWith k A g) := by
  refine LinearMap.ext fun P => LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, commutatorWith_apply, mul_left_comm f g]
  ring

/-- The function `σ_p(P)(f₁, …, f_p) = [… [[P, f₁], f₂] …, f_p]` of an operator `P` of order at
most `p`: the iterated commutator has order zero and is the multiplication by its value at `1`. -/
def commutatorForm : ∀ p : ℕ, Module.End k A → (Fin p → A) → A
  | 0, P, _ => P 1
  | p + 1, P, f => commutatorForm p (commutatorWith k A (f 0) P) (Fin.tail f)

/-- The iterated commutator is additive in the operator. -/
theorem commutatorForm_add (p : ℕ) (P Q : Module.End k A) (f : Fin p → A) :
    commutatorForm p (P + Q) f = commutatorForm p P f + commutatorForm p Q f := by
  induction p generalizing P Q with
  | zero => rfl
  | succ p ih => rw [commutatorForm, map_add, ih, commutatorForm, commutatorForm]

/-- A function is a factor of the iterated commutators. -/
theorem commutatorForm_lsmul_mul (p : ℕ) (a : A) (P : Module.End k A) (f : Fin p → A) :
    commutatorForm p (Algebra.lsmul k k A a * P) f = a * commutatorForm p P f := by
  induction p generalizing P with
  | zero => rfl
  | succ p ih =>
    rw [commutatorForm, commutatorForm, ← ih]
    congr 1
    ext x
    simp only [commutatorWith_apply, Module.End.mul_apply, Algebra.lsmul_coe, smul_eq_mul]
    ring

/-- A function on the right is a factor of the iterated commutators of length the order. -/
theorem commutatorForm_mul_lsmul {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A p P) (a : A) (f : Fin p → A) :
    commutatorForm p (P * Algebra.lsmul k k A a) f = a * commutatorForm p P f := by
  induction p generalizing P with
  | zero => exact hP a 1
  | succ p ih =>
    refine Eq.trans (congrArg (fun Q => commutatorForm p Q _) ?_) (ih (hP (f 0)) _)
    ext x
    simp only [commutatorWith_apply, Module.End.mul_apply, Algebra.lsmul_coe, smul_eq_mul,
      mul_left_comm a, scalarCommutator_apply]

/-- The iterated commutator `a ↦ σ_{p+1}(P)(a, f₁, …, f_p)` is a derivation. -/
def commutatorDerivation {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A (p + 1) P) (f : Fin p → A) : Derivation k A A :=
  Derivation.mk'
    { toFun := fun a => commutatorForm p (commutatorWith k A a P) f
      map_add' := fun a b => by rw [map_add, LinearMap.add_apply, commutatorForm_add]
      map_smul' := fun c a => by
        rw [map_smul, RingHom.id_apply, Algebra.smul_def c (commutatorForm _ _ _),
          ← commutatorForm_lsmul_mul]
        congr 1
        ext x
        simp }
    fun a b => by
      refine Eq.trans ?_ (congrArg₂ (· + ·) (commutatorForm_lsmul_mul p a _ f)
        (commutatorForm_mul_lsmul (hP a) b f))
      refine Eq.trans ?_ (commutatorForm_add p _ _ f)
      refine congrArg (fun Q => commutatorForm p Q f) (LinearMap.ext fun x => ?_)
      simp only [commutatorWith_apply, Module.End.mul_apply, Algebra.lsmul_coe, smul_eq_mul,
        LinearMap.add_apply, mul_assoc, scalarCommutator_apply]
      ring

/-- The value of `σ_p(P)(f₁, …, f_p)` at a point depends on the differentials of the `fᵢ` at the
point alone. -/
theorem apply_commutatorForm_congr {M : Type*} [AddCommGroup M] {x : A →+ M} {p : ℕ}
    {P : Module.End k A} (hP : IsDifferentialOperatorLE A p P) {f g : Fin p → A}
    (h : ∀ (i : Fin p) (D : Derivation k A A), x (D (f i)) = x (D (g i))) :
    x (commutatorForm p P f) = x (commutatorForm p P g) := by
  induction p generalizing P with
  | zero => rfl
  | succ p ih =>
    exact (ih (hP (f 0)) fun i D => h i.succ D).trans
      (h 0 (commutatorDerivation hP (Fin.tail g)))

/-- An operator of order at most `p` has order less than `p` when `σ_p(P)` vanishes. -/
theorem isDifferentialOperatorLE_of_commutatorForm_eq_zero {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A (p + 1) P) (h : ∀ f, commutatorForm (p + 1) P f = 0) :
    IsDifferentialOperatorLE A p P := by
  induction p generalizing P with
  | zero =>
    intro a m
    have h1 := hP a m 1
    have h0 : commutatorWith k A a P 1 = 0 := h fun _ => a
    rw [← commutatorWith_eq_scalarCommutator, smul_eq_mul, mul_one, h0, smul_zero,
      commutatorWith_apply] at h1
    exact sub_eq_zero.1 h1
  | succ p ih =>
    exact fun a => ih (hP a) fun f => h (Fin.cons a f)

/-- The iterated commutator with one function `f` is the value at `1` of a power of the commutator
with `f`. -/
theorem commutatorForm_const (p : ℕ) (P : Module.End k A) (f : A) :
    commutatorForm p P (fun _ => f) = (commutatorWith k A f ^ p) P 1 := by
  induction p generalizing P with
  | zero => rfl
  | succ p ih => exact (ih _).trans (by rw [pow_succ, Module.End.mul_apply])

/-- The commutator with a function obeys the Leibniz rule. -/
theorem commutatorWith_mul (f : A) (P Q : Module.End k A) :
    commutatorWith k A f (P * Q) = commutatorWith k A f P * Q + P * commutatorWith k A f Q := by
  ext x
  simp only [commutatorWith_apply, Module.End.mul_apply, LinearMap.add_apply, map_sub]
  ring

/-- An operator of order zero commutes with functions. -/
theorem commutatorWith_eq_zero {P : Module.End k A} (hP : IsDifferentialOperatorLE A 0 P) (f : A) :
    commutatorWith k A f P = 0 :=
  LinearMap.ext fun x => sub_eq_zero.2 (hP f x)

/-- The iterated commutators of a product of operators of orders at most `p` and `q`. -/
theorem commutatorWith_pow_mul {p q : ℕ} {P Q : Module.End k A}
    (hP : IsDifferentialOperatorLE A p P) (hQ : IsDifferentialOperatorLE A q Q) (f : A) :
    (commutatorWith k A f ^ (p + q)) (P * Q) =
      (p + q).choose p • ((commutatorWith k A f ^ p) P * (commutatorWith k A f ^ q) Q) := by
  obtain ⟨n, hn⟩ : ∃ n, p + q = n := ⟨_, rfl⟩
  induction n generalizing p q P Q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hn
    simp
  | succ n ih =>
    rw [hn, pow_succ, Module.End.mul_apply, commutatorWith_mul, map_add]
    rcases p with _ | p <;> rcases q with _ | q
    · omega
    · obtain rfl : q = n := by omega
      have e := ih hP (hQ f) (Nat.zero_add q)
      simp only [Nat.zero_add, Nat.choose_zero_right, one_smul] at e ⊢
      rw [commutatorWith_eq_zero hP, zero_mul, map_zero, zero_add, pow_succ _ q,
        Module.End.mul_apply]
      exact e
    · obtain rfl : p = n := by omega
      have e := ih (hP f) hQ (Nat.add_zero p)
      simp only [Nat.add_zero, Nat.choose_self, one_smul] at e ⊢
      rw [commutatorWith_eq_zero hQ, mul_zero, map_zero, add_zero, pow_succ _ p,
        Module.End.mul_apply]
      exact e
    · obtain rfl : n = p + q + 1 := by omega
      have e₁ := ih (hP f) hQ (by omega)
      have e₂ := ih hP (hQ f) (by omega)
      rw [show p + (q + 1) = p + q + 1 by omega] at e₁
      rw [show p + 1 + q = p + q + 1 by omega] at e₂
      refine (congrArg₂ (· + ·) e₁ e₂).trans ?_
      rw [Nat.choose_succ_succ (p + q + 1), add_smul, pow_succ _ p, pow_succ _ q]
      rfl

/-- Each commutator lowers the order. -/
theorem isDifferentialOperatorLE_commutatorWith_pow {p m : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A (m + p) P) (f : A) :
    IsDifferentialOperatorLE A m ((commutatorWith k A f ^ p) P) := by
  induction p generalizing P with
  | zero => exact hP
  | succ p ih => exact ih (hP f)

/-- The iterated commutator of an operator of order at most `p` with `p + 1` functions vanishes. -/
theorem commutatorForm_succ_eq_zero {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A p P) (f : Fin (p + 1) → A) :
    commutatorForm (p + 1) P f = 0 := by
  induction p generalizing P with
  | zero => exact congrArg (fun Q : Module.End k A => Q 1) (commutatorWith_eq_zero hP (f 0))
  | succ p ih => exact ih (hP (f 0)) (Fin.tail f)

end Ring

section Field

/-- A polynomial function with coefficients in a vector space that vanishes everywhere has zero
coefficients. -/
theorem eq_zero_of_forall_sum_pow_smul_eq_zero {k M : Type*} [Field k] [Infinite k]
    [AddCommGroup M] [Module k M] {s : Finset ℕ} {m : ℕ → M}
    (h : ∀ t : k, ∑ i ∈ s, t ^ i • m i = 0) {i : ℕ} (hi : i ∈ s) : m i = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  have e : ∑ i ∈ s, Polynomial.monomial i (φ (m i)) = 0 := Polynomial.funext fun t => by
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h t)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi] using
    congrArg (fun q => Polynomial.coeff q i) e

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- In characteristic zero the values `σ_p(P)(f, …, f)` determine the others. -/
theorem commutatorForm_eq_zero_of_const {p : ℕ} {P : Module.End k A}
    (h : ∀ f, commutatorForm p P (fun _ => f) = 0) (f : Fin p → A) : commutatorForm p P f = 0 := by
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  induction p generalizing P with
  | zero => exact h 0
  | succ p ih =>
    refine ih (fun g => ?_) _
    have e (t : k) : ∑ i ∈ Finset.range (p + 2), t ^ i • ((commutatorWith k A (f 0) ^ i *
        commutatorWith k A g ^ (p + 1 - i) *
          ((p + 1).choose i : Module.End k (Module.End k A))) P) 1 = 0 := by
      rw [← h (t • f 0 + g), commutatorForm_const, map_add, map_smul,
        ((commutatorWith_commute (f 0) g).smul_left t).add_pow]
      simp only [LinearMap.sum_apply, smul_pow, smul_mul_assoc, LinearMap.smul_apply]
    have e₁ := eq_zero_of_forall_sum_pow_smul_eq_zero e (i := 1) (by simp)
    rw [pow_one, Nat.add_sub_cancel, Nat.choose_one_right, ← nsmul_eq_mul',
      ((commutatorWith_commute (f 0) g).pow_right p).eq, ← Nat.cast_smul_eq_nsmul k] at e₁
    exact (commutatorForm_const _ _ _).trans
      ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 p.succ_ne_zero)).1 e₁)

variable (k) in
/-- The function `(1 / p!) σ_p(P)(f, …, f)`: the value of the symbol of degree `p` of an operator
`P` on the differential of `f`. -/
def symbolAlong (p : ℕ) (f : A) : Module.End k A →+ A :=
  AddMonoidHom.mk' (fun P => (p.factorial : k)⁻¹ • commutatorForm p P fun _ => f) fun P Q => by
    rw [commutatorForm_add, smul_add]

omit [CharZero k] in
/-- The symbol of degree `p` is `(1 / p!) σ_p(P)(f, …, f)` on the differential of `f`. -/
theorem symbolAlong_apply (p : ℕ) (f : A) (P : Module.End k A) :
    symbolAlong k p f P = (p.factorial : k)⁻¹ • commutatorForm p P fun _ => f :=
  rfl

omit [CharZero k] in
/-- The symbol of degree `0` of an operator is its value at `1`. -/
theorem symbolAlong_zero_apply (f : A) (P : Module.End k A) : symbolAlong k 0 f P = P 1 := by
  simp [symbolAlong_apply, commutatorForm]

omit [CharZero k] in
/-- The symbol of degree `p + 1` of an operator of order at most `p` vanishes. -/
theorem symbolAlong_succ_eq_zero {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A p P) (f : A) : symbolAlong k (p + 1) f P = 0 := by
  rw [symbolAlong_apply, commutatorForm_succ_eq_zero hP, smul_zero]

omit [CharZero k] in
/-- The symbol of degree `p` is homogeneous of degree `p`. -/
theorem symbolAlong_smul (p : ℕ) (t : k) (f : A) (P : Module.End k A) :
    symbolAlong k p (t • f) P = t ^ p • symbolAlong k p f P := by
  simp only [symbolAlong_apply, commutatorForm_const, map_smul, smul_pow, LinearMap.smul_apply]
  rw [smul_comm]

/-- An operator of order at most `p` whose symbol of degree `p` vanishes along all functions has
order less than `p`. -/
theorem isDifferentialOperatorLE_of_symbolAlong_eq_zero {p : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A (p + 1) P) (h : ∀ f, symbolAlong k (p + 1) f P = 0) :
    IsDifferentialOperatorLE A p P :=
  isDifferentialOperatorLE_of_commutatorForm_eq_zero hP <| commutatorForm_eq_zero_of_const fun f =>
    (smul_eq_zero_iff_right (inv_ne_zero (Nat.cast_ne_zero.2 (p + 1).factorial_ne_zero))).1 (h f)

/-- Symbols are multiplicative. -/
theorem symbolAlong_mul {p q : ℕ} {P Q : Module.End k A} (hP : IsDifferentialOperatorLE A p P)
    (hQ : IsDifferentialOperatorLE A q Q) (f : A) :
    symbolAlong k (p + q) f (P * Q) = symbolAlong k p f P * symbolAlong k q f Q := by
  have e := isDifferentialOperatorLE_commutatorWith_pow (m := 0) (by rwa [zero_add]) f (P := P)
    ((commutatorWith k A f ^ q) Q 1) 1
  rw [smul_eq_mul, mul_one, smul_eq_mul] at e
  simp only [symbolAlong_apply, commutatorForm_const]
  rw [commutatorWith_pow_mul hP hQ, LinearMap.smul_apply, Module.End.mul_apply, e,
    smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm ((_ : Module.End k A) 1)]
  congr 1
  have h : ((p + q).choose q : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (q.le_add_left p)).ne'
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul, Nat.choose_symm_add]
  field_simp

end Field

end FurtherNotions.PrincipalSymbol
