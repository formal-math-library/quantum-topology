/-
Exponentials in the adic completion of an algebra.
-/
import Canon.Lemmas.Hopf.AdicLinear
import Canon.Lemmas.Hopf.AdicTensor
import Canon.Lemmas.Hopf.AdicUnit
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Exponentials in the adic completion of an algebra

Let `I` be an ideal of a commutative ring `k` and `S` a `k`-algebra that contains the rational
numbers.  For `a` in `I` and `s` in `S` the series `exp (a s) = ∑ (a s)ⁿ / n!` converges in the
`I`-adic completion of `S`.

## Main definition

* `Published3.AdicExponential.exp`: the exponential of `a s`.

## Main results

* `Published3.AdicExponential.exp_add`: the exponential of a sum of commuting elements.
* `Published3.AdicExponential.map_exp`: maps of completions carry exponentials to exponentials.
* `Published3.AdicExponential.comulLeft_exp`, `Published3.AdicExponential.comulRight_exp`: the laws
  of an R-matrix.
* `Published3.AdicExponential.of_ne_exp`: the exponential of `h X` is not a polynomial.
-/

open AdicAlgebra

namespace Published3.AdicExponential

variable {k : Type*} [CommRing k] {I : Ideal k} {S T : Type*} [Ring S] [Algebra k S] [Algebra ℚ S]
  [Ring T] [Algebra k T] [Algebra ℚ T]

/-- The exponential of `a s`, for `a` in the ideal, in the completion of the algebra. -/
noncomputable def exp (a : I) (s : S) : completion I S :=
  ⟨fun n => IsNilpotent.exp (Ideal.Quotient.mk (powIdeal I S n) ((a : k) • s)), fun m n h => by
    rw [IsNilpotent.map_exp (isNilpotent_mk_smul I S a.2 s n), Ideal.Quotient.factor_mk]⟩

/-- The components of the exponential. -/
theorem exp_apply (a : I) (s : S) (n : ℕ) : (exp a s).1 n =
    IsNilpotent.exp (Ideal.Quotient.mk (powIdeal I S n) ((a : k) • s)) :=
  rfl

/-- The exponential of zero. -/
theorem exp_zero (a : I) : exp a (0 : S) = 1 :=
  completion_ext I S fun n => by
    rw [exp_apply, smul_zero, map_zero, IsNilpotent.exp_zero]
    rfl

/-- The exponential of a sum of commuting elements is the product of the exponentials. -/
theorem exp_add (a : I) {s t : S} (h : Commute s t) : exp a (s + t) = exp a s * exp a t :=
  completion_ext I S fun n => by
    rw [exp_apply, smul_add, map_add, IsNilpotent.exp_add_of_commute
      (((h.smul_left (a : k)).smul_right (a : k)).map (Ideal.Quotient.mk (powIdeal I S n)))
      (isNilpotent_mk_smul I S a.2 s n) (isNilpotent_mk_smul I S a.2 t n)]
    rfl

/-- The exponential as a unit of the completion. -/
noncomputable def expUnit (a : I) (s : S) : (completion I S)ˣ where
  val := exp a s
  inv := exp a (-s)
  val_inv := by rw [← exp_add a (Commute.neg_right (Commute.refl s)), add_neg_cancel, exp_zero]
  inv_val := by rw [← exp_add a (Commute.neg_left (Commute.refl s)), neg_add_cancel, exp_zero]

/-- The map of completions induced by a homomorphism carries exponentials to exponentials. -/
theorem map_exp (f : S →ₐ[k] T) (a : I) (s : S) : map I f (exp a s) = exp a (f s) :=
  completion_ext I T fun n => by
    obtain ⟨x, hx⟩ := exists_apply_eq_mk I S (exp a s) n
    have e := IsNilpotent.map_exp (isNilpotent_mk_smul I S a.2 s n)
      (Ideal.quotientMap (powIdeal I T n) f.toRingHom fun x hx =>
        linearMap_mem_powIdeal I f.toLinearMap hx)
    rw [← exp_apply, hx] at e
    rw [map_apply_mk I f _ n x hx, exp_apply, ← map_smul]
    exact e

section Legs

open scoped TensorProduct

variable {H : Type*} [Ring H] [Bialgebra k H] [Algebra ℚ (H ⊗[k] H)]
  [Algebra ℚ ((H ⊗[k] H) ⊗[k] H)]

/-- For a primitive element `x` the exponential `R` of `a x ⊗ y` satisfies
`(Δ ⊗̂ id)(R) = R₁₃ R₂₃`. -/
theorem comulLeft_exp (a : I) {x : H} (hx : Coalgebra.comul (R := k) x = x ⊗ₜ 1 + 1 ⊗ₜ x) (y : H) :
    comulLeft I ((of I (H ⊗[k] H)).comp (Bialgebra.comulAlgHom k H)) (exp a (x ⊗ₜ y)) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) (exp a (x ⊗ₜ y)) * oneTensor I H (exp a (x ⊗ₜ y)) := by
  rw [comulLeft_of_comp, oneTensor, map_exp, map_exp, map_exp, ← exp_add]
  · congr 1
    simp [hx, TensorProduct.add_tmul]
  · simp [Commute, SemiconjBy]

/-- For a primitive element `y` the exponential `R` of `a x ⊗ y` satisfies
`(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem comulRight_exp (a : I) (x : H) {y : H}
    (hy : Coalgebra.comul (R := k) y = y ⊗ₜ 1 + 1 ⊗ₜ y) :
    comulRight I H ((of I (H ⊗[k] H)).comp (Bialgebra.comulAlgHom k H)) (exp a (x ⊗ₜ y)) =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) (exp a (x ⊗ₜ y)) * tensorOne I H (exp a (x ⊗ₜ y)) := by
  rw [comulRight_of_comp, tensorOne, map_exp, map_exp, map_exp, ← exp_add]
  · congr 1
    simp [Hopf.comulLast_tmul, hy, TensorProduct.tmul_add, add_comm]
  · simp [Commute, SemiconjBy]

end Legs

section PowerSeries

open scoped PowerSeries Polynomial

/-- Over the power series in `h` the exponential `exp (h X)` is not a polynomial in `X`. -/
theorem of_ne_exp {a : Ideal.span {(PowerSeries.X : ℚ⟦X⟧)}} (ha : (a : ℚ⟦X⟧) = PowerSeries.X)
    (p : ℚ⟦X⟧[X]) : of _ _ p ≠ exp a (Polynomial.X : ℚ⟦X⟧[X]) := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n, n = p.natDegree + 1 := ⟨_, rfl⟩
  have hz : (Ideal.Quotient.mk (powIdeal (Ideal.span {(PowerSeries.X : ℚ⟦X⟧)}) ℚ⟦X⟧[X] (n + 1))
      ((a : ℚ⟦X⟧) • (Polynomial.X : ℚ⟦X⟧[X]))) ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, smul_pow, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow a.2 _))
  have e : Ideal.Quotient.mk (powIdeal (Ideal.span {(PowerSeries.X : ℚ⟦X⟧)}) ℚ⟦X⟧[X] (n + 1)) p =
      Ideal.Quotient.mk _ (∑ i ∈ Finset.range (n + 1),
        (i.factorial : ℚ)⁻¹ • ((a : ℚ⟦X⟧) • (Polynomial.X : ℚ⟦X⟧[X])) ^ i) := by
    rw [← of_apply, h, exp_apply, IsNilpotent.exp_eq_sum hz, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, map_pow]
  have hc := Ideal.mem_map_C_iff.1 (Ideal.Quotient.eq.1 e) n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hc
  have hc := hc n n.lt_succ_self
  rw [ha, Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hc
  exact n.factorial_ne_zero (by simpa [smul_pow, Polynomial.coeff_X_pow] using hc)

end PowerSeries

end Published3.AdicExponential
