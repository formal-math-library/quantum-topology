import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# The series of the cocycle `j` on any representative of the divergence

The value `KV.jac a = j(exp u)` is defined as the class of the series
`∑ m, u ^ m (∑ k, x_k (∂_k a_k)) / (m + 1)!`. Here it is shown that the series
`∑ k, x_k (∂_k a_k)` may be replaced by any series with the same class in `tr_n`, that is, by
any representative of the divergence of `u`: the action of `u` on `tr_n` and the sum of the
series `∑ m, u ^ m (·) / (m + 1)!` are well defined on classes.

## Main results

* `KV.tr.mk_tupleDer_eq_of_mk_eq`: a tangential derivation acts on classes.
* `KV.tr.mk_sum_eq_zero`: a sum of series with vanishing classes has vanishing class.
* `KV.jac_eq_mk_sum`: `j(exp u)` is the class of `∑ m, u ^ m f / (m + 1)!` for every series
  `f` whose class is `div u`.
* `KV.div_eq_sum_mk_mul_gen`: `div u = ∑ k, tr ((∂_k a_k) x_k)`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] {X : Type*} {n : ℕ}

/-- A tangential derivation acts on the classes in `tr`: if two series have the same class, so
do their images. -/
theorem tr.mk_tupleDer_eq_of_mk_eq (a : Fin n → Ass K (Fin n)) {f g : Ass K (Fin n)}
    (h : tr.mk f = tr.mk g) : tr.mk (tupleDer a f) = tr.mk (tupleDer a g) := by
  rw [← tr.map_mk_of_leibniz (tupleDer_mul a), ← tr.map_mk_of_leibniz (tupleDer_mul a), h]

/-- The powers of a tangential derivation act on the classes in `tr`. -/
theorem tr.mk_tupleDer_pow_eq_of_mk_eq (a : Fin n → Ass K (Fin n)) {f g : Ass K (Fin n)}
    (h : tr.mk f = tr.mk g) (m : ℕ) :
    tr.mk ((tupleDer a ^ m) f) = tr.mk ((tupleDer a ^ m) g) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact tr.mk_tupleDer_eq_of_mk_eq a ih

/-- With finitely many letters and in characteristic zero, the sum of a sequence of series
whose classes in `tr` all vanish has class zero. -/
theorem tr.mk_sum_eq_zero [Finite X] [CharZero K] {s : ℕ → Ass K X}
    (h : ∀ d, tr.mk (s d) = 0) : tr.mk (Ass.sum s) = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w hw
  have e : ∀ i, coeff (w.rotate i) (Ass.sum s) =
      ∑ d ∈ Finset.range (w.length + 1), coeff (w.rotate i) (s d) := fun i => by
    rw [coeff_sum, List.length_rotate]
  simp only [e]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun d _ => tr.mk_eq_zero_iff_sum_coeff_rotate.mp (h d) w hw

/-- The value `j(exp u)` for the tangential derivation `u` of a tuple `a` is the class of the
series `∑ m, u ^ m f / (m + 1)!` for every series `f` whose class in `tr_n` is the divergence
of `u`. -/
theorem jac_eq_mk_sum [CharZero K] (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (hf : tr.mk f = div a) :
    jac a = tr.mk (Ass.sum fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer a ^ m) f) := by
  rw [div_apply] at hf
  rw [jac, ← sub_eq_zero, ← map_sub, ← map_sub]
  apply tr.mk_sum_eq_zero
  intro d
  rw [Pi.sub_apply, ← smul_sub, map_smul, map_sub,
    tr.mk_tupleDer_pow_eq_of_mk_eq a hf.symm d, sub_self, smul_zero]

/-- The divergence with the generator on the right: `div a = ∑ k, tr ((∂_k a_k) x_k)`. -/
theorem div_eq_sum_mk_mul_gen (a : Fin n → Ass K (Fin n)) :
    div a = ∑ k, tr.mk (partialDeriv k (a k) * gen k) := by
  rw [div_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => tr.mk_mul_comm _ _

end KV
