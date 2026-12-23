import Canon.Lemmas.KLR.OneStrand

/-!
# One red strand and one black strand: the degrees that occur

For one red strand with weight `λ` and one black strand with label `i`, Webster's tensor
product algebra has the basis `1, y, …, y^(n - 1)` of powers of the dot, `n = λ^i`, and `y^a`
has degree `2 d_i a`. So the component of degree `m` vanishes unless `m = 2 d_i a` for some
`a < n` (`KLR.TensorProductAlgebra.grading_oneStrand_eq_bot`), and over a nontrivial ring the
powers `y^a` with `a < n` do not vanish (`KLR.TensorProductAlgebra.oneDot_pow_ne_zero`).
-/

universe u v

namespace KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) (i : I)

/-- Over a nontrivial ring, the powers `y^a` of the dot with `a < λ^i` do not vanish. -/
theorem oneDot_pow_ne_zero [Nontrivial k] {a : ℕ} (ha : a < lam 0 i) :
    oneDot Q lam i ^ a ≠ 0 := by
  rw [← dotBasis_apply Q lam i ⟨a, ha⟩]
  exact (dotBasis Q lam i).ne_zero _

/-- For one red strand and one black strand with label `i`, the component of degree `m` of
`T^λ` vanishes when `m` is not of the form `2 d_i a` with `a < λ^i`. -/
theorem grading_oneStrand_eq_bot (c : I → I → ℤ) (d : I → ℤ) (m : ℤ)
    (h : ∀ a : ℕ, a < lam 0 i → 2 * d i * a ≠ m) :
    grading c d Q lam ({i} : Multiset I) m = ⊥ := by
  rw [grading_oneStrand, Submodule.span_eq_bot]
  rintro x ⟨j, hj, rfl⟩
  have hj' : lam 0 i ≤ j := not_lt.1 fun hlt => h j hlt hj
  rw [← Nat.add_sub_cancel' hj', pow_add, oneDot_pow, zero_mul]

end KLR.TensorProductAlgebra
