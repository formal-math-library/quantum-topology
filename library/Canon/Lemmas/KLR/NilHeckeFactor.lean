/-
In a ring with the relations of the nilHecke ring on `n` strands, one is a sum of `n!`
orthogonal idempotents that factor through the idempotent of the staircase and the longest word.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial

/-!
# Splitting one along the idempotent of the nilHecke ring

Let `X r` and `T r` satisfy the relations of the nilHecke ring on `n` strands, with staircase
`S` of the `X r` and longest word `L` in the `T r`, so that `S * L` is an idempotent. The dual
families `u`, `v` of `n!` polynomials in the `X r` of `Canon.Lemmas.KLR.NilHeckeFactorial` give
the elements `p j = S * L * v j` and `i j = u j * L`, for which `p j * i j'` is `S * L` when
`j = j'` and zero otherwise, and the sum of the `i j * p j` is one
(`KLRAlgebra.IsNilHecke.exists_factor`). For a grading in which the `X r` have degree `c`, `S`
has degree `n (n - 1) / 2 * c` and `L` the opposite degree, `p j` has degree
`(n (n - 1) / 2 - e j) c` and `i j` the opposite degree, where the generating function of the
`e j` is the product of the `1 + q + ⋯ + q ^ j` for `j < n`.
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A}

/-- In a ring with the relations of the nilHecke ring on `n` strands, with staircase `S` and
longest word `L`, there are `n!` pairs of elements `p j`, `i j` such that `p j * i j'` is the
idempotent `S * L` for `j = j'` and zero otherwise, and the sum of the `i j * p j` is one. For
subgroups `D m` with `1 ∈ D 0`, `D m * D m' ⊆ D (m + m')`, all dots in `D c`, `S` in
`D (n (n - 1) / 2 * c)` and `L` in `D (-(n (n - 1) / 2) * c)`, the element `p j` is in
`D ((n (n - 1) / 2 - e j) * c)` and `i j` in the subgroup of the opposite degree, where the
generating function of the degrees `e j` is the product of the `1 + q + ⋯ + q ^ j` for
`j < n`. -/
theorem IsNilHecke.exists_factor {n : ℕ} (h : IsNilHecke X T n) (D : ℤ → AddSubgroup A) (c : ℤ)
    (h1 : (1 : A) ∈ D 0) (hmul : ∀ m m' x y, x ∈ D m → y ∈ D m' → x * y ∈ D (m + m'))
    (hX : ∀ a, a < n → X a ∈ D c) (hS : nilStair X n ∈ D ((n.choose 2 : ℕ) * c))
    (hL : nilLong T n ∈ D ((n.choose 2 : ℕ) * -c)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → ℕ) (p i : ι → A),
      (∀ j j', p j * i j' = if j = j' then nilStair X n * nilLong T n else 0) ∧
      ∑ j, i j * p j = 1 ∧
      (∀ j, p j ∈ D (((n.choose 2 : ℕ) - (e j : ℤ)) * c)) ∧
      (∀ j, i j ∈ D (-(((n.choose 2 : ℕ) - (e j : ℤ)) * c))) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
  obtain ⟨ι, _, _, u, v, e, ho, hs, hu, hv, hc⟩ :=
    h.exists_dual_bases D c h1 hmul hX (le_refl n)
  have hLSL := h.mul_nilStair_mul_nilLong (le_refl n) (nilLong T n)
    fun a ha => h.nilLong_mul_cross ha (le_refl n)
  refine ⟨ι, inferInstance, inferInstance, e, fun j => nilStair X n * nilLong T n * v j,
    fun j => u j * nilLong T n, fun j j' => ?_, ?_, fun j => ?_, fun j => ?_, hc⟩
  · have e1 : nilStair X n * nilLong T n * v j * (u j' * nilLong T n) =
        nilStair X n * (nilLong T n * v j * u j' * nilLong T n) := by
      simp only [mul_assoc]
    rw [e1, ho j j']
    split_ifs
    · rfl
    · exact mul_zero _
  · rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : u j * nilLong T n * (nilStair X n * nilLong T n * v j) =
        u j * (nilLong T n * nilStair X n * nilLong T n) * v j := by
      simp only [mul_assoc]
    rw [e2, hLSL]
  · have h2 := hmul _ _ _ _ (hmul _ _ _ _ hS hL) (hv j)
    rwa [show ((n.choose 2 : ℕ) : ℤ) * c + ((n.choose 2 : ℕ) : ℤ) * -c +
      (((n.choose 2 : ℕ) : ℤ) - (e j : ℤ)) * c = (((n.choose 2 : ℕ) : ℤ) - (e j : ℤ)) * c by
        ring] at h2
  · have h2 := hmul _ _ _ _ (hu j) hL
    rwa [show (e j : ℤ) * c + ((n.choose 2 : ℕ) : ℤ) * -c =
      -((((n.choose 2 : ℕ) : ℤ) - (e j : ℤ)) * c) by ring] at h2

end KLRAlgebra
