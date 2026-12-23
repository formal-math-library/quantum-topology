import Canon.KhovanovRozansky.CohomologyRing

/-!
# The grading of `ℚ[X]/(Xⁿ)`

The parts `(CohomologyRing n).2.1.1 d` of `ℚ[X]/(Xⁿ)` form a grading: they are multiplicative, and
the ring is their internal direct sum.  The ring has the basis `1, X, …, Xⁿ⁻¹`, where `X` is the
generator, of degree `2`, and every homogeneous element is a multiple of a power of `X`.
-/

namespace KhovanovRozansky

namespace CohomologyRing

open Polynomial in
/-- The power `Xⁱ` of the generator of `ℚ[X]/(Xⁿ)` lies in the part of degree `2 i`. -/
theorem root_pow_mem (n i : ℕ) :
    AdjoinRoot.root (X ^ n : ℚ[X]) ^ i ∈ (CohomologyRing n).2.1.1 (2 * i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

/-- The part of degree `d` of `ℚ[X]/(Xⁿ)` is spanned by the basis elements `Xⁱ`, `i < n`, with
`2 i = d`. -/
theorem eq_span_powBasis (n : ℕ) (d : ℤ) :
    (CohomologyRing n).2.1.1 d = Submodule.span ℚ (powBasis n '' {i | 2 * ((i : ℕ) : ℤ) = d}) :=
  span_root_pow_eq_span_powBasis n 2 d

/-- The ring `ℚ[X]/(Xⁿ)` is the internal direct sum of its parts. -/
theorem isInternal (n : ℕ) : DirectSum.IsInternal (CohomologyRing n).2.1.1 :=
  isInternal_span_root_pow n 2

/-- The parts of `ℚ[X]/(Xⁿ)` are multiplicative: the unit has degree `0`, and a product of
elements of degrees `d` and `e` has degree `d + e`. -/
instance gradedMonoid (n : ℕ) : SetLike.GradedMonoid (CohomologyRing n).2.1.1 :=
  gradedMonoid_span_root_pow n 2

/-- The generator `X` of `ℚ[X]/(Xⁿ)`: the class of the variable. -/
noncomputable def X (n : ℕ) : AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ) :=
  AdjoinRoot.root _

/-- The power `Xⁱ` of the generator of `ℚ[X]/(Xⁿ)` lies in the part of degree `2 i`. -/
theorem X_pow_mem (n i : ℕ) : X n ^ i ∈ (CohomologyRing n).2.1.1 (2 * i) :=
  root_pow_mem n i

/-- In `ℚ[X]/(Xⁿ)` the powers of `X` with exponent at least `n` vanish. -/
theorem X_pow_eq_zero_of_le {n m : ℕ} (h : n ≤ m) : X n ^ m = 0 :=
  root_pow_eq_zero_of_le h

/-- An element of the part of degree `d` of `ℚ[X]/(Xⁿ)` is a multiple of `Xᵃ` if `d = 2 a` for a
natural number `a`, and is zero if there is no such `a`. -/
theorem eq_smul_X_pow_or_eq_zero {n : ℕ} {d : ℤ} {x : AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ)}
    (hx : x ∈ (CohomologyRing n).2.1.1 d) :
    (∃ (c : ℚ) (a : ℕ), 2 * (a : ℤ) = d ∧ x = c • X n ^ a) ∨ x = 0 := by
  by_cases hd : ∃ a : ℕ, 2 * (a : ℤ) = d
  · obtain ⟨a, rfl⟩ := hd
    left
    have hle : (CohomologyRing n).2.1.1 (2 * (a : ℤ)) ≤ Submodule.span ℚ {X n ^ a} := by
      refine Submodule.span_mono ?_
      rintro y ⟨i, hi, rfl⟩
      have e : i = a := by omega
      rw [e]
      exact Set.mem_singleton _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hx)
    exact ⟨c, a, rfl, hc.symm⟩
  · right
    have hle : (CohomologyRing n).2.1.1 d ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨i, hi, -⟩
      exact absurd ⟨i, hi⟩ hd
    exact (Submodule.mem_bot ℚ).1 (hle hx)

end CohomologyRing

end KhovanovRozansky
