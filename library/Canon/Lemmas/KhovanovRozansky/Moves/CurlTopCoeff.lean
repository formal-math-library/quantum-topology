/-
The top coefficient functional of the first Reidemeister move for the Khovanov–Rozansky complex.
-/
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.MatrixFactorization.Substitution

/-!
# The top coefficient in the variable of a curl

In the first Reidemeister move the curl carries one variable `t` that the rest of the diagram
does not see: all the other variables are the images of an injection `f : κ → ι`.  A polynomial
in the variables `ι` is then a polynomial in `t` over the polynomials in the variables `κ`, and
the functional `curlTopCoeff n f hf ht` takes its coefficient of `tⁿ⁻¹`, divided by `-(n + 1)`.
It is linear over the polynomials in `κ`, kills the multiples of `π(t, t) = (n + 1) tⁿ`, lowers
degrees by `2 (n - 1)` and takes the value `1` at the polynomial `u₂(t, v, u, t)` of the wide
edge of the curl.

## Main definitions and results

* `KhovanovRozansky.outsideCoeff f hf ht j`: the coefficient of `tʲ`.
* `KhovanovRozansky.curlTopCoeff n f hf ht`: the coefficient of `tⁿ⁻¹` divided by `-(n + 1)`.
* `KhovanovRozansky.curlTopCoeff_rename_mul`, `KhovanovRozansky.curlTopCoeff_arcPoly_mul`,
  `KhovanovRozansky.hasDegree_curlTopCoeff`, `KhovanovRozansky.curlTopCoeff_wideEdgeU₂`: its four
  properties.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- The polynomial `π(x, x)` is `(n + 1) xⁿ`. -/
theorem arcPoly_self {A : Type*} [CommRing A] (n : ℕ) (x : A) :
    arcPoly n x x = ((n : A) + 1) * x ^ n := by
  have h : ∀ k ∈ Finset.range (n + 1), x ^ k * x ^ (n - k) = x ^ n := fun k hk => by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  rw [arcPoly, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

section TopCoeff

variable {ι κ : Type}

/-- A homogeneous polynomial of negative degree is zero. -/
theorem eq_zero_of_hasDegree_of_neg {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k)
    (hk : k < 0) : p = 0 := by
  rw [hasDegree_iff] at hp
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra h
  have := hp d h
  omega

variable (n : ℕ) (f : κ → ι) (hf : Function.Injective f) {t : ι}
  (ht : ∀ x, x ∉ Set.range f ↔ x = t)

/-- In the split form, a variable outside the image of `f` is a variable. -/
theorem splitVariables_X_outside {i : ι} (hi : i ∉ Set.range f) :
    splitVariables f hf (MvPolynomial.X i) = MvPolynomial.X ⟨i, hi⟩ := by
  have hk : (complSumEquiv f hf).symm i = Sum.inl ⟨i, hi⟩ :=
    (complSumEquiv f hf).symm_apply_eq.mpr rfl
  simp [splitVariables, hk]

/-- The coefficient of `tʲ` of a polynomial in the variables `ι` regarded as a polynomial in the
only variable `t` outside the image of `f`. -/
noncomputable def outsideCoeff (j : ℕ) : MvPolynomial ι ℚ →+ MvPolynomial κ ℚ where
  toFun p := MvPolynomial.coeff (Finsupp.single ⟨t, (ht t).2 rfl⟩ j) (splitVariables f hf p)
  map_zero' := by simp
  map_add' p q := by simp

/-- The coefficient of `tʲ` is linear over the polynomials in the variables in the image of
`f`. -/
theorem outsideCoeff_rename_mul (j : ℕ) (s : MvPolynomial κ ℚ) (p : MvPolynomial ι ℚ) :
    outsideCoeff f hf ht j (MvPolynomial.rename f s * p) = s * outsideCoeff f hf ht j p := by
  show MvPolynomial.coeff _ (splitVariables f hf (MvPolynomial.rename f s * p)) =
    s * MvPolynomial.coeff _ (splitVariables f hf p)
  rw [map_mul, splitVariables_rename, MvPolynomial.coeff_C_mul]

/-- A polynomial in the variables in the image of `f` has no coefficient of `tʲ` for `j ≠ 0`. -/
theorem outsideCoeff_rename {j : ℕ} (hj : j ≠ 0) (s : MvPolynomial κ ℚ) :
    outsideCoeff f hf ht j (MvPolynomial.rename f s) = 0 := by
  classical
  show MvPolynomial.coeff _ (splitVariables f hf (MvPolynomial.rename f s)) = 0
  rw [splitVariables_rename, MvPolynomial.coeff_C, if_neg]
  intro h
  have := congrArg (fun m => m ⟨t, (ht t).2 rfl⟩) h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
  exact hj this.symm

/-- The coefficient of `tʲ⁺ᵐ` of `tᵐ p` is the coefficient of `tʲ` of `p`. -/
theorem outsideCoeff_X_pow_mul (j m : ℕ) (p : MvPolynomial ι ℚ) :
    outsideCoeff f hf ht (j + m) (MvPolynomial.X t ^ m * p) = outsideCoeff f hf ht j p := by
  show MvPolynomial.coeff _ (splitVariables f hf (MvPolynomial.X t ^ m * p)) =
    MvPolynomial.coeff _ (splitVariables f hf p)
  rw [map_mul, map_pow, splitVariables_X_outside f hf ((ht t).2 rfl),
    MvPolynomial.X_pow_eq_monomial, add_comm j m, Finsupp.single_add,
    MvPolynomial.coeff_monomial_mul, one_mul]

/-- The polynomial `tᵐ p` has no coefficient of `tʲ` for `j < m`. -/
theorem outsideCoeff_X_pow_mul_of_lt {j m : ℕ} (h : j < m) (p : MvPolynomial ι ℚ) :
    outsideCoeff f hf ht j (MvPolynomial.X t ^ m * p) = 0 := by
  show MvPolynomial.coeff _ (splitVariables f hf (MvPolynomial.X t ^ m * p)) = 0
  rw [map_mul, map_pow, splitVariables_X_outside f hf ((ht t).2 rfl),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', if_neg]
  intro hle
  have := hle ⟨t, (ht t).2 rfl⟩
  simp only [Finsupp.single_eq_same] at this
  omega

/-- The coefficient of `tʲ` of a homogeneous polynomial of degree `k` is homogeneous of degree
`k - 2 j`. -/
theorem hasDegree_outsideCoeff {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) (j : ℕ) :
    HasDegree (outsideCoeff f hf ht j p) (k - 2 * (j : ℤ)) := by
  have h := hp.coeff_splitVariables f hf (Finsupp.single ⟨t, (ht t).2 rfl⟩ j)
  rw [Finsupp.degree_single] at h
  exact h

/-- The coefficient of `tⁿ⁻¹`, divided by `-(n + 1)`, of a polynomial in the variables `ι`
regarded as a polynomial in the only variable `t` outside the image of `f`. -/
noncomputable def curlTopCoeff : MvPolynomial ι ℚ →+ MvPolynomial κ ℚ where
  toFun p := MvPolynomial.C (-(1 / ((n : ℚ) + 1))) * outsideCoeff f hf ht (n - 1) p
  map_zero' := by simp
  map_add' p q := by simp [mul_add]

/-- The top coefficient functional is linear over the polynomials in the variables in the image
of `f`. -/
theorem curlTopCoeff_rename_mul (s : MvPolynomial κ ℚ) (p : MvPolynomial ι ℚ) :
    curlTopCoeff n f hf ht (MvPolynomial.rename f s * p) = s * curlTopCoeff n f hf ht p := by
  show MvPolynomial.C _ * outsideCoeff f hf ht (n - 1) (MvPolynomial.rename f s * p) =
    s * (MvPolynomial.C _ * outsideCoeff f hf ht (n - 1) p)
  rw [outsideCoeff_rename_mul, mul_left_comm]

/-- The top coefficient functional kills the multiples of `π(t, t) = (n + 1) tⁿ`. -/
theorem curlTopCoeff_arcPoly_mul (hn : 1 ≤ n) (p : MvPolynomial ι ℚ) :
    curlTopCoeff n f hf ht
      (arcPoly n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t) * p) = 0 := by
  show MvPolynomial.C _ * outsideCoeff f hf ht (n - 1) _ = 0
  rw [arcPoly_self, mul_right_comm, mul_comm _ p, mul_comm _ (MvPolynomial.X t ^ n),
    outsideCoeff_X_pow_mul_of_lt f hf ht (by omega), mul_zero]

/-- The top coefficient functional lowers degrees by `2 (n - 1)`. -/
theorem hasDegree_curlTopCoeff (hn : 1 ≤ n) {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k) : HasDegree (curlTopCoeff n f hf ht p) (k - 2 * ((n : ℤ) - 1)) :=
  ((HasDegree.C _).mul (hasDegree_outsideCoeff f hf ht hp (n - 1))).congr (by omega)

/-- The top coefficient functional takes the value `1` at the polynomial `u₂(t, v, u, t)` of the
wide edge of a curl with incoming variable `u` and outgoing variable `v`: comparing the
coefficients of `tⁿ` in `t u₂ = π(v, u) + u u₂ + q (v - u) - π(t, t)`, where `u₂` and the
quotient `q` are homogeneous of degree `2 n - 2`, gives the coefficient `-(n + 1)` of `tⁿ⁻¹` in
`u₂`. -/
theorem curlTopCoeff_wideEdgeU₂ (hn : 1 ≤ n) (f : Fin 2 → ι) (hf : Function.Injective f)
    (ht : ∀ x, x ∉ Set.range f ↔ x = t) :
    curlTopCoeff n f hf ht
      (wideEdgeU₂ n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
        (MvPolynomial.X (f 0)) (MvPolynomial.X t)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv : (MvPolynomial.X (f 1) : MvPolynomial ι ℚ) = MvPolynomial.rename f (MvPolynomial.X 1) :=
    (MvPolynomial.rename_X f 1).symm
  have hu : (MvPolynomial.X (f 0) : MvPolynomial ι ℚ) = MvPolynomial.rename f (MvPolynomial.X 0) :=
    (MvPolynomial.rename_X f 0).symm
  -- the relation between `u₂`, the quotient and the two polynomials `π`
  have key : MvPolynomial.X t * wideEdgeU₂ (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ)
        (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0)) (MvPolynomial.X t) =
      arcPoly (m + 1) (MvPolynomial.X (f 1) : MvPolynomial ι ℚ) (MvPolynomial.X (f 0)) +
        MvPolynomial.X (f 0) * wideEdgeU₂ (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ)
          (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0)) (MvPolynomial.X t) +
        (MvPolynomial.X (f 1) - MvPolynomial.X (f 0)) *
          crossingQuot (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
            (MvPolynomial.X (f 0)) (MvPolynomial.X t) -
        arcPoly (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t) := by
    have h1 := crossing_key (m + 1) (MvPolynomial.X (f 1) : MvPolynomial ι ℚ)
      (MvPolynomial.X (f 0)) (MvPolynomial.X t)
    have h2 := arcPoly_eq_add_crossingQuot (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ)
      (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0)) (MvPolynomial.X t)
    linear_combination h1 + h2
  -- the coefficients of `tᵐ⁺¹` of the five terms
  have c1 : outsideCoeff f hf ht (m + 1) (MvPolynomial.X t * wideEdgeU₂ (m + 1)
      (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
      (MvPolynomial.X t)) = outsideCoeff f hf ht m (wideEdgeU₂ (m + 1)
      (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
      (MvPolynomial.X t)) := by
    have := outsideCoeff_X_pow_mul f hf ht m 1 (wideEdgeU₂ (m + 1)
      (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
      (MvPolynomial.X t))
    rwa [pow_one] at this
  have c2 : outsideCoeff f hf ht (m + 1)
      (arcPoly (m + 1) (MvPolynomial.X (f 1) : MvPolynomial ι ℚ) (MvPolynomial.X (f 0))) = 0 := by
    have e := map_arcPoly (MvPolynomial.rename f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ]
      MvPolynomial ι ℚ).toRingHom (m + 1) (MvPolynomial.X 1) (MvPolynomial.X 0)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at e
    rw [← e]
    exact outsideCoeff_rename f hf ht (Nat.succ_ne_zero m) _
  have c3 : outsideCoeff f hf ht (m + 1) (MvPolynomial.X (f 0) * wideEdgeU₂ (m + 1)
      (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1)) (MvPolynomial.X (f 0))
      (MvPolynomial.X t)) = 0 := by
    rw [hu, outsideCoeff_rename_mul, ← hu, eq_zero_of_hasDegree_of_neg
      (hasDegree_outsideCoeff f hf ht (hasDegree_wideEdgeU₂ (m + 1) t (f 1) (f 0) t) (m + 1))
      (by push_cast; omega), mul_zero]
  have c4 : outsideCoeff f hf ht (m + 1) ((MvPolynomial.X (f 1) - MvPolynomial.X (f 0)) *
      crossingQuot (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X (f 1))
        (MvPolynomial.X (f 0)) (MvPolynomial.X t)) = 0 := by
    rw [hv, hu, ← map_sub, outsideCoeff_rename_mul, ← hu, ← hv, eq_zero_of_hasDegree_of_neg
      (hasDegree_outsideCoeff f hf ht (hasDegree_crossingQuot (m + 1) t (f 1) (f 0) t) (m + 1))
      (by push_cast; omega), mul_zero]
  have c5 : outsideCoeff f hf ht (m + 1)
      (arcPoly (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t)) =
      MvPolynomial.C ((m : ℚ) + 1 + 1) := by
    have e : arcPoly (m + 1) (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t) =
        MvPolynomial.rename f (MvPolynomial.C ((m : ℚ) + 1 + 1)) *
          (MvPolynomial.X t ^ (m + 1) * 1) := by
      rw [arcPoly_self, MvPolynomial.rename_C, mul_one]
      simp
    have h0 := outsideCoeff_X_pow_mul f hf ht 0 (m + 1) 1
    rw [zero_add] at h0
    have h1 : outsideCoeff f hf ht 0 (1 : MvPolynomial ι ℚ) = 1 := by
      show MvPolynomial.coeff _ (splitVariables f hf 1) = 1
      rw [map_one, Finsupp.single_zero, MvPolynomial.coeff_zero_one]
    rw [e, outsideCoeff_rename_mul, h0, h1, mul_one]
  have hm := congrArg (outsideCoeff f hf ht (m + 1)) key
  rw [map_sub, map_add, map_add, c1, c2, c3, c4, c5] at hm
  show MvPolynomial.C _ * outsideCoeff f hf ht (m + 1 - 1) _ = 1
  rw [Nat.add_sub_cancel, hm, zero_add, zero_add, zero_sub, mul_neg, ← map_mul, ← map_neg,
    ← map_one MvPolynomial.C]
  congr 1
  have hne : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
  push_cast
  rw [neg_mul, neg_neg, one_div, inv_mul_cancel₀ hne]

end TopCoeff

end KhovanovRozansky
