import Canon.Lemmas.MatrixFactorization.MonicExclusion
import Canon.Lemmas.MatrixFactorization.RowExclusion
import Canon.Lemmas.MatrixFactorization.WideRep

/-!
# The representations of a crossing

A crossing on top of the strands `p`, `q` of a graded factorization adds one variable `t` (the
element `none` of `Option μ`) and expresses the old variables through it: `x_p ↦ t` and
`x_q ↦ x_p + x_q - t`, where on the right `x_p`, `x_q` are the variables at the new ends.  After
this substitution the second entry of the row of the wide edge is `(t - x_p)(t - x_q)`, and that
of the row of the oriented resolution is `t - x_p`.  The regular representations of the two
quotients, composed with the substitution, are the representation of the wide edge and the
identity representation; the multiplication by `t - x_q` from the quotient by `t - x_p` to the
quotient by `(t - x_p)(t - x_q)` has the matrix with the column `(-x_q, 1)`, and the quotient map
in the other direction has the matrix with the row `(1, x_p)`.

## Main definitions and results

* `MatrixFactorization.crossSubst`: the substitution.
* `MatrixFactorization.wideCoeff`, `MatrixFactorization.arcCoeff`: the coefficients of
  `(t - x_p)(t - x_q)` and of `t - x_p`.
* `MatrixFactorization.companionRep_wideCoeff_crossSubst_X`,
  `MatrixFactorization.companionRep_arcCoeff_crossSubst_X`: the matrices of the variables.
* `MatrixFactorization.mulMatrix_arcCoeff_wideCoeff`,
  `MatrixFactorization.mulMatrix_wideCoeff_arcCoeff`: the matrices of the two maps.
-/

open CategoryTheory MvPolynomial Matrix

namespace MatrixFactorization

variable {μ : Type}

/-- The only element of `Option μ` outside the image of `some` is `none`. -/
theorem notMem_range_some_iff (i : Option μ) : i ∉ Set.range (some : μ → Option μ) ↔ i = none := by
  cases i with
  | none => simp
  | some m => simp

section Coefficients

variable (p q : μ)

/-- The coefficients `x_p x_q`, `-(x_p + x_q)` of `(t - x_p)(t - x_q)`. -/
noncomputable def wideCoeff : Fin 2 → MvPolynomial μ ℚ := ![X p * X q, -(X p + X q)]

/-- The coefficient `-x_p` of `t - x_p`. -/
noncomputable def arcCoeff : Fin 1 → MvPolynomial μ ℚ := ![-X p]

/-- The coefficients of `(t - x_p)(t - x_q)` are homogeneous: the coefficient of `tʲ` has the
degree `2 (2 - j)`. -/
theorem hasDegree_wideCoeff (j : Fin 2) :
    HasDegree (wideCoeff p q j) (2 * (((2 : ℕ) : ℤ) - ((j : ℕ) : ℤ))) := by
  fin_cases j
  · exact ((HasDegree.X p).mul (HasDegree.X q)).congr (by norm_num)
  · exact ((HasDegree.X p).add (HasDegree.X q)).neg.congr (by norm_num)

/-- The coefficient of `t - x_p` is homogeneous of degree `2`. -/
theorem hasDegree_arcCoeff (j : Fin 1) :
    HasDegree (arcCoeff p j) (2 * (((1 : ℕ) : ℤ) - ((j : ℕ) : ℤ))) := by
  fin_cases j
  exact (HasDegree.X p).neg.congr (by norm_num)

/-- The monic polynomial with the coefficients `x_p x_q`, `-(x_p + x_q)` in the new variable is
`(t - x_p)(t - x_q)`. -/
theorem monicOutside_wideCoeff :
    monicOutside (some : μ → Option μ) none (wideCoeff p q)
      = (X none - X (some p)) * (X none - X (some q)) := by
  simp only [monicOutside, wideCoeff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, map_mul, map_neg, map_add, rename_X, pow_zero, pow_one]
  ring

/-- The monic polynomial with the coefficient `-x_p` in the new variable is `t - x_p`. -/
theorem monicOutside_arcCoeff :
    monicOutside (some : μ → Option μ) none (arcCoeff p) = X none - X (some p) := by
  simp only [monicOutside, arcCoeff, Fin.sum_univ_one, Matrix.cons_val_zero, Fin.val_zero,
    map_neg, rename_X, pow_zero, pow_one]
  ring

end Coefficients

section Companion

variable (p q : μ)

/-- On the quotient by `(t - x_p)(t - x_q)` the new variable `t` acts by the matrix of the
multiplication by `t` in the basis `1`, `t`. -/
theorem companionAlgHom_wideCoeff_X_none :
    companionAlgHom (some : μ → Option μ) (wideCoeff p q) (X none) = wideMatrix p q := by
  refine Matrix.ext fun r s => ?_
  rw [companionAlgHom_X_of_notMem _ ((notMem_range_some_iff none).2 rfl)]
  fin_cases r <;> fin_cases s <;> simp [wideCoeff, wideMatrix]

/-- On the quotient by `t - x_p` the new variable `t` acts by `x_p`. -/
theorem companionAlgHom_arcCoeff_X_none :
    companionAlgHom (some : μ → Option μ) (arcCoeff p) (X none)
      = (X p : MvPolynomial μ ℚ) • (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial μ ℚ)) := by
  refine Matrix.ext fun r s => ?_
  rw [companionAlgHom_X_of_notMem _ ((notMem_range_some_iff none).2 rfl)]
  fin_cases r; fin_cases s
  simp [arcCoeff]

end Companion

variable [DecidableEq μ] (p q : μ)

/-- The substitution of a crossing on top of the strands `p`, `q`: `x_p ↦ t`,
`x_q ↦ x_p + x_q - t`, `x_m ↦ x_m` otherwise, where `t` is the new variable `none`. -/
noncomputable def crossSubst : MvPolynomial μ ℚ →ₐ[ℚ] MvPolynomial (Option μ) ℚ :=
  MvPolynomial.aeval fun m => if m = p then X none
    else if m = q then X (some p) + X (some q) - X none else X (some m)

/-- The values of the substitution of a crossing on the variables. -/
theorem crossSubst_X (m : μ) :
    crossSubst p q (X m) = if m = p then X none
      else if m = q then X (some p) + X (some q) - X none else X (some m) :=
  aeval_X _ m

section Wide

variable {w₁ a : MvPolynomial (Option μ) ℚ} {w : MvPolynomial μ ℚ}
  (h : w₁ + a * monicOutside (some : μ → Option μ) none (wideCoeff p q) = rename some w)

/-- On the quotient by `(t - x_p)(t - x_q)` the variables act, after the substitution, by the
matrices of the representation of the wide edge. -/
theorem companionRep_wideCoeff_crossSubst_X (m : μ) :
    (companionRep (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
        (hasDegree_wideCoeff p q) h).toAlgHom (crossSubst p q (X m)) = wideGen p q m := by
  show companionAlgHom (some : μ → Option μ) (wideCoeff p q) (crossSubst p q (X m))
    = wideGen p q m
  rw [crossSubst_X, wideGen]
  split_ifs with h1 h2
  · exact companionAlgHom_wideCoeff_X_none p q
  · have e : (X (some p) + X (some q) - X none : MvPolynomial (Option μ) ℚ)
        = rename some (X p + X q) - X none := by
      rw [map_add, rename_X, rename_X]
    rw [e, map_sub, companionAlgHom_rename _ (Option.some_injective μ),
      companionAlgHom_wideCoeff_X_none]
  · rw [← rename_X, companionAlgHom_rename _ (Option.some_injective μ)]

end Wide

section Arc

variable {w₁ a : MvPolynomial (Option μ) ℚ} {w : MvPolynomial μ ℚ}
  (h : w₁ + a * monicOutside (some : μ → Option μ) none (arcCoeff p) = rename some w)

/-- On the quotient by `t - x_p` the variables act, after the substitution, by themselves. -/
theorem companionRep_arcCoeff_crossSubst_X (m : μ) :
    (companionRep (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
        (hasDegree_arcCoeff p) h).toAlgHom (crossSubst p q (X m))
      = (X m : MvPolynomial μ ℚ) • (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial μ ℚ)) := by
  show companionAlgHom (some : μ → Option μ) (arcCoeff p) (crossSubst p q (X m))
    = (X m : MvPolynomial μ ℚ) • (1 : Matrix (Fin 1) (Fin 1) (MvPolynomial μ ℚ))
  rw [crossSubst_X]
  split_ifs with h1 h2
  · rw [companionAlgHom_arcCoeff_X_none, h1]
  · have e : (X (some p) + X (some q) - X none : MvPolynomial (Option μ) ℚ)
        = rename some (X p + X q) - X none := by
      rw [map_add, rename_X, rename_X]
    rw [e, map_sub, companionAlgHom_rename _ (Option.some_injective μ),
      companionAlgHom_arcCoeff_X_none, ← sub_smul, add_sub_cancel_left, h2]
  · rw [← rename_X, companionAlgHom_rename _ (Option.some_injective μ)]

end Arc

section Maps

variable {w₁ a a' : MvPolynomial (Option μ) ℚ} {w : MvPolynomial μ ℚ}
  (h : w₁ + a * monicOutside (some : μ → Option μ) none (wideCoeff p q) = rename some w)
  (h' : w₁ + a' * monicOutside (some : μ → Option μ) none (arcCoeff p) = rename some w)

omit [DecidableEq μ] in
/-- The multiplication by `t - x_q` from the quotient by `t - x_p` to the quotient by
`(t - x_p)(t - x_q)` has the column `(-x_q, 1)`. -/
theorem mulMatrix_arcCoeff_wideCoeff (c' : Fin 2) (c : Fin 1) :
    (companionDivision (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
        (hasDegree_arcCoeff p) h').mulMatrix
      (companionDivision (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
        (hasDegree_wideCoeff p q) h) (X none - X (some q)) c' c = wideCol q c' () := by
  refine (companionDivision_mulMatrix (arcCoeff p) (Option.some_injective μ)
    notMem_range_some_iff (hasDegree_arcCoeff p) h'
    (companionDivision (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
      (hasDegree_wideCoeff p q) h) (X none - X (some q)) c' c).trans ?_
  show (companionAlgHom (some : μ → Option μ) (wideCoeff p q)
      ((X none - X (some q)) * X none ^ (c : ℕ)) *ᵥ ⇑((companionBasis (wideCoeff p q)).repr 1)) c'
    = wideCol q c' ()
  have e : (X none - X (some q) : MvPolynomial (Option μ) ℚ) * X none ^ (c : ℕ)
      = X none - rename some (X q) := by
    rw [Fin.val_eq_zero c, pow_zero, mul_one, rename_X]
  have h1 : ∀ j : Fin 2,
      (companionBasis (wideCoeff p q)).repr 1 j = if (j : ℕ) = 0 then 1 else 0 :=
    companionBasis_repr_one _
  rw [e, map_sub, companionAlgHom_rename _ (Option.some_injective μ),
    companionAlgHom_wideCoeff_X_none, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h1]
  fin_cases c' <;> simp [wideMatrix, wideCol]

omit [DecidableEq μ] in
/-- The quotient map from the quotient by `(t - x_p)(t - x_q)` to the quotient by `t - x_p` has
the row `(1, x_p)`. -/
theorem mulMatrix_wideCoeff_arcCoeff (c' : Fin 1) (c : Fin 2) :
    (companionDivision (Option.some_injective μ) notMem_range_some_iff (wideCoeff p q)
        (hasDegree_wideCoeff p q) h).mulMatrix
      (companionDivision (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
        (hasDegree_arcCoeff p) h') 1 c' c = wideRow p () c := by
  refine (companionDivision_mulMatrix (wideCoeff p q) (Option.some_injective μ)
    notMem_range_some_iff (hasDegree_wideCoeff p q) h
    (companionDivision (Option.some_injective μ) notMem_range_some_iff (arcCoeff p)
      (hasDegree_arcCoeff p) h') 1 c' c).trans ?_
  show (companionAlgHom (some : μ → Option μ) (arcCoeff p) (1 * X none ^ (c : ℕ))
      *ᵥ ⇑((companionBasis (arcCoeff p)).repr 1)) c' = wideRow p () c
  have h1 : ∀ j : Fin 1,
      (companionBasis (arcCoeff p)).repr 1 j = if (j : ℕ) = 0 then 1 else 0 :=
    companionBasis_repr_one _
  rw [one_mul, map_pow, companionAlgHom_arcCoeff_X_none, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, h1, smul_pow, one_pow]
  fin_cases c'
  fin_cases c <;> simp [wideRow]

end Maps

end MatrixFactorization
