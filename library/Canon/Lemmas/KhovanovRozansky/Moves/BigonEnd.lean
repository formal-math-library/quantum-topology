import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.KhovanovRozansky.Degree
import Canon.Lemmas.KhovanovRozansky.Moves.PieceRegular
import Canon.Lemmas.MatrixFactorization.MatrixForm

/-!
# The end of move II for two strands with opposite directions

After the inner variables of the wiring of move IIb have been excluded, what is left is the
tensor product of two Koszul factorizations of rank one over the four ends `a`, `b` (where the
strands enter) and `c`, `d` (where they leave),

  `{l (x_a - x_c), b₁}{1 - n}⟨1⟩ ⊗ {p, (x_d - x_a) + (x_c - x_b)}`,

with `l` a nonzero rational number.  This file shows that every such tensor product whose
potential is the potential `x_cⁿ⁺¹ - x_aⁿ⁺¹ + x_dⁿ⁺¹ - x_bⁿ⁺¹` of the two strands is isomorphic to
the tensor product `L^c_a ⊗ L^d_b` of the factorizations of the two arcs, whatever `b₁` and `p`
are.  The shift turns the first row into `{-b₁, -l (x_a - x_c)}`; rescaling by `l`, adding the
first row to the second and exchanging a multiple `t` of the entries `x_c - x_a`, `x_d - x_b`,
which form a regular sequence, gives the rows of the two arcs.  The composite is written as one
matrix (`KhovanovRozansky.bigonEndMatrix`).

## Main results

* `KhovanovRozansky.exists_bigonEnd_swap`: the polynomial `t`.
* `KhovanovRozansky.nonempty_bigonEnd_iso`: the isomorphism.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

section Matrices

variable {A : Type*} [CommRing A]

/-- The matrix of the isomorphism at the end of move IIb, from `{-l β₁, b₁}⟨1⟩ ⊗ {p, β₁ + β₂}` to
`{π₁, β₁} ⊗ {π₂, β₂}`: the basis elements `e₀ ⊗ f₀`, `e₁ ⊗ f₀`, `e₀ ⊗ f₁`, `e₁ ⊗ f₁` go to
`l e₁ ⊗ f₀`, `e₀ ⊗ f₀ - t e₁ ⊗ f₁`, `l e₁ ⊗ f₁` and `e₀ ⊗ f₁ + e₁ ⊗ f₀`. -/
def bigonEndMatrix (l t : A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  fun h g => (![![!![0, 0; l, 0], !![0, 0; 0, l]], ![!![1, 0; 0, -t], !![0, 1; 1, 0]]] :
    Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) A) g.1 g.2 h.1 h.2

/-- The inverse of `KhovanovRozansky.bigonEndMatrix`, for `l'` the inverse of `l`. -/
def bigonEndMatrixInv (l' t : A) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A :=
  fun g h => (![![!![0, t * l'; 1, 0], !![-l', 0; 0, 1]], ![!![l', 0; 0, 0], !![0, l'; 0, 0]]] :
    Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) A) h.1 h.2 g.1 g.2

/-- The two matrices of the end of move IIb are inverse to each other. -/
theorem bigonEndMatrix_mul_inv {l l' : A} (hl : l * l' = 1) (t : A) :
    bigonEndMatrix l t * bigonEndMatrixInv l' t = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [bigonEndMatrix, bigonEndMatrixInv, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> grind

/-- The two matrices of the end of move IIb are inverse to each other, in the other order. -/
theorem bigonEndMatrixInv_mul {l l' : A} (hl : l * l' = 1) (t : A) :
    bigonEndMatrixInv l' t * bigonEndMatrix l t = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [bigonEndMatrix, bigonEndMatrixInv, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> grind

/-- The matrix of the end of move IIb intertwines the matrices of the differentials of
`{a₁, b₁}⟨1⟩ ⊗ {p, e}` and of `{π₁, β₁} ⊗ {π₂, β₂}`, when `a₁ = -l β₁`, `e = β₁ + β₂`,
`π₂ = p + t β₁` and `π₁ = p - l b₁ - t β₂`. -/
theorem bigonEndMatrix_mul (l t a₁ b₁ p e β₁ β₂ π₁ π₂ : A) (ha : a₁ = -(l * β₁))
    (he : e = β₁ + β₂) (h₂ : π₂ = p + t * β₁) (h₁ : π₁ = p - l * b₁ - t * β₂) :
    bigonEndMatrix l t *
        (Matrix.kroneckerMap (· * ·) (-!![0, b₁; a₁, 0]) (1 : Matrix (Fin 2) (Fin 2) A)
          + Matrix.kroneckerMap (· * ·) !![-1, 0; 0, 1] !![0, e; p, 0])
      = (Matrix.kroneckerMap (· * ·) !![0, β₁; π₁, 0] (1 : Matrix (Fin 2) (Fin 2) A)
          + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] !![0, β₂; π₂, 0]) * bigonEndMatrix l t := by
  subst ha he h₂ h₁
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [bigonEndMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply] <;> grind

end Matrices

section Graded

variable {ι : Type}

/-- The entries of the matrix of the end of move IIb vanish outside the blocks allowed by the
parities and are homogeneous of the degrees prescribed by the degrees of the basis elements. -/
theorem bigonEndMatrix_graded (n : ℕ) {l t : MvPolynomial ι ℚ} (hl : HasDegree l 0)
    (ht : HasDegree t (2 * n - 2)) (g h : Fin 2 × Fin 2) :
    ((if h.1 = 0 then (0 : ZMod 2) else 1) + (if h.2 = 0 then 0 else 1)
        ≠ (if g.1 = 0 then 0 else 1) + 1 + (if g.2 = 0 then 0 else 1) →
          bigonEndMatrix l t h g = 0) ∧
      HasDegree (bigonEndMatrix l t h g)
        ((if g.1 = 0 then 0 else (n : ℤ) + 1 - 2) + (1 - n)
            + (if g.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n)
          - ((if h.1 = 0 then 0 else (n : ℤ) + 1 - 2 * n)
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))) := by
  obtain ⟨i, i'⟩ := h
  obtain ⟨k, k'⟩ := g
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> fin_cases k' <;> refine ⟨?_, ?_⟩
  all_goals simp [bigonEndMatrix]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact hl.congr (by ring)
    | exact ht.neg.congr (by ring)
    | decide

/-- The entries of the inverse matrix of the end of move IIb vanish outside the blocks allowed by
the parities and are homogeneous of the degrees prescribed by the degrees of the basis
elements. -/
theorem bigonEndMatrixInv_graded (n : ℕ) {l' t : MvPolynomial ι ℚ} (hl : HasDegree l' 0)
    (ht : HasDegree t (2 * n - 2)) (h g : Fin 2 × Fin 2) :
    ((if g.1 = 0 then (0 : ZMod 2) else 1) + 1 + (if g.2 = 0 then 0 else 1)
        ≠ (if h.1 = 0 then 0 else 1) + (if h.2 = 0 then 0 else 1) →
          bigonEndMatrixInv l' t g h = 0) ∧
      HasDegree (bigonEndMatrixInv l' t g h)
        ((if h.1 = 0 then 0 else (n : ℤ) + 1 - 2 * n)
            + (if h.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n)
          - ((if g.1 = 0 then 0 else (n : ℤ) + 1 - 2) + (1 - n)
            + (if g.2 = 0 then 0 else (n : ℤ) + 1 - 2 * n))) := by
  obtain ⟨i, i'⟩ := h
  obtain ⟨k, k'⟩ := g
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> fin_cases k' <;> refine ⟨?_, ?_⟩
  all_goals simp [bigonEndMatrixInv]
  all_goals first
    | exact HasDegree.zero _
    | exact HasDegree.one.congr (by ring)
    | exact hl.congr (by ring)
    | exact hl.neg.congr (by ring)
    | exact (ht.mul hl).congr (by ring)
    | decide
    | exact fun h => (h (by decide)).elim

end Graded

section Iso

open MvPolynomial

variable {ι : Type} {n : ℕ} {a b c d : ι} {l : ℚ} {b₁ p : MvPolynomial ι ℚ}

/-- **The row exchange at the end of move IIb.**  Let `a`, `b` be the variables at which two
strands enter and `c`, `d` those at which they leave.  If the rows `{l (x_a - x_c), b₁}` and
`{p, (x_d - x_a) + (x_c - x_b)}` have the potential of the two strands, then they differ from the
rows `{π_{ca}, x_c - x_a}`, `{π_{db}, x_d - x_b}` of the two arcs by one polynomial `t`: the
entries `x_c - x_a`, `x_d - x_b` form a regular sequence. -/
theorem exists_bigonEnd_swap (hba : b ≠ a) (hca : c ≠ a) (hdb : d ≠ b)
    (hda : d ≠ a) (hp : HasDegree p (2 * n))
    (hw : C l * (X a - X c) * b₁ + p * (X d - X a + (X c - X b))
      = X c ^ (n + 1) - X a ^ (n + 1) + (X d ^ (n + 1) - X b ^ (n + 1))) :
    ∃ t : MvPolynomial ι ℚ, HasDegree t (2 * n - 2) ∧
      arcPoly n (X d) (X b) = p + t * (X c - X a) ∧
      arcPoly n (X c) (X a) = p - C l * b₁ - t * (X d - X b) := by
  have h₁ := arcPoly_mul_sub n (X c : MvPolynomial ι ℚ) (X a)
  have h₂ := arcPoly_mul_sub n (X d : MvPolynomial ι ℚ) (X b)
  have key : (X d - X b) * (arcPoly n (X d) (X b) - p)
      = (X c - X a) * (p - C l * b₁ - arcPoly n (X c) (X a)) := by
    linear_combination h₁ + h₂ - hw
  have hmem : (X d - X b) * (arcPoly n (X d) (X b) - p)
      ∈ Ideal.span (∅ : Set (MvPolynomial ι ℚ)) ⊔ Ideal.span {X c - X a} := by
    rw [key]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hdiv := (regular_arcs (∅ : Set (MvPolynomial ι ℚ)) c d b a hba hca hdb hda
    (fun q hq => absurd hq (Set.notMem_empty q))).2 _ hmem
  rw [Ideal.span_empty, bot_sup_eq, Ideal.mem_span_singleton] at hdiv
  obtain ⟨t, ht⟩ := hdiv
  have hne : (X c - X a : MvPolynomial ι ℚ) ≠ 0 := by
    intro h0
    exact hca (X_injective (sub_eq_zero.mp h0))
  refine ⟨t, ?_, ?_, ?_⟩
  · refine (HasDegree.of_mul_eq (((HasDegree.X c).sub (HasDegree.X a))) hne
      ((hasDegree_arcPoly n (HasDegree.X d) (HasDegree.X b)).sub hp) ?_)
    rw [ht, mul_comm]
  · linear_combination ht
  · have h3 : (X c - X a) * ((X d - X b) * t) = (X c - X a) * (p - C l * b₁
        - arcPoly n (X c) (X a)) := by
      rw [← key, ht]
      ring
    have h4 := mul_left_cancel₀ hne h3
    linear_combination h4

/-- The matrix of the parity operator of a Koszul factorization of rank one. -/
theorem diagonal_paritySign_fin_two :
    Matrix.diagonal (fun g : Fin 2 =>
        ((paritySign (if g = 0 then 0 else 1) : ℤ) : MvPolynomial ι ℚ)) = !![1, 0; 0, -1] := by
  refine Matrix.ext fun i i' => ?_
  fin_cases i <;> fin_cases i' <;> simp [paritySign, show (1 : ZMod 2) ≠ 0 by decide]

/-- The matrix of the parity operator of the shift of a Koszul factorization of rank one. -/
theorem diagonal_paritySign_fin_two_add_one :
    Matrix.diagonal (fun g : Fin 2 =>
        ((paritySign ((if g = 0 then 0 else 1) + 1) : ℤ) : MvPolynomial ι ℚ))
      = !![-1, 0; 0, 1] := by
  refine Matrix.ext fun i i' => ?_
  fin_cases i <;> fin_cases i' <;>
    simp [paritySign, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

/-- The matrix of the differential of the source of the end isomorphism of move IIb: the tensor
product of the shift of a Koszul factorization `{a₁, b₁}`, with its grading shifted and its
potential rewritten, and of a Koszul factorization `{p, e}`. -/
theorem toMatrix_bigonEnd_source_d {a₁ e w₀ w : MvPolynomial ι ℚ} (ha₁ : HasDegree a₁ 2)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - 2)) (hp : HasDegree p (2 * n))
    (he : HasDegree e (2 * (n + 1) - 2 * n)) (j : ℤ) (h₀ : a₁ * b₁ = w₀)
    (hw : w₀ + p * e = w) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (((((koszul n a₁ b₁ 2 ha₁ hb₁).gradingShift j).ofEq h₀).shift.tensor
          (koszul n p e (2 * n) hp he)).ofEq hw).d
      = Matrix.kroneckerMap (· * ·) (-!![0, b₁; a₁, 0])
            (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
          + Matrix.kroneckerMap (· * ·) !![-1, 0; 0, 1] !![0, e; p, 0] := by
  refine (@GradedFactorization.toMatrix_tensor_d ι n _ _
    (((koszul n a₁ b₁ 2 ha₁ hb₁).gradingShift j).ofEq h₀).shift (koszul n p e (2 * n) hp he)
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))).trans ?_
  congr 1
  · congr 1
    refine ((LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))).map_neg
        (Matrix.toLin' !![0, b₁; a₁, 0])).trans ?_
    exact congrArg Neg.neg (LinearMap.toMatrix'_toLin' _)
  · congr 1
    · exact diagonal_paritySign_fin_two_add_one
    · exact LinearMap.toMatrix'_toLin' _

/-- The matrix of the differential of the tensor product of the factorizations of two arcs. -/
theorem toMatrix_arc_tensor_arc_d (n : ℕ) (a b c d : ι) {w : MvPolynomial ι ℚ}
    (hw' : (X c : MvPolynomial ι ℚ) ^ (n + 1) - X a ^ (n + 1)
      + (X d ^ (n + 1) - X b ^ (n + 1)) = w) :
    LinearMap.toMatrix
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
          (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)))
        (((arcFactorizationB n c a).tensor (arcFactorizationB n d b)).ofEq hw').d
      = Matrix.kroneckerMap (· * ·) !![0, X c - X a; arcPoly n (X c) (X a), 0]
            (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
          + Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1]
            !![0, X d - X b; arcPoly n (X d) (X b), 0] := by
  refine (@GradedFactorization.toMatrix_tensor_d ι n _ _
    (arcFactorizationB n c a) (arcFactorizationB n d b)
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))
    (inferInstanceAs (Fintype (Fin 2))) (inferInstanceAs (DecidableEq (Fin 2)))).trans ?_
  congr 1
  · congr 1
    exact LinearMap.toMatrix'_toLin' _
  · congr 1
    · exact diagonal_paritySign_fin_two
    · exact LinearMap.toMatrix'_toLin' _

/-- **The end of move IIb.**  Let `a`, `b` be the variables at which two strands enter and `c`,
`d` those at which they leave.  If the rows `{l (x_a - x_c), b₁}` and
`{p, (x_d - x_a) + (x_c - x_b)}`, with `l` a nonzero rational number, have the potential of the
two strands, then the tensor product of the first, with its degrees raised by `1 - n` and its
`ℤ/2`-grading shifted once, and of the second is isomorphic to the tensor product of the
factorizations of the arcs from `a` to `c` and from `b` to `d`. -/
theorem nonempty_bigonEnd_iso (hba : b ≠ a) (hca : c ≠ a) (hdb : d ≠ b)
    (hda : d ≠ a) (hl : l ≠ 0) (ha₁ : HasDegree (C l * (X a - X c) : MvPolynomial ι ℚ) 2)
    (hb₁ : HasDegree b₁ (2 * (n + 1) - 2)) (hp : HasDegree p (2 * n))
    (he : HasDegree (X d - X a + (X c - X b) : MvPolynomial ι ℚ) (2 * (n + 1) - 2 * n))
    {w₀ w : MvPolynomial ι ℚ} (h₀ : C l * (X a - X c) * b₁ = w₀)
    (hw : w₀ + p * (X d - X a + (X c - X b)) = w)
    (hw' : (X c : MvPolynomial ι ℚ) ^ (n + 1) - X a ^ (n + 1)
      + (X d ^ (n + 1) - X b ^ (n + 1)) = w) :
    Nonempty (((((koszul n (C l * (X a - X c)) b₁ 2 ha₁ hb₁).gradingShift (1 - n)).ofEq
          h₀).shift.tensor (koszul n p (X d - X a + (X c - X b)) (2 * n) hp he)).ofEq hw
      ≅ ((arcFactorizationB n c a).tensor (arcFactorizationB n d b)).ofEq hw') := by
  obtain ⟨t, ht, h₂, h₁⟩ := exists_bigonEnd_swap hba hca hdb hda hp
    (show C l * (X a - X c) * b₁ + p * (X d - X a + (X c - X b)) = _ by
      rw [h₀, hw, hw'])
  have hll : (C l : MvPolynomial ι ℚ) * C l⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hl, C_1]
  refine ⟨@GradedFactorization.isoOfBasisMatrix ι n _
    (((((koszul n (C l * (X a - X c)) b₁ 2 ha₁ hb₁).gradingShift (1 - n)).ofEq
        h₀).shift.tensor (koszul n p (X d - X a + (X c - X b)) (2 * n) hp he)).ofEq hw)
    (((arcFactorizationB n c a).tensor (arcFactorizationB n d b)).ofEq hw')
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (inferInstanceAs (Fintype (Fin 2 × Fin 2))) (inferInstanceAs (DecidableEq (Fin 2 × Fin 2)))
    (bigonEndMatrix (C l) t) (bigonEndMatrixInv (C l⁻¹) t)
    (bigonEndMatrix_mul_inv hll t) (bigonEndMatrixInv_mul hll t)
    (fun g h => bigonEndMatrix_graded n (HasDegree.C l) ht g h)
    (fun h g => bigonEndMatrixInv_graded n (HasDegree.C l⁻¹) ht h g) ?_⟩
  calc _ = bigonEndMatrix (C l) t * _ :=
        congrArg (bigonEndMatrix (C l) t * ·)
          (toMatrix_bigonEnd_source_d ha₁ hb₁ hp he (1 - n) h₀ hw)
    _ = _ := bigonEndMatrix_mul (C l) t _ b₁ p _ (X c - X a) (X d - X b) _ _ (by ring) (by ring)
      h₂ h₁
    _ = _ := congrArg (· * bigonEndMatrix (C l) t) (toMatrix_arc_tensor_arc_d n a b c d hw').symm

end Iso

end KhovanovRozansky
