/-
The matrix of the differential of a direct sum of two based complexes with two terms.
-/
import Canon.Lemmas.KTheory.BaseChangeTwoTerm
import Canon.Lemmas.KTheory.TwistedSimpleBasis

/-!
# The direct sum of two based complexes with two terms

For the direct sum `BasedChainComplex.sum C D` of two based chain complexes, with the bases of the
summands combined, the first summand first:

* `BasedChainComplex.sum_basis_inl`, `BasedChainComplex.sum_basis_inr`,
  `BasedChainComplex.sum_repr_inl`, `BasedChainComplex.sum_repr_inr`,
  `BasedChainComplex.sum_d_apply`: the basis vectors, the coordinates and the differential of the
  direct sum in terms of the summands.
* `BasedChainComplex.exists_matrix_sum_of_two_term`: if `C` and `D` have equal ranks in the
  degrees `n + 1` and `n`, and a ring homomorphism sends the matrices of their differentials to
  the invertible matrices `U` and `V`, it sends the matrix of the differential of the direct sum
  to an invertible matrix, block diagonal, whose determinant is `det U * det V`.
* `BasedChainComplex.scalarUnit_apply_scaledSimple_oneRank`: the matrix of the complex `S → S`,
  `x ↦ a x`, in the degrees `1` and `0` is the `1 × 1` matrix of the image of `a`.
-/

universe u v

open AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

section SumBasis

variable {S : Type v} [Ring S] (C D : BasedChainComplex S)

/-- The first basis vectors of the direct sum are the basis vectors of the first summand. -/
theorem sum_basis_inl (m : ℤ) (i : Fin (C.rank m)) :
    (C.sum D).basis m (finSumFinEquiv (Sum.inl i)) =
      ((C.basis m i, 0) : C.complex.X m × D.complex.X m) := by
  show ((C.basis m).prod (D.basis m)).reindex finSumFinEquiv (finSumFinEquiv (Sum.inl i)) = _
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply]
  rfl

/-- The last basis vectors of the direct sum are the basis vectors of the second summand. -/
theorem sum_basis_inr (m : ℤ) (i : Fin (D.rank m)) :
    (C.sum D).basis m (finSumFinEquiv (Sum.inr i)) =
      ((0, D.basis m i) : C.complex.X m × D.complex.X m) := by
  show ((C.basis m).prod (D.basis m)).reindex finSumFinEquiv (finSumFinEquiv (Sum.inr i)) = _
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply, Sum.elim_inr,
    Function.comp_apply]
  rfl

/-- The first coordinates in the basis of the direct sum. -/
theorem sum_repr_inl (m : ℤ) (x : C.complex.X m × D.complex.X m) (i : Fin (C.rank m)) :
    ((C.sum D).basis m).repr x (finSumFinEquiv (Sum.inl i)) = (C.basis m).repr x.1 i := by
  show (((C.basis m).prod (D.basis m)).reindex finSumFinEquiv).repr x
    (finSumFinEquiv (Sum.inl i)) = _
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl]

/-- The last coordinates in the basis of the direct sum. -/
theorem sum_repr_inr (m : ℤ) (x : C.complex.X m × D.complex.X m) (i : Fin (D.rank m)) :
    ((C.sum D).basis m).repr x (finSumFinEquiv (Sum.inr i)) = (D.basis m).repr x.2 i := by
  show (((C.basis m).prod (D.basis m)).reindex finSumFinEquiv).repr x
    (finSumFinEquiv (Sum.inr i)) = _
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr]

/-- The differential of the direct sum acts on each summand. -/
theorem sum_d_apply (i j : ℤ) (x : C.complex.X i × D.complex.X i) :
    ((C.sum D).complex.d i j).hom x = ((C.complex.d i j).hom x.1, (D.complex.d i j).hom x.2) :=
  rfl

end SumBasis

section SumMatrix

variable {S : Type v} [Ring S] {R : Type u} [CommRing R] (f : S →+* R)
  (C D : BasedChainComplex S)

/-- The matrix of the differential of a direct sum of two complexes with two terms, in the bases
of the sum, after a ring homomorphism: the block diagonal matrix of the matrices of the
summands; its determinant is the product of their determinants. -/
theorem exists_matrix_sum_of_two_term (n : ℤ) (hrC : C.rank (n + 1) = C.rank n)
    (hrD : D.rank (n + 1) = D.rank n) (hr : (C.sum D).rank (n + 1) = (C.sum D).rank n)
    (U : GL (Fin (C.rank (n + 1))) R) (V : GL (Fin (D.rank (n + 1))) R)
    (hU : ∀ i j, (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((C.basis n).repr
        ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) (finCongr hrC i))))
    (hV : ∀ i j, (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((D.basis n).repr
        ((D.complex.d (n + 1) n).hom (D.basis (n + 1) j)) (finCongr hrD i)))) :
    ∃ W : GL (Fin ((C.sum D).rank (n + 1))) R,
      (∀ i j, (W : Matrix (Fin ((C.sum D).rank (n + 1))) (Fin ((C.sum D).rank (n + 1))) R) i j =
        f (MulOpposite.unop (((C.sum D).basis n).repr
          (((C.sum D).complex.d (n + 1) n).hom ((C.sum D).basis (n + 1) j)) (finCongr hr i)))) ∧
      Matrix.GeneralLinearGroup.det W =
        Matrix.GeneralLinearGroup.det U * Matrix.GeneralLinearGroup.det V := by
  have hdet : (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) 0 0
        (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R))).det =
      (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R).det *
        (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R).det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  have hunit : IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) 0 0
        (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R))).det := by
    rw [hdet]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 U.isUnit).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 V.isUnit)
  have hl : ∀ i : Fin (C.rank (n + 1)), finCongr hr (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (finCongr hrC i)) := fun i => Fin.ext rfl
  have hrt : ∀ i : Fin (D.rank (n + 1)), finCongr hr (finSumFinEquiv (Sum.inr i)) =
      finSumFinEquiv (Sum.inr (finCongr hrD i)) := fun i => Fin.ext (by
    show C.rank (n + 1) + (i : ℕ) = C.rank n + (i : ℕ)
    rw [hrC])
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ hunit, fun i j => ?_, Units.ext hdet⟩
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  refine Eq.trans (show _ = Matrix.fromBlocks
    (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) 0 0
    (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R) a b from by
      show Matrix.reindex finSumFinEquiv finSumFinEquiv _ _ _ = _
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]) ?_
  rcases a with i' | i' <;> rcases b with j' | j'
  · rw [Matrix.fromBlocks_apply₁₁, sum_basis_inl, sum_d_apply, hl, sum_repr_inl]
    exact hU i' j'
  · rw [Matrix.fromBlocks_apply₁₂, sum_basis_inr, sum_d_apply, hl, sum_repr_inl, map_zero,
      map_zero, Finsupp.zero_apply, MulOpposite.unop_zero, map_zero, Matrix.zero_apply]
  · rw [Matrix.fromBlocks_apply₂₁, sum_basis_inl, sum_d_apply, hrt, sum_repr_inr, map_zero,
      map_zero, Finsupp.zero_apply, MulOpposite.unop_zero, map_zero, Matrix.zero_apply]
  · rw [Matrix.fromBlocks_apply₂₂, sum_basis_inr, sum_d_apply, hrt, sum_repr_inr]
    exact hV i' j'

end SumMatrix

section ScaledSimple

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- The matrix of the differential of the complex `S → S`, `x ↦ a x`, in the degrees `1` and
`0`, in its standard bases, after a ring homomorphism `f` with `f a = u`: the scalar matrix of
`u`. -/
theorem scalarUnit_apply_scaledSimple_oneRank (f : S →+* R) (a : S) (u : Rˣ) (hu : f a = u)
    (i j : Fin ((scaledSimple (oneRank 1) (oneRank_finite 1) a).rank (0 + 1))) :
    (scalarUnit ((scaledSimple (oneRank 1) (oneRank_finite 1) a).rank (0 + 1)) u :
        Matrix (Fin ((scaledSimple (oneRank 1) (oneRank_finite 1) a).rank (0 + 1)))
          (Fin ((scaledSimple (oneRank 1) (oneRank_finite 1) a).rank (0 + 1))) R) i j =
      f (MulOpposite.unop (((scaledSimple (oneRank 1) (oneRank_finite 1) a).basis 0).repr
        (((scaledSimple (oneRank 1) (oneRank_finite 1) a).complex.d (0 + 1) 0).hom
          ((scaledSimple (oneRank 1) (oneRank_finite 1) a).basis (0 + 1) j))
        (finCongr (show (scaledSimple (oneRank 1) (oneRank_finite 1) a).rank (0 + 1) =
          (scaledSimple (oneRank 1) (oneRank_finite 1) a).rank 0 from rfl) i))) := by
  have hi : (i : ℕ) < 1 := i.isLt
  have hj : (j : ℕ) < 1 := j.isLt
  have hij : i = j := Fin.ext (by omega)
  have h := twistedSimple_repr_d_basis (oneRank 1) (oneRank_finite 1)
    (fun m => scaleMap (oneRank 1 m) a) 0 (if_neg (by norm_num)) (if_neg (by norm_num))
    rfl i j
  refine Eq.trans ?_ (congrArg (fun x => f (MulOpposite.unop x)) h).symm
  rw [hij, scaleMap_apply, Pi.single_eq_same, one_mul, MulOpposite.unop_op, hu]
  show (Matrix.scalar _ (u : R)) j j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]

end ScaledSimple

end BasedChainComplex
