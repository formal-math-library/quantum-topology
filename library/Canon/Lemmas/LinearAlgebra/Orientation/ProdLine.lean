/-
The product orientation of two lines.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod

/-!
# The product orientation of two lines

For two lines `E` and `F` with basis vectors `e` and `f`, the product orientation of the plane
`E × F` is the orientation of the basis `(e, 0)`, `(0, f)`.  This is the form of the defining
property of the product orientation that is convenient for surfaces which are products of two
curves, where bases of the tangent planes are indexed by `Fin 2`.

## Main results

* `Orientation.prod_reindex_finSumFinEquiv_zero`, `Orientation.prod_reindex_finSumFinEquiv_one`:
  the two vectors of the concatenation of a basis of `E` and a basis of `F`, indexed by `Fin 2`.
* `Orientation.prod_orientation_of_finrank_eq_one`: the product of the orientations of `e` and
  `f` is the orientation of any basis of `E × F` with vectors `(e, 0)` and `(0, f)`.
-/

open Module

noncomputable section

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

omit [LinearOrder R] [IsStrictOrderedRing R] [FiniteDimensional R E] [FiniteDimensional R F] in
/-- The first vector of the concatenation of a basis vector `e` of `E` and a basis vector `f` of
`F`, indexed by `Fin 2`, is `(e, 0)`. -/
theorem prod_reindex_finSumFinEquiv_zero (e : Basis (Fin 1) R E) (f : Basis (Fin 1) R F) :
    ((e.prod f).reindex finSumFinEquiv) (0 : Fin 2) = (e 0, 0) := by
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  rw [h, Basis.prod_apply]
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] [FiniteDimensional R E] [FiniteDimensional R F] in
/-- The second vector of the concatenation of a basis vector `e` of `E` and a basis vector `f` of
`F`, indexed by `Fin 2`, is `(0, f)`. -/
theorem prod_reindex_finSumFinEquiv_one (e : Basis (Fin 1) R E) (f : Basis (Fin 1) R F) :
    ((e.prod f).reindex finSumFinEquiv) (1 : Fin 2) = (0, f 0) := by
  rw [Basis.reindex_apply]
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  rw [h, Basis.prod_apply]
  rfl

/-- The product orientation of two lines: if `e` is a basis vector of the line `E` and `f` a
basis vector of the line `F`, then the product of their orientations is the orientation of any
basis of `E × F` whose first vector is `(e, 0)` and whose second vector is `(0, f)`. -/
theorem prod_orientation_of_finrank_eq_one (hE : finrank R E = 1) (hF : finrank R F = 1)
    (hn : finrank R (E × F) = 2) (e : Basis (Fin 1) R E) (f : Basis (Fin 1) R F)
    (b : Basis (Fin 2) R (E × F)) (h0 : b 0 = (e 0, 0)) (h1 : b 1 = (0, f 0)) :
    Orientation.prod (e.reindex (finCongr hE.symm)).orientation
        (f.reindex (finCongr hF.symm)).orientation =
      (b.reindex (finCongr hn.symm)).orientation := by
  rw [prod_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  rw [Basis.reindex_apply, Basis.reindex_apply]
  rcases h : (finSumFinrankEquiv R E F).symm k with i | j
  · have hk : k = finSumFinrankEquiv R E F (Sum.inl i) := by
      rw [← h, Equiv.apply_symm_apply]
    have hi : (i : ℕ) = 0 := by
      have := i.2
      exact Nat.eq_of_le_of_lt_succ (Nat.zero_le _) (this.trans_eq hE)
    have hk0 : (finCongr hn.symm).symm k = 0 := by
      apply Fin.ext
      rw [hk]
      simp [finSumFinrankEquiv, hi]
    rw [hk0, h0, Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, Basis.reindex_apply, LinearMap.inl_apply]
    exact congrArg (fun x => (e x, (0 : F))) (Subsingleton.elim _ _)
  · have hk : k = finSumFinrankEquiv R E F (Sum.inr j) := by
      rw [← h, Equiv.apply_symm_apply]
    have hj : (j : ℕ) = 0 := by
      have := j.2
      exact Nat.eq_of_le_of_lt_succ (Nat.zero_le _) (this.trans_eq hF)
    have hk1 : (finCongr hn.symm).symm k = 1 := by
      apply Fin.ext
      rw [hk]
      simp [finSumFinrankEquiv, hj, hE]
    rw [hk1, h1, Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, Basis.reindex_apply, LinearMap.inr_apply]
    exact congrArg (fun x => ((0 : E), f x)) (Subsingleton.elim _ _)

end Orientation
