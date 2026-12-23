import Canon.Algebra.Homology.BasedChainComplex
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.Data.Int.Interval

/-!
# Based chain complexes in all integral degrees

A `Canon.BasedChainComplex` over a commutative ring is a finite sequence of matrices. An official
`BasedChainComplex` is a complex of right modules with bases in the degrees of all integers. The
matrices of its differentials in the degrees from `0` on make up a complex of matrices
(`ofBased`), and every complex of matrices is that of an official one without basis vectors in
negative degrees (`ofBased_toBased`).

## Main definitions

* `Published2.Links.Torsion.ofBased`: the complex of the matrices of an official based complex.
* `Published2.Links.Torsion.toBased`: the official based complex of a complex of matrices.
-/

open MulOpposite

noncomputable section

universe u

namespace Published2.Links.Torsion

variable {R : Type u} [CommRing R]

section OfBased

variable (C : BasedChainComplex R) (m : ℕ) (hm : ∀ i : ℕ, m < i → C.rank i = 0)

/-- The differential of a basis vector of an official based complex in the basis of the next
degree. -/
def entry (i : ℕ) (k : Fin (C.rank i)) (j : Fin (C.rank (i + 1 : ℕ))) : R :=
  unop ((C.basis i).repr ((C.complex.d (i + 1 : ℕ) i).hom (C.basis (i + 1 : ℕ) j)) k)

/-- The boundary of a basis vector is the combination of basis vectors given by a column of the
matrix. -/
theorem d_basis_eq_sum (i : ℕ) (j : Fin (C.rank (i + 1 : ℕ))) :
    (C.complex.d (i + 1 : ℕ) i).hom (C.basis (i + 1 : ℕ) j) =
      ∑ k, op (entry C i k j) • C.basis i k :=
  ((C.basis i).sum_repr _).symm

/-- The complex of the matrices of an official based complex, whose basis vectors have degree at
most `m`. -/
def ofBased : Canon.BasedChainComplex R where
  length := m
  rank i := C.rank i
  rank_eq_zero := hm
  differential i := Matrix.of (entry C i)
  differential_mul i := by
    ext k j
    have h : (C.complex.d (i + 1 : ℕ) i).hom
        ((C.complex.d (i + 2 : ℕ) (i + 1 : ℕ)).hom (C.basis (i + 2 : ℕ) j)) = 0 := by
      rw [← ModuleCat.comp_apply, C.complex.d_comp_d]
      rfl
    rw [d_basis_eq_sum C (i + 1), map_sum] at h
    simp only [map_smul, d_basis_eq_sum C i] at h
    have h' := congrArg (fun x => unop ((C.basis i).repr x k)) h
    simpa [Matrix.mul_apply, mul_comm, Finsupp.single_apply] using h'

end OfBased

section ToBased

variable (B : Canon.BasedChainComplex R)

/-- The number of basis vectors of a complex of matrices in the degree of an integer. -/
def rank : ℤ → ℕ
  | .ofNat i => B.rank i
  | .negSucc _ => 0

/-- The matrix of the differential from degree `n + 1` to degree `n`. -/
def differential : ∀ n : ℤ, Matrix (Fin (rank B n)) (Fin (rank B (n + 1))) R
  | .ofNat i => B.differential i
  | .negSucc _ => 0

/-- Two successive differentials compose to zero. -/
theorem differential_mul : ∀ n : ℤ, differential B n * differential B (n + 1) = 0
  | .ofNat i => B.differential_mul i
  | .negSucc _ => Matrix.zero_mul _

/-- The official based complex of a complex of matrices: the columns of coordinates, with their
standard bases. -/
def toBased : BasedChainComplex R where
  complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (rank B n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom ((differential B n).map op).mulVecLin) fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul]
      have h := congrArg (fun A => A.map (RingEquiv.toOpposite R)) (differential_mul B n)
      rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at h
      exact (congrArg (fun A => ModuleCat.ofHom (Matrix.mulVecLin A)) h).trans
        (congrArg ModuleCat.ofHom Matrix.mulVecLin_zero)
  rank := rank B
  finite_support := by
    refine (Set.finite_Icc (0 : ℤ) B.length).subset ?_
    rintro (i | i) h
    · refine ⟨Int.natCast_nonneg i, ?_⟩
      by_contra h'
      exact h (B.rank_eq_zero i (by simpa using h'))
    · exact absurd rfl h
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (rank B n))

/-- The entries of the matrices of `toBased B` are those of `B`. -/
theorem entry_toBased (i : ℕ) (k : Fin (B.rank i)) (j : Fin (B.rank (i + 1))) :
    entry (toBased B) i k j = B.differential i k j := by
  have h : (toBased B).complex.d (i + 1 : ℕ) i =
      ModuleCat.ofHom ((B.differential i).map op).mulVecLin :=
    ChainComplex.of_d (fun n : ℤ => ModuleCat.of Rᵐᵒᵖ (Fin (rank B n) → Rᵐᵒᵖ))
      (fun n => ModuleCat.ofHom ((differential B n).map op).mulVecLin) i
  have h' : (toBased B).basis (i + 1 : ℕ) j = Pi.single j 1 := Pi.basisFun_apply ..
  unfold entry
  rw [h, h']
  change unop (((B.differential i).map op).mulVec (Pi.single j 1) k) = _
  simp

/-- Every complex of matrices is that of an official based complex without basis vectors in
negative degrees. -/
theorem ofBased_toBased : ofBased (toBased B) B.length B.rank_eq_zero = B := by
  have h : (fun i => Matrix.of (entry (toBased B) i)) = B.differential :=
    funext fun i => Matrix.ext (entry_toBased B i)
  unfold ofBased
  congr 1

end ToBased

end Published2.Links.Torsion
