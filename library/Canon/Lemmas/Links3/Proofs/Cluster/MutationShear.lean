import Canon.Lemmas.Cluster.Scattering.Mutation.Shear
import Canon.Published2.QuantumCluster.Lattice

/-!
# The shears of a mutation are changes to the mutated basis

A mutation of a seed with the exchange matrix `ε` replaces the basis `e i` by the basis `e' k = -e k`
and `e' i = e i + [ε i k]₊ e k` for `i ≠ k`.  The shears of the proofs have any natural numbers `c i`
in place of the positive parts; all of them come from a column of an exchange matrix.  Starting from
the standard basis, the shear of covectors gives the coordinates in the new basis, the shear of
points those in its dual basis, and the sheared matrix is the matrix of the form in the new basis.
-/

open Matrix Published2.QuantumCluster

namespace Published3.Links.MutationShear

variable {ι : Type*} [DecidableEq ι]

/-- The vectors of the mutated basis, for an exchange matrix whose positive parts in the column `k`
are the numbers `c i`. -/
theorem mutatedBasis_apply {N : Type*} [AddCommGroup N] (e : ι → N) {c : ι → ℕ} {k : ι}
    {ε : Matrix ι ι ℤ} (hε : ∀ i ≠ k, max (ε i k) 0 = c i) (i : ι) :
    mutatedBasis ε k e i = if i = k then -e k else e i + c i • e k := by
  unfold mutatedBasis
  split_ifs with h
  · rfl
  · rw [hε i h, natCast_zsmul]

/-- **All numbers occur**: for natural numbers `c i` there is a skew-symmetric matrix whose positive
parts in the column `k` are the `c i`. -/
theorem exists_exchangeMatrix (k : ι) (c : ι → ℕ) :
    ∃ ε : Matrix ι ι ℤ, (∀ i j, ε i j = -ε j i) ∧ ∀ i ≠ k, max (ε i k) 0 = c i := by
  refine ⟨Matrix.of fun i j => (if j = k then (c i : ℤ) else 0) - if i = k then (c j : ℤ) else 0,
    fun i j => ?_, fun i hi => ?_⟩
  · simp
  · simp [hi]

variable [Fintype ι]

/-- **Points.**  The coordinates of the sheared point are the values of the linear function
`x ↦ x ⬝ᵥ y` on the vectors of the mutated basis, that is, its coordinates in the dual basis. -/
theorem shearPoint_eq {R : Type*} [CommRing R] {k : ι} {c : ι → ℕ} {ε : Matrix ι ι ℤ}
    (hε : ∀ i ≠ k, max (ε i k) 0 = c i) (y : ι → R) (i : ι) :
    _root_.Cluster.shearPoint k c y i =
      mutatedBasis ε k (fun j => (Pi.single j 1 : ι → R)) i ⬝ᵥ y := by
  rw [mutatedBasis_apply _ hε]
  by_cases h : i = k
  · subst h
    simp
  · rw [_root_.Cluster.shearPoint_of_ne h, if_neg h, add_dotProduct, smul_dotProduct,
      single_one_dotProduct, single_one_dotProduct, nsmul_eq_mul]

/-- The shear of points, as a linear map, is that of the matrix whose rows are the vectors of the
mutated basis. -/
theorem shearMap_eq {k : ι} {c : ι → ℕ} {ε : Matrix ι ι ℤ}
    (hε : ∀ i ≠ k, max (ε i k) 0 = c i) : _root_.Cluster.shearMap k c =
      Matrix.mulVecLin (Matrix.of (mutatedBasis ε k fun j => (Pi.single j 1 : ι → ℝ))) :=
  LinearMap.ext fun y => funext fun i => shearPoint_eq hε y i

/-- **Covectors.**  The covector is the combination of the vectors of the mutated basis whose
coefficients are the entries of the sheared covector. -/
theorem sum_shearCovector_smul {k : ι} {c : ι → ℕ} {ε : Matrix ι ι ℤ}
    (hε : ∀ i ≠ k, max (ε i k) 0 = c i) (a : ι → ℤ) :
    ∑ i, _root_.Cluster.shearCovector k c a i •
      mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) i = a := by
  have h : ∀ b : ι → ℤ, ∑ i, b i • mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) i =
      _root_.Cluster.shearCovector k c b := by
    intro b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), mutatedBasis_apply _ hε, if_pos rfl]
    funext l
    have h1 : ∀ i ∈ Finset.univ.erase k,
        (b i • mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) i) l =
        (if l = i then b i else 0) + if l = k then b i * c i else 0 := fun i hi => by
      rw [mutatedBasis_apply _ hε, if_neg (Finset.ne_of_mem_erase hi)]
      simp [Pi.single_apply, mul_add]
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    by_cases hl : l = k
    · subst hl
      simp [_root_.Cluster.shearCovector]
      ring
    · simp [_root_.Cluster.shearCovector, hl]
  rw [h, _root_.Cluster.shearCovector_shearCovector]

/-- **The matrix.**  The sheared matrix has as its entries the values on the vectors of the mutated
basis of the bilinear form with the matrix `B`, for a form with `B k k = 0`. -/
theorem shearMatrix_eq {ex : Finset ι} (B : Matrix ι ex ℤ) {k : ex} (hk : B k k = 0) {c : ι → ℕ}
    {ε : Matrix ι ι ℤ} (hε : ∀ i ≠ (k : ι), max (ε i k) 0 = c i) (i : ι) (j : ex) :
    _root_.Cluster.shearMatrix B k c i j =
      mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) i ⬝ᵥ
        B *ᵥ fun l => mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) j l := by
  have h1 : (fun l : ex => mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) j l) =
      if j = k then -Pi.single k 1 else Pi.single j 1 + (c j : ℤ) • Pi.single k 1 := by
    funext l
    rw [mutatedBasis_apply _ hε]
    by_cases h : j = k
    · rw [if_pos (congrArg Subtype.val h), if_pos h]
      simp [Pi.single_apply]
    · rw [if_neg fun e => h (Subtype.ext e), if_neg h]
      simp [Pi.single_apply]
  have h2 (m : ι) : (B *ᵥ fun l : ex =>
      mutatedBasis ε k (fun j => (Pi.single j 1 : ι → ℤ)) j l) m =
      if j = k then -B m k else B m j + c j * B m k := by
    rw [h1]
    split_ifs
    · rw [mulVec_neg, mulVec_single_one]
      rfl
    · rw [mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one]
      rfl
  rw [mutatedBasis_apply _ hε]
  split_ifs with hi
  · subst hi
    rw [neg_dotProduct, single_one_dotProduct, h2]
    by_cases hj : j = k <;> simp [_root_.Cluster.shearMatrix, hk, hj]
  · rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct, h2, h2]
    by_cases hj : j = k
    · simp [_root_.Cluster.shearMatrix, hk, hj]
    · simp [_root_.Cluster.shearMatrix, hk, hi, hj]
      ring

end Published3.Links.MutationShear
