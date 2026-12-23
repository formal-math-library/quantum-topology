/-
The special linear Lie algebra has a basis with the Cartan matrix of type A.
-/
import Canon.Lemmas.LieAlgebra.Classification.ModelBasis
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The basis of the special linear Lie algebra

In the Lie algebra of the matrices indexed by `Fin (k + 1)` consider, for `i : Fin k`, the matrix
units `E i = single i.castSucc i.succ 1` and `F i = single i.succ i.castSucc 1` next to the
diagonal and the diagonal matrices `H i = single i.castSucc i.castSucc 1 - single i.succ i.succ 1`.
They satisfy the Chevalley relations for the Cartan matrix `CartanMatrix.A k`, the `H i` are
linearly independent, and the `E i`, `F i` generate the Lie algebra of the matrices of trace
zero. Hence `sl (Fin (k + 1)) K` has a basis in the sense of `LieAlgebra.Basis` with matrix
`CartanMatrix.A k`.

The statements are about matrices, so that they can be transported to the other classical Lie
algebras along the embedding of the general linear Lie algebra as a Levi factor.

## Main results

* `Matrix.lie_single_single`: the commutator of two matrix units.
* `LieAlgebra.SpecialLinear.sl_le_of_single_mem`: a Lie algebra of matrices containing the
  `E i` and `F i` contains all matrices of trace zero.
* `LieAlgebra.SpecialLinear.exists_basis_cartanMatrix_A`: the basis of `sl (Fin (k + 1)) K`.
-/

open Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The commutator of two matrix units. -/
lemma lie_single_single (a b c d : n) :
    ⁅single a b (1 : R), single c d (1 : R)⁆ =
      (if b = c then single a d (1 : R) else 0) - if d = a then single c b (1 : R) else 0 := by
  rw [Ring.lie_def]
  by_cases h1 : b = c <;> by_cases h2 : d = a
  · subst h1 h2; simp
  · subst h1; simp [h2, single_mul_single_of_ne]
  · subst h2; simp [h1, single_mul_single_of_ne]
  · simp [h1, h2, single_mul_single_of_ne]

/-- A matrix unit is an eigenvector of the adjoint action of a diagonal matrix unit. -/
lemma lie_single_self_single (p a b : n) :
    ⁅single p p (1 : R), single a b (1 : R)⁆ =
      ((if p = a then 1 else 0) - if p = b then 1 else 0 : ℤ) • single a b (1 : R) := by
  rw [lie_single_single]
  by_cases h1 : p = a <;> by_cases h2 : p = b
  · subst h1 h2; simp
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1]
  · simp [h1, h2, Ne.symm h2]

/-- Diagonal matrix units commute. -/
lemma lie_single_self_single_self (p q : n) :
    ⁅single p p (1 : R), single q q (1 : R)⁆ = 0 := by
  rw [lie_single_single]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Ne.symm h]

end Matrix

namespace LieAlgebra.SpecialLinear

variable (K : Type*) [Field K] (k : ℕ)

/-- The relation `⁅E i, F i⁆ = H i` between the matrix units next to the diagonal. -/
theorem lie_single_castSucc_succ_single_succ_castSucc (i : Fin k) :
    ⁅(Matrix.single i.castSucc i.succ (1 : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      Matrix.single i.succ i.castSucc (1 : K)⁆ =
      Matrix.single i.castSucc i.castSucc 1 - Matrix.single i.succ i.succ 1 := by
  rw [Matrix.lie_single_single]
  simp

/-- The relation `⁅H j, E i⁆ = A i j • E i` with the Cartan matrix of type `A`. -/
theorem lie_single_sub_single_single_castSucc_succ (i j : Fin k) :
    ⁅(Matrix.single j.castSucc j.castSucc (1 : K) - Matrix.single j.succ j.succ 1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) K), Matrix.single i.castSucc i.succ (1 : K)⁆ =
      CartanMatrix.A k i j • Matrix.single i.castSucc i.succ (1 : K) := by
  rw [sub_lie, Matrix.lie_single_self_single, Matrix.lie_single_self_single, ← sub_smul]
  congr 1
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- The relation `⁅H j, F i⁆ = -A i j • F i` with the Cartan matrix of type `A`. -/
theorem lie_single_sub_single_single_succ_castSucc (i j : Fin k) :
    ⁅(Matrix.single j.castSucc j.castSucc (1 : K) - Matrix.single j.succ j.succ 1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) K), Matrix.single i.succ i.castSucc (1 : K)⁆ =
      -CartanMatrix.A k i j • Matrix.single i.succ i.castSucc (1 : K) := by
  rw [sub_lie, Matrix.lie_single_self_single, Matrix.lie_single_self_single, ← sub_smul]
  congr 1
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- The relation `⁅E i, F j⁆ = 0` for `i ≠ j`. -/
theorem lie_single_castSucc_succ_single_succ_castSucc_of_ne {i j : Fin k} (h : i ≠ j) :
    ⁅(Matrix.single i.castSucc i.succ (1 : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      Matrix.single j.succ j.castSucc (1 : K)⁆ = 0 := by
  rw [Matrix.lie_single_single, if_neg, if_neg, sub_zero]
  · simpa [Fin.ext_iff] using fun h' => h (Fin.ext h').symm
  · simpa [Fin.ext_iff] using fun h' => h (Fin.ext h')

section Generation

variable {K k}
variable {S : LieSubalgebra K (Matrix (Fin (k + 1)) (Fin (k + 1)) K)}
  (hE : ∀ i : Fin k, Matrix.single i.castSucc i.succ (1 : K) ∈ S)
  (hF : ∀ i : Fin k, Matrix.single i.succ i.castSucc (1 : K) ∈ S)

include hE in
/-- A Lie algebra of matrices containing the matrix units just above the diagonal contains the
matrix units above the diagonal. -/
lemma single_mem_of_lt (d : ℕ) : ∀ a b : Fin (k + 1), (a : ℕ) + d + 1 = b →
    Matrix.single a b (1 : K) ∈ S := by
  induction d with
  | zero =>
    intro a b hab
    have ha : (a : ℕ) < k := by omega
    have h1 : a = (⟨a, ha⟩ : Fin k).castSucc := rfl
    have h2 : b = (⟨a, ha⟩ : Fin k).succ := Fin.ext (by simp [← hab])
    rw [h1, h2]
    exact hE _
  | succ d ih =>
    intro a b hab
    let c : Fin (k + 1) := ⟨a + d + 1, by omega⟩
    have h1 := ih a c rfl
    have h2 : Matrix.single c b (1 : K) ∈ S := by
      have hc : (c : ℕ) < k := by simp only [c]; omega
      have h1 : c = (⟨c, hc⟩ : Fin k).castSucc := rfl
      have h2 : b = (⟨c, hc⟩ : Fin k).succ := Fin.ext (by simp only [c, Fin.val_succ]; omega)
      rw [h1, h2]
      exact hE _
    have h3 := S.lie_mem h1 h2
    rwa [Matrix.lie_single_single, if_pos rfl, if_neg (by rw [Fin.ext_iff]; omega), sub_zero] at h3

include hF in
/-- A Lie algebra of matrices containing the matrix units just below the diagonal contains the
matrix units below the diagonal. -/
lemma single_mem_of_gt (d : ℕ) : ∀ a b : Fin (k + 1), (b : ℕ) + d + 1 = a →
    Matrix.single a b (1 : K) ∈ S := by
  induction d with
  | zero =>
    intro a b hab
    have hb : (b : ℕ) < k := by omega
    have h1 : b = (⟨b, hb⟩ : Fin k).castSucc := rfl
    have h2 : a = (⟨b, hb⟩ : Fin k).succ := Fin.ext (by simp [← hab])
    rw [h1, h2]
    exact hF _
  | succ d ih =>
    intro a b hab
    let c : Fin (k + 1) := ⟨b + d + 1, by omega⟩
    have h1 := ih c b rfl
    have h2 : Matrix.single a c (1 : K) ∈ S := by
      have hc : (c : ℕ) < k := by simp only [c]; omega
      have h1 : c = (⟨c, hc⟩ : Fin k).castSucc := rfl
      have h2 : a = (⟨c, hc⟩ : Fin k).succ := Fin.ext (by simp only [c, Fin.val_succ]; omega)
      rw [h1, h2]
      exact hF _
    have h3 := S.lie_mem h2 h1
    rwa [Matrix.lie_single_single, if_pos rfl, if_neg (by rw [Fin.ext_iff]; omega), sub_zero] at h3

include hE hF in
/-- A Lie algebra of matrices containing the matrix units next to the diagonal contains all
matrix units off the diagonal. -/
lemma single_mem_of_ne {a b : Fin (k + 1)} (hab : a ≠ b) : Matrix.single a b (1 : K) ∈ S := by
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h) : (a : ℕ) ≠ b) with h | h
  · exact single_mem_of_lt hE (b - a - 1) a b (by omega)
  · exact single_mem_of_gt hF (a - b - 1) a b (by omega)

include hE hF in
/-- A Lie algebra of matrices containing the matrix units next to the diagonal contains the
differences of diagonal matrix units. -/
lemma single_sub_single_mem (a b : Fin (k + 1)) :
    Matrix.single a a (1 : K) - Matrix.single b b (1 : K) ∈ S := by
  by_cases hab : a = b
  · rw [hab, sub_self]; exact zero_mem _
  · have h := S.lie_mem (single_mem_of_ne hE hF hab) (single_mem_of_ne hE hF (Ne.symm hab))
    rwa [Matrix.lie_single_single, if_pos rfl, if_pos rfl] at h

include hE hF in
/-- A Lie algebra of matrices that contains the matrix units next to the diagonal contains all
matrices of trace zero. -/
theorem sl_le_of_single_mem : sl (Fin (k + 1)) K ≤ S := by
  intro X hX
  replace hX : Matrix.trace X = 0 := hX
  have key : X = ∑ a, ∑ b, (Matrix.single a b (X a b) -
      if a = b then X a a • Matrix.single (0 : Fin (k + 1)) 0 (1 : K) else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Matrix.matrix_eq_sum_single, ← Finset.sum_smul]
    change X = X - Matrix.trace X • _
    rw [hX, zero_smul, sub_zero]
  rw [key]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have h := S.smul_mem (X a a) (single_sub_single_mem hE hF a 0)
    rwa [smul_sub, Matrix.smul_single, smul_eq_mul, mul_one] at h
  · rw [if_neg hab, sub_zero]
    have h := S.smul_mem (X a b) (single_mem_of_ne hE hF hab)
    rwa [Matrix.smul_single, smul_eq_mul, mul_one] at h

end Generation

/-- The matrix units next to the diagonal generate the Lie algebra of the matrices of trace
zero. -/
theorem lieSpan_single_eq_sl :
    LieSubalgebra.lieSpan K (Matrix (Fin (k + 1)) (Fin (k + 1)) K)
      (range (fun i : Fin k => Matrix.single i.castSucc i.succ (1 : K)) ∪
        range fun i : Fin k => Matrix.single i.succ i.castSucc (1 : K)) = sl (Fin (k + 1)) K := by
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Matrix.trace_single_eq_of_ne i.castSucc i.succ (1 : K)
        (Fin.castSucc_lt_succ (i := i)).ne
    · exact Matrix.trace_single_eq_of_ne i.succ i.castSucc (1 : K)
        (Fin.castSucc_lt_succ (i := i)).ne'
  · exact sl_le_of_single_mem
      (fun i => LieSubalgebra.subset_lieSpan (Or.inl (mem_range_self i)))
      (fun i => LieSubalgebra.subset_lieSpan (Or.inr (mem_range_self i)))

/-- The diagonal matrices `E i i - E (i+1) (i+1)` are linearly independent. -/
theorem linearIndependent_single_sub_single :
    LinearIndependent K (fun i : Fin k =>
      (Matrix.single i.castSucc i.castSucc (1 : K) - Matrix.single i.succ i.succ 1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) K)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have key : ∀ p : Fin (k + 1), ∑ a ∈ Finset.Iic j.castSucc,
      (Matrix.single p p (1 : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K) a a =
        if p ≤ j.castSucc then 1 else 0 := fun p => by
    simp [Matrix.single_apply, Finset.sum_ite_eq]
  have h := congrArg (fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) K =>
    ∑ a ∈ Finset.Iic j.castSucc, X a a) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
    Finset.sum_const_zero, smul_eq_mul] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, key] at h
  have h2 : ∀ i : Fin k, ((if i ≤ j then (1 : K) else 0) - if i < j then 1 else 0) =
      if i = j then 1 else 0 := fun i => by
    simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simpa [h2] using h

/-- The special linear Lie algebra `sl (Fin (k + 1)) K` has a basis, in the sense of
`LieAlgebra.Basis`, with the Cartan matrix `CartanMatrix.A k`, whose generators are the matrix
units next to the diagonal and the differences of the diagonal ones. -/
theorem exists_basis_cartanMatrix_A_coe [CharZero K] :
    ∃ (H : LieSubalgebra K (sl (Fin (k + 1)) K)) (b : LieAlgebra.Basis (Fin k) H),
      b.A = CartanMatrix.A k ∧ ∀ i, (b.h i : Matrix (Fin (k + 1)) (Fin (k + 1)) K) =
          Matrix.single i.castSucc i.castSucc (1 : K) - Matrix.single i.succ i.succ 1 ∧
        (b.e i : Matrix (Fin (k + 1)) (Fin (k + 1)) K) = Matrix.single i.castSucc i.succ (1 : K) ∧
        (b.f i : Matrix (Fin (k + 1)) (Fin (k + 1)) K) = Matrix.single i.succ i.castSucc (1 : K) :=
  LieSubalgebra.exists_basis_of_generators_coe (sl (Fin (k + 1)) K) (CartanMatrix.A k)
    (fun i => Matrix.single i.castSucc i.castSucc (1 : K) - Matrix.single i.succ i.succ 1)
    (fun i => Matrix.single i.castSucc i.succ (1 : K))
    (fun i => Matrix.single i.succ i.castSucc (1 : K))
    (lieSpan_single_eq_sl K k)
    (LieSubalgebra.matrixTraceForm_nondegenerate_sl (n := Fin (k + 1)) (R := K)
      (by simpa using (Nat.cast_add_one_ne_zero k : ((k : K) + 1) ≠ 0)))
    (linearIndependent_single_sub_single K k)
    (fun i => by simp [CartanMatrix.A])
    (lie_single_castSucc_succ_single_succ_castSucc K k)
    (fun i j => by
      simp only [sub_lie, lie_sub, Matrix.lie_single_self_single_self, sub_self])
    (lie_single_sub_single_single_castSucc_succ K k)
    (lie_single_sub_single_single_succ_castSucc K k)
    (fun i j hij => lie_single_castSucc_succ_single_succ_castSucc_of_ne K k hij)

/-- The special linear Lie algebra `sl (Fin (k + 1)) K` has a basis, in the sense of
`LieAlgebra.Basis`, with the Cartan matrix `CartanMatrix.A k`. -/
theorem exists_basis_cartanMatrix_A [CharZero K] :
    ∃ (H : LieSubalgebra K (sl (Fin (k + 1)) K)) (b : LieAlgebra.Basis (Fin k) H),
      b.A = CartanMatrix.A k :=
  let ⟨H, b, hA, _⟩ := exists_basis_cartanMatrix_A_coe K k
  ⟨H, b, hA⟩

end LieAlgebra.SpecialLinear
