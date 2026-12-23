import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# Generating the Lie algebra of traceless skew-Hermitian matrices

Elementary lemmas on real subspaces `L` of complex square matrices that are closed under
commutators. The Lie algebra `su(N)` of traceless skew-Hermitian matrices is spanned by the root
vectors `suA j k = E_jk - E_kj`, `suS j k = i (E_jk + E_kj)` and the diagonal matrices
`suD j k = i (E_jj - E_kk)`; two indices are *linked* in `L` when both root vectors of the pair
lie in `L`.

* `JonesRep.mem_of_linked`: if all pairs of a set `T` of indices are linked in `L`, then `L`
  contains all traceless skew-Hermitian matrices supported on `T`.
* `JonesRep.linked_of_col_isolated`, `JonesRep.linked_of_row_isolated_pair`: absorbing one more
  index into a set of linked indices.
* `JonesRep.linked_of_bridge`: `su(m₁) ⊕ su(m₂)` and one matrix with a nonzero mixed entry
  generate `su(m₁ + m₂)`, unless `(m₁, m₂)` is `(1, 1)` or `(2, 2)`.
* `JonesRep.mem_of_ideal`: the Lie algebra `su(N)` is simple.
* `JonesRep.single_mem_of_separated`: a subalgebra of a product of Lie algebras `su(N_i)` that
  projects onto every factor and separates the factors is the whole product.
-/

namespace JonesRep

open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The skew-symmetric root vector `E_jk - E_kj`. -/
def suA (j k : N) : Matrix N N ℂ := single j k 1 - single k j 1

/-- The root vector `i (E_jk + E_kj)`. -/
def suS (j k : N) : Matrix N N ℂ := Complex.I • (single j k 1 + single k j 1)

/-- The diagonal matrix `i (E_jj - E_kk)`. -/
def suD (j k : N) : Matrix N N ℂ := Complex.I • (single j j 1 - single k k 1)

omit [Fintype N] in
/-- Exchanging the two indices changes the sign of the skew-symmetric root vector. -/
theorem suA_swap (j k : N) : suA k j = -suA j k := by
  unfold suA; abel

omit [Fintype N] in
/-- The root vector `i (E_jk + E_kj)` is symmetric in its two indices. -/
theorem suS_swap (j k : N) : suS k j = suS j k := by
  unfold suS; rw [add_comm]

omit [Fintype N] in
/-- The diagonal matrix `i (E_jj - E_kk)` vanishes when the two indices coincide. -/
theorem suD_self (j : N) : suD j j = 0 := by
  unfold suD; rw [sub_self, smul_zero]

/-- For distinct `j`, `k`, `l`, the commutator of the skew-symmetric root vectors of `(j, k)` and
`(k, l)` is that of `(j, l)`. -/
theorem suA_bracket_suA {j k l : N} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    suA j k * suA k l - suA k l * suA j k = suA j l := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hjk, hkl, hjl, hjk.symm, hkl.symm, hjl.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- For distinct `j`, `k`, `l`, the commutator of `E_jk - E_kj` with `i (E_kl + E_lk)` is
`i (E_jl + E_lj)`. -/
theorem suA_bracket_suS {j k l : N} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l) :
    suA j k * suS k l - suS k l * suA j k = suS j l := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hjk, hkl, hjl, hjk.symm, hkl.symm, hjl.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- The commutator of the two root vectors of a pair `j ≠ k` is twice the diagonal matrix of
the pair. -/
theorem suA_bracket_suS_self {j k : N} (hjk : j ≠ k) :
    suA j k * suS j k - suS j k * suA j k = (2 : ℝ) • suD j k := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hjk, hjk.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- The commutator of the diagonal matrix of a pair `j ≠ k` with `E_jk - E_kj` is twice
`i (E_jk + E_kj)`. -/
theorem suD_bracket_suA {j k : N} (hjk : j ≠ k) :
    suD j k * suA j k - suA j k * suD j k = (2 : ℝ) • suS j k := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hjk, hjk.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- The commutator of the diagonal matrix of a pair `j ≠ k` with `i (E_jk + E_kj)` is minus
twice `E_jk - E_kj`. -/
theorem suD_bracket_suS {j k : N} (hjk : j ≠ k) :
    suD j k * suS j k - suS j k * suD j k = (-2 : ℝ) • suA j k := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hjk, hjk.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- A real subspace of matrices that is closed under commutators. -/
def LieClosed (L : Submodule ℝ (Matrix N N ℂ)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L

/-- The two root vectors of the pair `j`, `k` lie in `L`. -/
def Linked (L : Submodule ℝ (Matrix N N ℂ)) (j k : N) : Prop :=
  suA j k ∈ L ∧ suS j k ∈ L

variable {L : Submodule ℝ (Matrix N N ℂ)}

omit [Fintype N] in
/-- Being linked in a subspace is symmetric in the two indices. -/
theorem Linked.symm {j k : N} (h : Linked L j k) : Linked L k j := by
  refine ⟨?_, ?_⟩
  · rw [suA_swap]; exact L.neg_mem h.1
  · rw [suS_swap]; exact h.2

/-- Being linked in a subspace closed under commutators is transitive on distinct indices. -/
theorem Linked.trans (hL : LieClosed L) {j k l : N} (hjk : j ≠ k) (hkl : k ≠ l) (hjl : j ≠ l)
    (h1 : Linked L j k) (h2 : Linked L k l) : Linked L j l := by
  refine ⟨?_, ?_⟩
  · rw [← suA_bracket_suA hjk hkl hjl]; exact hL _ h1.1 _ h2.1
  · rw [← suA_bracket_suS hjk hkl hjl]; exact hL _ h1.1 _ h2.2

/-- The diagonal matrix of a linked pair of distinct indices lies in a subspace closed under
commutators. -/
theorem Linked.suD_mem (hL : LieClosed L) {j k : N} (hjk : j ≠ k) (h : Linked L j k) :
    suD j k ∈ L := by
  have h1 : (2 : ℝ) • suD j k ∈ L := by
    rw [← suA_bracket_suS_self hjk]; exact hL _ h.1 _ h.2
  have h2 := L.smul_mem (1 / 2 : ℝ) h1
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h2

omit [Fintype N] in
/-- A skew-Hermitian pair of off-diagonal entries is a real combination of root vectors. -/
theorem single_sub_single_star (a b : N) (w : ℂ) :
    single a b w - single b a (star w) = w.re • suA a b + w.im • suS a b := by
  ext c d
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, single_apply, suA, suS]
  split_ifs <;> simp [Complex.ext_iff, mul_add]

/-- The traceless skew-Hermitian matrices supported on a set `T` of indices all of whose pairs
are linked in `L` lie in `L`. -/
theorem mem_of_root_mem {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k ∧ suD j k ∈ L) {W : Matrix N N ℂ}
    (hW : Wᴴ = -W) (htr : W.trace = 0) (hsupp : ∀ a b, W a b ≠ 0 → a ∈ T ∧ b ∈ T) : W ∈ L := by
  have hstar : ∀ a b, star (W a b) = -W b a := by
    intro a b
    have := congrFun (congrFun hW b) a
    simpa [conjTranspose_apply] using this
  -- the diagonal part
  have hdiag : ∑ a, single a a (W a a) ∈ L := by
    rcases T.eq_empty_or_nonempty with hT0 | ⟨j₀, hj₀⟩
    · have : ∀ a, W a a = 0 := by
        intro a
        by_contra h
        have := (hsupp a a h).1
        simp [hT0] at this
      simp [this]
    · have hre : ∀ a, W a a = ((W a a).im : ℂ) * Complex.I := by
        intro a
        have h := hstar a a
        apply Complex.ext
        · have := congrArg Complex.re h
          simp at this
          simp
          linarith
        · simp
      have hsum : ∑ a, (W a a).im = 0 := by
        have := congrArg Complex.im htr
        simpa [Matrix.trace, Complex.im_sum] using this
      have heq : ∑ a, single a a (W a a) = ∑ a, (W a a).im • suD a j₀ := by
        have h1 : ∀ a, (W a a).im • suD a j₀ =
            single a a (W a a) - (W a a).im • (Complex.I • single j₀ j₀ (1 : ℂ)) := by
          intro a
          have h2 : single a a (W a a) = (W a a).im • (Complex.I • single a a (1 : ℂ)) := by
            conv_lhs => rw [hre a]
            rw [← Complex.coe_smul, smul_smul, smul_single, smul_eq_mul, mul_one]
          rw [h2, suD, smul_sub, smul_sub]
        simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul, sub_zero]
      rw [heq]
      refine L.sum_mem fun a _ => ?_
      by_cases ha : W a a = 0
      · simp [ha]
      · by_cases haj : a = j₀
        · rw [haj, suD_self, smul_zero]; exact L.zero_mem
        · exact L.smul_mem _ (hT a (hsupp a a ha).1 j₀ hj₀ haj).2
  -- the off-diagonal part
  have hoff : ∀ a b, (if a = b then 0 else single a b (W a b) - single b a (star (W a b))) ∈ L := by
    intro a b
    split_ifs with hab
    · exact L.zero_mem
    · rw [single_sub_single_star]
      by_cases h : W a b = 0
      · simp [h]
      · have hl := (hT a (hsupp a b h).1 b (hsupp a b h).2 hab).1
        exact L.add_mem (L.smul_mem _ hl.1) (L.smul_mem _ hl.2)
  have key : W = (1 / 2 : ℝ) • ∑ a, ∑ b,
      (if a = b then 0 else single a b (W a b) - single b a (star (W a b))) +
      ∑ a, single a a (W a a) := by
    have h1 : ∀ a, ∑ b, (if a = b then (0 : Matrix N N ℂ) else
        single a b (W a b) - single b a (star (W a b))) =
        ∑ b, (single a b (W a b) - single b a (star (W a b))) -
          (2 : ℝ) • single a a (W a a) := by
      intro a
      have h2 : ∀ b, (if a = b then (0 : Matrix N N ℂ) else
          single a b (W a b) - single b a (star (W a b))) =
          (single a b (W a b) - single b a (star (W a b))) -
            (if a = b then single a b (W a b) - single b a (star (W a b)) else 0) := by
        intro b
        split_ifs <;> simp
      simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      rw [hstar a a, ← single_neg, sub_neg_eq_add, two_smul]
    have h3 : ∑ a, ∑ b, single a b (W a b) = W := (matrix_eq_sum_single W).symm
    have h4 : ∑ a, ∑ b, single b a (star (W a b)) = -W := by
      rw [Finset.sum_comm]
      conv_rhs => rw [← hW, matrix_eq_sum_single Wᴴ]
      rfl
    simp only [h1, Finset.sum_sub_distrib, h3, h4, ← Finset.smul_sum]
    module
  rw [key]
  exact L.add_mem (L.smul_mem _ (L.sum_mem fun a _ => L.sum_mem fun b _ => hoff a b)) hdiag

/-- The traceless skew-Hermitian matrices supported on a set `T` of indices all of whose pairs
are linked in a subspace `L` closed under commutators lie in `L`. -/
theorem mem_of_linked (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k) {W : Matrix N N ℂ} (hW : Wᴴ = -W)
    (htr : W.trace = 0) (hsupp : ∀ a b, W a b ≠ 0 → a ∈ T ∧ b ∈ T) : W ∈ L :=
  mem_of_root_mem (fun j hj k hk hjk => ⟨hT j hj k hk hjk, (hT j hj k hk hjk).suD_mem hL hjk⟩)
    hW htr hsupp

/-! ### Skew-Hermitian matrices -/

omit [Fintype N] in
/-- The matrix `E_jk - E_kj` is skew-Hermitian. -/
theorem suA_conjTranspose (j k : N) : (suA j k)ᴴ = -suA j k := by
  simp only [suA, conjTranspose_sub, conjTranspose_single, star_one]
  abel

omit [Fintype N] in
/-- The matrix `i (E_jk + E_kj)` is skew-Hermitian. -/
theorem suS_conjTranspose (j k : N) : (suS j k)ᴴ = -suS j k := by
  simp only [suS, conjTranspose_smul, conjTranspose_add, conjTranspose_single, star_one,
    Complex.star_def, Complex.conj_I, neg_smul]
  rw [add_comm]

omit [Fintype N] in
/-- The matrix `i (E_jj - E_kk)` is skew-Hermitian. -/
theorem suD_conjTranspose (j k : N) : (suD j k)ᴴ = -suD j k := by
  simp only [suD, conjTranspose_smul, conjTranspose_sub, conjTranspose_single, star_one,
    Complex.star_def, Complex.conj_I, neg_smul]

/-- The matrix `E_jk - E_kj` with `j ≠ k` has trace zero. -/
theorem suA_trace {j k : N} (hjk : j ≠ k) : (suA j k).trace = 0 := by
  simp [suA, trace_sub, trace_single_eq_of_ne, hjk, hjk.symm]

/-- The matrix `i (E_jk + E_kj)` with `j ≠ k` has trace zero. -/
theorem suS_trace {j k : N} (hjk : j ≠ k) : (suS j k).trace = 0 := by
  simp [suS, trace_add, trace_single_eq_of_ne, hjk, hjk.symm]

/-- The matrix `i (E_jj - E_kk)` has trace zero. -/
theorem suD_trace (j k : N) : (suD j k).trace = 0 := by
  simp [suD, trace_smul, trace_sub, trace_single_eq_same]

omit [DecidableEq N] in
/-- The commutator of two skew-Hermitian matrices is skew-Hermitian. -/
theorem conjTranspose_bracket {X Y : Matrix N N ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX, hY]
  noncomm_ring

omit [DecidableEq N] in
/-- A commutator of matrices has trace zero. -/
theorem trace_bracket (X Y : Matrix N N ℂ) : (X * Y - Y * X).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

/-! ### Blocks -/

/-- The diagonal projection onto the indices in `T`. -/
def proj (T : Finset N) : Matrix N N ℂ := diagonal fun a => if a ∈ T then 1 else 0

/-- Multiplying on the left by the projection onto `T` keeps the rows in `T` and kills the
others. -/
theorem proj_mul_apply (T : Finset N) (M : Matrix N N ℂ) (a b : N) :
    (proj T * M) a b = if a ∈ T then M a b else 0 := by
  rw [proj, diagonal_mul]; split_ifs <;> simp

/-- Multiplying on the right by the projection onto `T` keeps the columns in `T` and kills the
others. -/
theorem mul_proj_apply (T : Finset N) (M : Matrix N N ℂ) (a b : N) :
    (M * proj T) a b = if b ∈ T then M a b else 0 := by
  rw [proj, mul_diagonal]; split_ifs <;> simp

/-- The diagonal projection onto `T` is idempotent. -/
theorem proj_mul_proj (T : Finset N) : proj T * proj T = proj T := by
  ext a b
  rw [proj_mul_apply]
  split_ifs with h
  · rfl
  · simp [proj, diagonal_apply, h]

omit [Fintype N] in
/-- The diagonal projection onto `T` is Hermitian. -/
theorem proj_conjTranspose (T : Finset N) : (proj T)ᴴ = proj T := by
  rw [proj, diagonal_conjTranspose]
  congr 1
  funext a
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- A matrix all of whose nonzero entries have both indices in `T`. -/
def SuppOn (T : Finset N) (Z : Matrix N N ℂ) : Prop :=
  proj T * Z = Z ∧ Z * proj T = Z

/-- A matrix is supported on `T` exactly when each of its nonzero entries has both indices in
`T`. -/
theorem suppOn_iff {T : Finset N} {Z : Matrix N N ℂ} :
    SuppOn T Z ↔ ∀ a b, Z a b ≠ 0 → a ∈ T ∧ b ∈ T := by
  constructor
  · rintro ⟨h1, h2⟩ a b hab
    constructor
    · by_contra ha
      apply hab
      rw [← h1, proj_mul_apply, if_neg ha]
    · by_contra hb
      apply hab
      rw [← h2, mul_proj_apply, if_neg hb]
  · intro h
    constructor
    · ext a b
      rw [proj_mul_apply]
      split_ifs with ha
      · rfl
      · by_contra hab
        exact ha (h a b (Ne.symm hab)).1
    · ext a b
      rw [mul_proj_apply]
      split_ifs with hb
      · rfl
      · by_contra hab
        exact hb (h a b (Ne.symm hab)).2

/-- The matrix `E_jk - E_kj` is supported on every set containing `j` and `k`. -/
theorem suppOn_suA {T : Finset N} {j k : N} (hj : j ∈ T) (hk : k ∈ T) : SuppOn T (suA j k) := by
  rw [suppOn_iff]
  intro a b hab
  simp only [suA, Matrix.sub_apply, single_apply] at hab
  by_contra h
  apply hab
  have h1 : ¬(j = a ∧ k = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hj, e2 ▸ hk⟩
  have h2 : ¬(k = a ∧ j = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hk, e2 ▸ hj⟩
  simp [h1, h2]

/-- The matrix `i (E_jk + E_kj)` is supported on every set containing `j` and `k`. -/
theorem suppOn_suS {T : Finset N} {j k : N} (hj : j ∈ T) (hk : k ∈ T) : SuppOn T (suS j k) := by
  rw [suppOn_iff]
  intro a b hab
  simp only [suS, Matrix.smul_apply, Matrix.add_apply, single_apply] at hab
  by_contra h
  apply hab
  have h1 : ¬(j = a ∧ k = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hj, e2 ▸ hk⟩
  have h2 : ¬(k = a ∧ j = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hk, e2 ▸ hj⟩
  simp [h1, h2]

/-- The matrix `i (E_jj - E_kk)` is supported on every set containing `j` and `k`. -/
theorem suppOn_suD {T : Finset N} {j k : N} (hj : j ∈ T) (hk : k ∈ T) : SuppOn T (suD j k) := by
  rw [suppOn_iff]
  intro a b hab
  simp only [suD, Matrix.smul_apply, Matrix.sub_apply, single_apply] at hab
  by_contra h
  apply hab
  have h1 : ¬(j = a ∧ j = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hj, e2 ▸ hj⟩
  have h2 : ¬(k = a ∧ k = b) := fun ⟨e1, e2⟩ => h ⟨e1 ▸ hk, e2 ▸ hk⟩
  simp [h1, h2]

/-- The part of a matrix `B` in the block of rows outside `T` and columns in `T`, made
skew-Hermitian. -/
def mixed (T : Finset N) (B : Matrix N N ℂ) : Matrix N N ℂ :=
  (1 - proj T) * B * proj T - ((1 - proj T) * B * proj T)ᴴ

/-- The mixed part of a matrix is skew-Hermitian. -/
theorem mixed_conjTranspose (T : Finset N) (B : Matrix N N ℂ) : (mixed T B)ᴴ = -mixed T B := by
  rw [mixed, conjTranspose_sub, conjTranspose_conjTranspose]; abel

/-- The mixed part is additive. -/
theorem mixed_add (T : Finset N) (B C : Matrix N N ℂ) :
    mixed T (B + C) = mixed T B + mixed T C := by
  simp only [mixed, mul_add, add_mul, conjTranspose_add]; abel

/-- The mixed part of a difference is the difference of the mixed parts. -/
theorem mixed_sub (T : Finset N) (B C : Matrix N N ℂ) :
    mixed T (B - C) = mixed T B - mixed T C := by
  simp only [mixed, mul_sub, sub_mul, conjTranspose_sub]; abel

/-- The mixed part of the negative of a matrix is the negative of its mixed part. -/
theorem mixed_neg (T : Finset N) (B : Matrix N N ℂ) : mixed T (-B) = -mixed T B := by
  simp only [mixed, mul_neg, neg_mul, conjTranspose_neg]; abel

/-- The mixed part of a product with a matrix supported on `T` only depends on the mixed part
of the first factor. -/
theorem mixed_mixed_mul (T : Finset N) (B : Matrix N N ℂ) {Z : Matrix N N ℂ}
    (hZ : proj T * Z = Z) : mixed T (mixed T B * Z) = mixed T (B * Z) := by
  have h1 : (1 - proj T) * (mixed T B * Z) * proj T = (1 - proj T) * (B * Z) * proj T := by
    have h2 : (1 - proj T) * mixed T B = (1 - proj T) * B * proj T := by
      rw [mixed, conjTranspose_mul, conjTranspose_mul, proj_conjTranspose, conjTranspose_sub,
        conjTranspose_one, proj_conjTranspose, mul_sub (1 - proj T)]
      have e1 : (1 - proj T) * ((1 - proj T) * B * proj T) = (1 - proj T) * B * proj T := by
        rw [← mul_assoc, ← mul_assoc]
        congr 2
        rw [sub_mul, one_mul, mul_sub, mul_one, proj_mul_proj, sub_self, sub_zero]
      have e2 : (1 - proj T) * (proj T * (Bᴴ * (1 - proj T))) = 0 := by
        rw [← mul_assoc, sub_mul, one_mul, proj_mul_proj, sub_self, zero_mul]
      rw [e1, e2, sub_zero]
    rw [← mul_assoc, h2, mul_assoc ((1 - proj T) * B), hZ]
    simp only [mul_assoc]
  unfold mixed at h1 ⊢
  rw [h1]

/-- For a skew-Hermitian matrix `Z` supported on `T`, the commutator with a skew-Hermitian `W`
differs from `-mixed T (W Z)` by a commutator supported on `T`. -/
theorem mixed_mul_eq {T : Finset N} {W Z : Matrix N N ℂ} (hW : Wᴴ = -W) (hZ : Zᴴ = -Z)
    (hZT : SuppOn T Z) :
    mixed T (W * Z) = (Z * (proj T * W * proj T) - proj T * W * proj T * Z) - (Z * W - W * Z) := by
  obtain ⟨h1, h2⟩ := hZT
  have e1 : (1 - proj T) * (W * Z) * proj T = W * Z - proj T * W * Z := by
    rw [mul_assoc, mul_assoc W, h2, sub_mul, one_mul, mul_assoc]
  have e2 : (W * Z - proj T * W * Z)ᴴ = Z * W - Z * W * proj T := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hW, hZ,
      proj_conjTranspose]
    noncomm_ring
  rw [mixed, e1, e2]
  have e3 : Z * (proj T * W * proj T) = Z * W * proj T := by
    rw [mul_assoc (proj T), ← mul_assoc Z, h2, mul_assoc]
  have e4 : proj T * W * proj T * Z = proj T * W * Z := by
    rw [mul_assoc, h1]
  rw [e3, e4]
  abel

/-- If all pairs in `T` are linked in `L`, then for skew-Hermitian `W` and `Z` in `L` with `Z`
supported on `T`, the mixed part of `W Z` lies in `L`. -/
theorem mixed_mul_mem (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k) {W Z : Matrix N N ℂ} (hW : W ∈ L)
    (hWs : Wᴴ = -W) (hZ : Z ∈ L) (hZs : Zᴴ = -Z) (hZT : SuppOn T Z) :
    mixed T (W * Z) ∈ L := by
  rw [mixed_mul_eq hWs hZs hZT]
  refine L.sub_mem ?_ (hL Z hZ W hW)
  have hPs : (proj T * W * proj T)ᴴ = -(proj T * W * proj T) := by
    rw [conjTranspose_mul, conjTranspose_mul, proj_conjTranspose, hWs]
    noncomm_ring
  refine mem_of_linked hL hT (conjTranspose_bracket hZs hPs) (trace_bracket _ _) ?_
  rw [← suppOn_iff]
  obtain ⟨h1, h2⟩ := hZT
  constructor
  · rw [mul_sub, ← mul_assoc, h1, ← mul_assoc (proj T), ← mul_assoc (proj T), ← mul_assoc (proj T),
      proj_mul_proj]
  · rw [sub_mul, mul_assoc _ Z, h2, mul_assoc Z, mul_assoc (proj T * W), proj_mul_proj]

/-- With three indices `k`, `l`, `m` of `T`, the column `k` of the mixed block of a
skew-Hermitian `W` in `L` can be moved to the column `l`, also after multiplication by `i`. -/
theorem mixed_mul_single_mem (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k) {W : Matrix N N ℂ} (hW : W ∈ L)
    (hWs : Wᴴ = -W) {k l m : N} (hk : k ∈ T) (hl : l ∈ T) (hm : m ∈ T) (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) :
    mixed T (W * single k l 1) ∈ L ∧ mixed T (W * (Complex.I • single k l 1)) ∈ L := by
  have hD : suD k m ∈ L := (hT k hk m hm hkm).suD_mem hL hkm
  have h1 : mixed T (W * suD k m) ∈ L :=
    mixed_mul_mem hL hT hW hWs hD (suD_conjTranspose k m) (suppOn_suD hk hm)
  have hA := mixed_mul_mem hL hT h1 (mixed_conjTranspose _ _) (hT k hk l hl hkl).1
    (suA_conjTranspose k l) (suppOn_suA hk hl)
  have hS := mixed_mul_mem hL hT h1 (mixed_conjTranspose _ _) (hT k hk l hl hkl).2
    (suS_conjTranspose k l) (suppOn_suS hk hl)
  rw [mixed_mixed_mul _ _ (suppOn_suA hk hl).1, mul_assoc] at hA
  rw [mixed_mixed_mul _ _ (suppOn_suS hk hl).1, mul_assoc] at hS
  have e1 : suD k m * suA k l = Complex.I • single k l 1 := by
    simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
      mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
      not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
      Complex.I_mul_I, hkl, hkm, hlm, hkl.symm, hkm.symm, hlm.symm] <;>
      try (first | module | (match_scalars <;>
        (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))
  have e2 : suD k m * suS k l = -single k l 1 := by
    simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
      mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
      not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
      Complex.I_mul_I, hkl, hkm, hlm, hkl.symm, hkm.symm, hlm.symm] <;>
      try (first | module | (match_scalars <;>
        (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))
  rw [e1] at hA
  rw [e2, mul_neg, mixed_neg] at hS
  exact ⟨by simpa using L.neg_mem hS, hA⟩

omit [Fintype N] in
/-- If for a nonzero complex number `u` the two combinations of the root vectors of `j`, `l`
with the coefficients of `u` and of `i u` lie in `L`, then `j` and `l` are linked. -/
theorem linked_of_combination {j l : N} {u : ℂ} (hu : u ≠ 0)
    (h1 : u.re • suA j l + u.im • suS j l ∈ L)
    (h2 : (-u.im) • suA j l + u.re • suS j l ∈ L) : Linked L j l := by
  have hn : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
    intro h
    apply hu
    apply Complex.ext
    · simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    · simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  constructor
  · have h3 : (u.re ^ 2 + u.im ^ 2) • suA j l ∈ L := by
      have := L.sub_mem (L.smul_mem u.re h1) (L.smul_mem u.im h2)
      convert this using 1
      module
    have := L.smul_mem (u.re ^ 2 + u.im ^ 2)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this
  · have h3 : (u.re ^ 2 + u.im ^ 2) • suS j l ∈ L := by
      have := L.add_mem (L.smul_mem u.im h1) (L.smul_mem u.re h2)
      convert this using 1
      module
    have := L.smul_mem (u.re ^ 2 + u.im ^ 2)⁻¹ h3
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this

/-- The mixed part of a multiple of a matrix unit in the mixed block. -/
theorem mixed_smul_single {T : Finset N} {j l : N} (hj : j ∉ T) (hl : l ∈ T) (u : ℂ) :
    mixed T (u • single j l 1) = u.re • suA j l + u.im • suS j l := by
  have h1 : (1 - proj T) * (u • single j l 1) * proj T = single j l u := by
    ext a b
    rw [mul_proj_apply, sub_mul, one_mul, Matrix.sub_apply, proj_mul_apply]
    simp only [Matrix.smul_apply, single_apply, smul_eq_mul]
    by_cases ha : j = a
    · by_cases hb : l = b
      · subst ha hb; simp [hj, hl]
      · simp [hb]
    · simp [ha]
  rw [mixed, h1, conjTranspose_single, single_sub_single_star]

omit [Fintype N] in
/-- A finite set with at least three elements has an element different from two given ones. -/
theorem exists_mem_ne_ne {T : Finset N} (h : 3 ≤ T.card) (k l : N) :
    ∃ m ∈ T, m ≠ k ∧ m ≠ l := by
  by_contra hc
  push Not at hc
  have : T ⊆ {k, l} := by
    intro m hm
    by_cases hmk : m = k
    · simp [hmk]
    · simp [hc m hm hmk]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  exact h.not_gt (Nat.lt_succ_of_le this)

/-- If the column `k` of the mixed block of `W` vanishes outside the row `j`, then the mixed
parts of `W E_kl` and of `W (i E_kl)` are combinations of the root vectors of `j`, `l`. -/
theorem mixed_mul_single_of_col {T : Finset N} {W : Matrix N N ℂ} {j k l : N} (hj : j ∉ T)
    (hl : l ∈ T) (hcol : ∀ a, a ∉ T → a ≠ j → W a k = 0) :
    mixed T (W * single k l 1) = (W j k).re • suA j l + (W j k).im • suS j l ∧
      mixed T (W * (Complex.I • single k l 1)) =
        (-(W j k).im) • suA j l + (W j k).re • suS j l := by
  have h1 : (1 - proj T) * (W * single k l 1) * proj T = single j l (W j k) := by
    ext a b
    rw [mul_proj_apply, sub_mul, one_mul, Matrix.sub_apply, proj_mul_apply]
    by_cases hb : b = l
    · subst hb
      rw [mul_single_apply_same, mul_one, if_pos hl]
      by_cases ha : a ∈ T
      · rw [if_pos ha, sub_self, single_apply_of_ne]
        rintro ⟨rfl, -⟩
        exact hj ha
      · rw [if_neg ha, sub_zero]
        by_cases haj : a = j
        · subst haj; rw [single_apply_same]
        · rw [hcol a ha haj, single_apply_of_ne]
          rintro ⟨rfl, -⟩
          exact haj rfl
    · rw [mul_single_apply_of_ne (c := (1 : ℂ)) k l a b hb W]
      simp [Ne.symm hb]
  constructor
  · rw [mixed, h1, conjTranspose_single, single_sub_single_star]
  · have h2 : (1 - proj T) * (W * (Complex.I • single k l 1)) * proj T =
        single j l (Complex.I * W j k) := by
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, h1, smul_single, smul_eq_mul]
    rw [mixed, h2, conjTranspose_single, single_sub_single_star]
    simp

/-- **Absorbing an index.** Let all pairs of a set `T` of at least three indices be linked in
`L`, and let `W` be a skew-Hermitian element of `L` whose column `k ∈ T` has, outside `T`, its
only nonzero entry in the row `j`. Then `j` is linked to every index of `T`. -/
theorem linked_of_col_isolated (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k) (h3 : 3 ≤ T.card) {W : Matrix N N ℂ}
    (hW : W ∈ L) (hWs : Wᴴ = -W) {j k : N} (hj : j ∉ T) (hk : k ∈ T) (hne : W j k ≠ 0)
    (hcol : ∀ a, a ∉ T → a ≠ j → W a k = 0) : ∀ l ∈ T, Linked L j l := by
  have key : ∀ l ∈ T, l ≠ k → Linked L j l := by
    intro l hl hlk
    obtain ⟨m, hm, hmk, hml⟩ := exists_mem_ne_ne h3 k l
    obtain ⟨h1, h2⟩ := mixed_mul_single_mem hL hT hW hWs hk hl hm (Ne.symm hlk) (Ne.symm hmk)
      (Ne.symm hml)
    obtain ⟨e1, e2⟩ := mixed_mul_single_of_col (W := W) (k := k) hj hl hcol
    rw [e1] at h1
    rw [e2] at h2
    exact linked_of_combination hne h1 h2
  intro l hl
  by_cases hlk : l = k
  · subst hlk
    obtain ⟨m, hm, hml, -⟩ := exists_mem_ne_ne h3 l l
    have hjm : j ≠ m := fun h => hj (h ▸ hm)
    have hjl : j ≠ l := fun h => hj (h ▸ hl)
    exact (key m hm hml).trans hL hjm hml hjl (hT m hm l hl hml)
  · exact key l hl hlk

/-- The commutator of a skew-Hermitian matrix supported outside `T` with a mixed part. -/
theorem bracket_mixed {T : Finset N} {Z : Matrix N N ℂ} (B : Matrix N N ℂ) (hZ1 : proj T * Z = 0)
    (hZ2 : Z * proj T = 0) (hZs : Zᴴ = -Z) :
    Z * mixed T B - mixed T B * Z = mixed T (Z * B) := by
  have e1 : (1 - proj T) * (Z * B) * proj T = Z * B * proj T := by
    rw [← mul_assoc, sub_mul, one_mul, hZ1, sub_zero]
  have e2 : Z * ((1 - proj T) * B * proj T) = Z * B * proj T := by
    rw [← mul_assoc, ← mul_assoc, mul_sub, mul_one, hZ2, sub_zero]
  have e3 : (1 - proj T) * B * proj T * Z = 0 := by
    rw [mul_assoc, hZ1, mul_zero]
  have e4 : Z * ((1 - proj T) * B * proj T)ᴴ = 0 := by
    rw [conjTranspose_mul, proj_conjTranspose, ← mul_assoc, hZ2, zero_mul]
  have e5 : ((1 - proj T) * B * proj T)ᴴ * Z = -(Z * B * proj T)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      proj_conjTranspose, conjTranspose_sub, conjTranspose_one, proj_conjTranspose, hZs]
    have : (1 - proj T) * Z = Z := by rw [sub_mul, one_mul, hZ1, sub_zero]
    rw [mul_assoc (proj T), mul_assoc Bᴴ, this]
    simp
  rw [mixed, mixed, e1]
  set X := (1 - proj T) * B * proj T with hX
  rw [mul_sub, sub_mul, e2, e3, e4, e5]
  abel

/-- A matrix supported on the complement of `T` is killed by the projection onto `T` on both
sides. -/
theorem proj_mul_eq_zero_of_suppOn_compl {T : Finset N} {Z : Matrix N N ℂ} (hZ : SuppOn Tᶜ Z) :
    proj T * Z = 0 ∧ Z * proj T = 0 := by
  rw [suppOn_iff] at hZ
  constructor
  · ext a b
    rw [proj_mul_apply]
    split_ifs with ha
    · by_contra h
      have := (hZ a b h).1
      simp [ha] at this
    · rfl
  · ext a b
    rw [mul_proj_apply]
    split_ifs with hb
    · by_contra h
      have := (hZ a b h).2
      simp [hb] at this
    · rfl

/-- **Bridge, large side.** Let all pairs inside a set `T` of at least three indices and all
pairs outside `T` be linked in `L`, and let `L` contain a skew-Hermitian matrix with a nonzero
entry in the mixed block. Then every index outside `T` is linked to every index of `T`. -/
theorem linked_of_bridge_of_three_le (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k)
    (hT' : ∀ j, j ∉ T → ∀ k, k ∉ T → j ≠ k → Linked L j k) (h3 : 3 ≤ T.card)
    {W : Matrix N N ℂ} (hW : W ∈ L) (hWs : Wᴴ = -W) {a b : N} (ha : a ∉ T) (hb : b ∈ T)
    (hab : W a b ≠ 0) : ∀ j, j ∉ T → ∀ l ∈ T, Linked L j l := by
  -- the rows other than `a`
  have step1 : ∀ l ∈ T, l ≠ b → ∀ a', a' ∉ T → a' ≠ a → Linked L a' l := by
    intro l hl hlb a' ha' ha'a
    obtain ⟨m, hm, hmb, hml⟩ := exists_mem_ne_ne h3 b l
    obtain ⟨h1, h2⟩ := mixed_mul_single_mem hL hT hW hWs hb hl hm (Ne.symm hlb) (Ne.symm hmb)
      (Ne.symm hml)
    have hlink := hT' a' ha' a ha ha'a
    have hsA : SuppOn Tᶜ (suA a' a) := suppOn_suA (by simpa using ha') (by simpa using ha)
    have hsS : SuppOn Tᶜ (suS a' a) := suppOn_suS (by simpa using ha') (by simpa using ha)
    obtain ⟨zA1, zA2⟩ := proj_mul_eq_zero_of_suppOn_compl hsA
    obtain ⟨zS1, zS2⟩ := proj_mul_eq_zero_of_suppOn_compl hsS
    have hA1 := hL _ hlink.1 _ h1
    have hS2 := hL _ hlink.2 _ h2
    have hA2 := hL _ hlink.1 _ h2
    have hS1 := hL _ hlink.2 _ h1
    rw [bracket_mixed _ zA1 zA2 (suA_conjTranspose _ _)] at hA1 hA2
    rw [bracket_mixed _ zS1 zS2 (suS_conjTranspose _ _)] at hS1 hS2
    have e1 : suA a' a * (W * single b l 1) - suS a' a * (W * (Complex.I • single b l 1)) =
        (2 * W a b) • single a' l 1 := by
      have : suA a' a - Complex.I • suS a' a = (2 : ℂ) • single a' a 1 := by
        simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
          mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
          not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
          Complex.I_mul_I] <;>
          try (first | module | (match_scalars <;>
            (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))
      rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, ← sub_mul, ← mul_assoc, this,
        smul_mul_assoc, smul_mul_assoc, single_mul_mul_single, smul_single, smul_single]
      congr 1
      simp
    have e2 : suA a' a * (W * (Complex.I • single b l 1)) + suS a' a * (W * single b l 1) =
        (Complex.I * (2 * W a b)) • single a' l 1 := by
      have : Complex.I • suA a' a + suS a' a = (2 * Complex.I) • single a' a 1 := by
        simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
          mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
          not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
          Complex.I_mul_I] <;>
          try (first | module | (match_scalars <;>
            (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))
      rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, ← add_mul, ← mul_assoc, this,
        smul_mul_assoc, smul_mul_assoc, single_mul_mul_single, smul_single, smul_single]
      congr 1
      simp only [one_mul, mul_one, smul_eq_mul]
      ring
    have c1 := L.sub_mem hA1 hS2
    have c2 := L.add_mem hA2 hS1
    rw [← mixed_sub, e1, mixed_smul_single ha' hl] at c1
    rw [← mixed_add, e2, mixed_smul_single ha' hl] at c2
    have hu : 2 * W a b ≠ 0 := mul_ne_zero two_ne_zero hab
    refine linked_of_combination hu c1 ?_
    convert c2 using 2 <;> simp
  -- the row `a`
  have step2 : ∀ l ∈ T, l ≠ b → Linked L a l := by
    intro l hl hlb
    by_cases h : ∃ a', a' ∉ T ∧ a' ≠ a
    · obtain ⟨a', ha', ha'a⟩ := h
      have hal : a ≠ l := fun e => ha (e ▸ hl)
      have ha'l : a' ≠ l := fun e => ha' (e ▸ hl)
      exact (hT' a ha a' ha' (Ne.symm ha'a)).trans hL (Ne.symm ha'a) ha'l hal
        (step1 l hl hlb a' ha' ha'a)
    · push Not at h
      obtain ⟨m, hm, hmb, hml⟩ := exists_mem_ne_ne h3 b l
      obtain ⟨h1, h2⟩ := mixed_mul_single_mem hL hT hW hWs hb hl hm (Ne.symm hlb) (Ne.symm hmb)
        (Ne.symm hml)
      obtain ⟨e1, e2⟩ := mixed_mul_single_of_col (W := W) (k := b) ha hl
        (fun a'' ha'' hne => absurd (h a'' ha'') hne)
      rw [e1] at h1
      rw [e2] at h2
      exact linked_of_combination hab h1 h2
  intro j hj l hl
  have key : ∀ l ∈ T, l ≠ b → Linked L j l := by
    intro l hl hlb
    by_cases hja : j = a
    · subst hja; exact step2 l hl hlb
    · exact step1 l hl hlb j hj hja
  by_cases hlb : l = b
  · subst hlb
    obtain ⟨m, hm, hml, -⟩ := exists_mem_ne_ne h3 l l
    have hjm : j ≠ m := fun h => hj (h ▸ hm)
    have hjl : j ≠ l := fun h => hj (h ▸ hl)
    exact (key m hm hml).trans hL hjm hml hjl (hT m hm l hl hml)
  · exact key l hl hlb

/-- The commutator of the diagonal matrix of the pair `(k, l)` with a real combination of the
root vectors of `(j, k)` and `(j, l)`, for distinct `j`, `k`, `l`: it rotates each pair of
coefficients by a quarter turn, in opposite senses. -/
theorem suD_bracket_row {j k l : N} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (p₁ q₁ p₂ q₂ : ℝ) :
    suD k l * (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) -
        (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) * suD k l =
      q₁ • suA j k + (-p₁) • suS j k + (-q₂) • suA j l + p₂ • suS j l := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hkl, hjk, hjl, hkl.symm, hjk.symm, hjl.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- The commutator of `E_kl - E_lk` with a real combination of the root vectors of `(j, k)` and
`(j, l)`, for distinct `j`, `k`, `l`: it exchanges the coefficients of the two pairs, with a
sign. -/
theorem suA_bracket_row {j k l : N} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (p₁ q₁ p₂ q₂ : ℝ) :
    suA k l * (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) -
        (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) * suA k l =
      p₂ • suA j k + q₂ • suS j k + (-p₁) • suA j l + (-q₁) • suS j l := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hkl, hjk, hjl, hkl.symm, hjk.symm, hjl.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- The commutator of `i (E_kl + E_lk)` with a real combination of the root vectors of `(j, k)`
and `(j, l)`, for distinct `j`, `k`, `l`. -/
theorem suS_bracket_row {j k l : N} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (p₁ q₁ p₂ q₂ : ℝ) :
    suS k l * (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) -
        (p₁ • suA j k + q₁ • suS j k + p₂ • suA j l + q₂ • suS j l) * suS k l =
      q₂ • suA j k + (-p₂) • suS j k + q₁ • suA j l + (-p₁) • suS j l := by
  simp only [suA, suS, suD, mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, single_mul_single_same, single_mul_single_of_ne,
    mul_one, smul_zero, sub_zero, zero_sub, add_zero, zero_add, neg_zero, sub_self, ne_eq,
    not_false_eq_true, not_true_eq_false, ← Complex.coe_smul, smul_smul, smul_neg,
    Complex.I_mul_I, hkl, hjk, hjl, hkl.symm, hjk.symm, hjl.symm] <;>
    try (first | module | (match_scalars <;>
      (push_cast; ring_nf; try (simp only [Complex.I_sq]; ring_nf))))

/-- **Absorbing an index into a pair.** Let `k`, `l` be linked in `L`, and let `W` be a
skew-Hermitian element of `L` whose columns `k` and `l` vanish outside the rows `j`, `k`, `l`,
with a nonzero entry in the row `j`. Then `j` is linked to `k` and to `l`. -/
theorem linked_of_row_isolated_pair (hL : LieClosed L) {j k l : N} (hkl : k ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hlink : Linked L k l) {W : Matrix N N ℂ} (hW : W ∈ L) (hWs : Wᴴ = -W)
    (hrow : ∀ a, a ≠ j → a ≠ k → a ≠ l → W a k = 0 ∧ W a l = 0)
    (hne : W j k ≠ 0 ∨ W j l ≠ 0) : Linked L j k ∧ Linked L j l := by
  set T : Finset N := {k, l} with hTdef
  have hkT : k ∈ T := by simp [hTdef]
  have hlT : l ∈ T := by simp [hTdef]
  have hjT : j ∉ T := by simp [hTdef, hjk, hjl]
  have hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Linked L a b := by
    intro a ha b hb hab
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hlink
    · exact hlink.symm
    · exact absurd rfl hab
  have hD : suD k l ∈ L := hlink.suD_mem hL hkl
  set x₁ := (W j k).re with hx₁
  set y₁ := (W j k).im with hy₁
  set x₂ := (W j l).re with hx₂
  set y₂ := (W j l).im with hy₂
  -- a first element of `L` in the span of the four root vectors
  have hmD : (-y₁) • suA j k + x₁ • suS j k + y₂ • suA j l + (-x₂) • suS j l ∈ L := by
    have h := mixed_mul_mem hL hT hW hWs hD (suD_conjTranspose k l) (suppOn_suD hkT hlT)
    have hcolk : ∀ a, a ∉ T → a ≠ j → W a k = 0 := by
      intro a ha haj
      simp only [hTdef, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact (hrow a haj ha.1 ha.2).1
    have hcoll : ∀ a, a ∉ T → a ≠ j → W a l = 0 := by
      intro a ha haj
      simp only [hTdef, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact (hrow a haj ha.1 ha.2).2
    have e : W * suD k l = W * (Complex.I • single k k 1) - W * (Complex.I • single l l 1) := by
      rw [suD, smul_sub, mul_sub]
    rw [e, mixed_sub, (mixed_mul_single_of_col (k := k) hjT hkT hcolk).2,
      (mixed_mul_single_of_col (k := l) hjT hlT hcoll).2] at h
    convert h using 1
    module
  have hm0 := hL _ hD _ hmD
  rw [suD_bracket_row hkl hjk hjl] at hm0
  have hnA := hL _ hlink.1 _ hm0
  rw [suA_bracket_row hkl hjk hjl] at hnA
  have hnS := hL _ hlink.2 _ hm0
  rw [suS_bracket_row hkl hjk hjl] at hnS
  have hnD := L.neg_mem hmD
  have hn : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 ≠ 0 := by
    intro h
    have h1 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁, sq_nonneg x₂, sq_nonneg y₂]
    have h2 : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁, sq_nonneg x₂, sq_nonneg y₂]
    have h3 : x₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁, sq_nonneg x₂, sq_nonneg y₂]
    have h4 : y₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁, sq_nonneg x₂, sq_nonneg y₂]
    rcases hne with h' | h'
    · exact h' (Complex.ext h1 h2)
    · exact h' (Complex.ext h3 h4)
  have fin : ∀ {X : Matrix N N ℂ}, (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) • X ∈ L → X ∈ L := by
    intro X hX
    have := L.smul_mem (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2)⁻¹ hX
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this
  refine ⟨⟨fin ?_, fin ?_⟩, ⟨fin ?_, fin ?_⟩⟩
  · have := L.add_mem (L.add_mem (L.add_mem (L.smul_mem x₁ hm0) (L.smul_mem y₁ hnD))
      (L.smul_mem x₂ hnA)) (L.smul_mem y₂ hnS)
    convert this using 1
    module
  · have := L.add_mem (L.add_mem (L.add_mem (L.smul_mem y₁ hm0) (L.smul_mem (-x₁) hnD))
      (L.smul_mem y₂ hnA)) (L.smul_mem (-x₂) hnS)
    convert this using 1
    module
  · have := L.add_mem (L.add_mem (L.add_mem (L.smul_mem x₂ hm0) (L.smul_mem (-y₂) hnD))
      (L.smul_mem (-x₁) hnA)) (L.smul_mem y₁ hnS)
    convert this using 1
    module
  · have := L.add_mem (L.add_mem (L.add_mem (L.smul_mem y₂ hm0) (L.smul_mem x₂ hnD))
      (L.smul_mem (-y₁) hnA)) (L.smul_mem (-x₁) hnS)
    convert this using 1
    module

omit [Fintype N] [DecidableEq N] in
/-- The transposed entry of a skew-Hermitian matrix. -/
theorem apply_swap_of_conjTranspose_eq_neg {W : Matrix N N ℂ} (hW : Wᴴ = -W) (a b : N) :
    W b a = -star (W a b) := by
  have := congrFun (congrFun hW b) a
  rw [conjTranspose_apply, Matrix.neg_apply] at this
  rw [this, neg_neg]

/-- **Bridge.** Let `L` be a real subspace of matrices closed under commutators, and `T` a set
of indices such that all pairs inside `T` and all pairs outside `T` are linked in `L`. If `L`
contains a skew-Hermitian matrix with a nonzero entry in the block of rows outside `T` and
columns in `T`, and the sizes of `T` and of its complement are neither `1, 1` nor `2, 2`, then
all pairs of indices are linked in `L`. -/
theorem linked_of_bridge (hL : LieClosed L) {T : Finset N}
    (hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → Linked L j k)
    (hT' : ∀ j, j ∉ T → ∀ k, k ∉ T → j ≠ k → Linked L j k) {W : Matrix N N ℂ} (hW : W ∈ L)
    (hWs : Wᴴ = -W) {a b : N} (ha : a ∉ T) (hb : b ∈ T) (hab : W a b ≠ 0)
    (hsize : 3 ≤ T.card ∨ 3 ≤ Tᶜ.card ∨ (T.card = 2 ∧ Tᶜ.card = 1) ∨
      (T.card = 1 ∧ Tᶜ.card = 2)) :
    ∀ j k, j ≠ k → Linked L j k := by
  have hba : W b a ≠ 0 := by
    rw [apply_swap_of_conjTranspose_eq_neg hWs a b]
    simpa using hab
  have hmix : ∀ j, j ∉ T → ∀ l ∈ T, Linked L j l := by
    rcases hsize with h3 | h3 | ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact linked_of_bridge_of_three_le hL hT hT' h3 hW hWs ha hb hab
    · intro j hj l hl
      have := linked_of_bridge_of_three_le (T := Tᶜ) hL
        (fun j hj k hk hjk => hT' j (by simpa using hj) k (by simpa using hk) hjk)
        (fun j hj k hk hjk => hT j (by simpa using hj) k (by simpa using hk) hjk) h3 hW hWs
        (a := b) (b := a) (by simpa using hb) (by simpa using ha) hba
      exact (this l (by simpa using hl) j (by simpa using hj)).symm
    · obtain ⟨k, l, hkl, hTkl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp h1
      have hmemc : ∀ x, x ∉ T → x = a := by
        intro x hx
        have h1 : x ∈ Tᶜ := by simpa using hx
        have h2 : a ∈ Tᶜ := by simpa using ha
        rw [ha₀, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      have hak : a ≠ k := fun e => ha (by rw [hTkl, e]; simp)
      have hal : a ≠ l := fun e => ha (by rw [hTkl, e]; simp)
      have hne : W a k ≠ 0 ∨ W a l ≠ 0 := by
        rw [hTkl] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Or.inl hab
        · exact Or.inr hab
      have hkT : k ∈ T := by rw [hTkl]; simp
      have hlT : l ∈ T := by rw [hTkl]; simp
      have := linked_of_row_isolated_pair hL hkl hak hal (hT k hkT l hlT hkl) hW hWs
        (fun x hxa hxk hxl => absurd (hmemc x (by rw [hTkl]; simp [hxk, hxl])) hxa) hne
      intro j hj l' hl'
      rw [hmemc j hj]
      rw [hTkl] at hl'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl
      · exact this.1
      · exact this.2
    · obtain ⟨k, l, hkl, hTkl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h1
      have hmem : ∀ x, x ∈ T → x = b := by
        intro x hx
        rw [hb₀, Finset.mem_singleton] at hx hb
        rw [hx, hb]
      have hkT : k ∉ T := by
        have : k ∈ Tᶜ := by rw [hTkl]; simp
        simpa using this
      have hlT : l ∉ T := by
        have : l ∈ Tᶜ := by rw [hTkl]; simp
        simpa using this
      have hbk : b ≠ k := fun e => hkT (e ▸ hb)
      have hbl : b ≠ l := fun e => hlT (e ▸ hb)
      have hne : W b k ≠ 0 ∨ W b l ≠ 0 := by
        have : a ∈ Tᶜ := by simpa using ha
        rw [hTkl] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl hba
        · exact Or.inr hba
      have := linked_of_row_isolated_pair hL hkl hbk hbl (hT' k hkT l hlT hkl) hW hWs
        (fun x hxb hxk hxl => by
          exfalso
          by_cases hx : x ∈ T
          · exact hxb (hmem x hx)
          · have : x ∈ Tᶜ := by simpa using hx
            rw [hTkl] at this
            simp [hxk, hxl] at this) hne
      intro j hj l' hl'
      rw [hmem l' hl']
      have : j ∈ Tᶜ := by simpa using hj
      rw [hTkl] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ‹Linked L b j ∧ Linked L b l›.1.symm
      · exact ‹Linked L b k ∧ Linked L b j›.2.symm
  intro j k hjk
  by_cases hj : j ∈ T
  · by_cases hk : k ∈ T
    · exact hT j hj k hk hjk
    · exact (hmix k hk j hj).symm
  · by_cases hk : k ∈ T
    · exact hmix j hj k hk
    · exact hT' j hj k hk hjk

/-! ### Ideals -/

/-- The commutator with a diagonal matrix multiplies the entries by the differences of the
diagonal entries. -/
theorem diagonal_bracket_apply (d : N → ℂ) (M : Matrix N N ℂ) (a b : N) :
    (diagonal d * M - M * diagonal d) a b = (d a - d b) * M a b := by
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring

omit [Fintype N] in
/-- The matrix `i (E_jj - E_kk)` is diagonal, with the entry `i` at `j` and `-i` at `k`. -/
theorem suD_eq_diagonal (j k : N) :
    suD j k =
      diagonal fun a => (if a = j then Complex.I else 0) - (if a = k then Complex.I else 0) := by
  rw [suD, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one, ← diagonal_single,
    ← diagonal_single, diagonal_sub]
  congr 1
  funext a
  simp [Pi.single_apply]

/-- Filtering a skew-Hermitian matrix by the commutators with `suD j k` leaves the entries at
the places `(j, k)` and `(k, j)`. -/
theorem suD_filter {j k : N} (hjk : j ≠ k) {W : Matrix N N ℂ} (hWs : Wᴴ = -W)
    (ad : Matrix N N ℂ → Matrix N N ℂ) (had : ∀ X, ad X = suD j k * X - X * suD j k) :
    ad (ad (ad (ad W))) + ad (ad W) =
      (12 : ℝ) • ((W j k).re • suA j k + (W j k).im • suS j k) := by
  set c : N → ℂ := fun a => (if a = j then Complex.I else 0) - (if a = k then Complex.I else 0)
    with hc
  have hcj : c j = Complex.I := by simp [hc, hjk]
  have hck : c k = -Complex.I := by simp [hc, hjk.symm]
  have hco : ∀ a, a ≠ j → a ≠ k → c a = 0 := fun a h1 h2 => by simp [hc, h1, h2]
  have had' : ∀ X a b, ad X a b = (c a - c b) * X a b := by
    intro X a b
    rw [had, suD_eq_diagonal, diagonal_bracket_apply]
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac : ∀ a b, (c a - c b) ^ 4 + (c a - c b) ^ 2 =
      if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then 12 else 0 := by
    intro a b
    rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b a with rfl | hba
      · simp [hjk]
      · rcases eq_or_ne b k with rfl | hbk
        · rw [hcj, hck, if_pos (Or.inl ⟨rfl, rfl⟩)]
          linear_combination 16 * hI4 + 4 * hI2
        · rw [hcj, hco b hba hbk, if_neg (by simp [hbk, hjk])]
          linear_combination hI4 + hI2
    · rcases eq_or_ne a k with rfl | hak
      · rcases eq_or_ne b j with rfl | hbj
        · rw [hcj, hck, if_pos (Or.inr ⟨rfl, rfl⟩)]
          linear_combination 16 * hI4 + 4 * hI2
        · rcases eq_or_ne b a with rfl | hba
          · simp [hbj]
          · rw [hck, hco b hbj hba, if_neg (by simp [hbj, haj])]
            linear_combination hI4 + hI2
      · rw [hco a haj hak, if_neg (by simp [haj, hak])]
        rcases eq_or_ne b j with rfl | hbj
        · rw [hcj]; linear_combination hI4 + hI2
        · rcases eq_or_ne b k with rfl | hbk
          · rw [hck]; linear_combination hI4 + hI2
          · rw [hco b hbj hbk]; simp
  have hs : star (W j k) = -W k j := by
    rw [apply_swap_of_conjTranspose_eq_neg hWs j k, neg_neg]
  rw [← single_sub_single_star]
  ext a b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, single_apply, hs,
    had', had', had', had']
  have e : (c a - c b) * ((c a - c b) * ((c a - c b) * ((c a - c b) * W a b))) +
      (c a - c b) * ((c a - c b) * W a b) = ((c a - c b) ^ 4 + (c a - c b) ^ 2) * W a b := by
    ring
  rw [e, hfac, Complex.real_smul]
  by_cases h1 : a = j ∧ b = k
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hjk, hjk.symm]
  · by_cases h2 : a = k ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hjk, hjk.symm]
    · have h1' : ¬(j = a ∧ k = b) := fun ⟨e1, e2⟩ => h1 ⟨e1.symm, e2.symm⟩
      have h2' : ¬(k = a ∧ j = b) := fun ⟨e1, e2⟩ => h2 ⟨e1.symm, e2.symm⟩
      simp [h1, h2, h1', h2']

/-- A real subspace `J` of matrices that is stable under the commutators with all traceless
skew-Hermitian matrices and contains a nonzero traceless skew-Hermitian matrix contains the two
root vectors of some pair of indices. -/
theorem exists_linked_of_ideal {J : Submodule ℝ (Matrix N N ℂ)}
    (hJ : ∀ Z : Matrix N N ℂ, Zᴴ = -Z → Z.trace = 0 → ∀ W ∈ J, Z * W - W * Z ∈ J)
    {W : Matrix N N ℂ} (hW : W ∈ J) (hWs : Wᴴ = -W) (htr : W.trace = 0) (hne : W ≠ 0) :
    ∃ j k, j ≠ k ∧ Linked J j k := by
  by_cases hoff : ∃ j k, j ≠ k ∧ W j k ≠ 0
  · obtain ⟨j, k, hjk, hw⟩ := hoff
    refine ⟨j, k, hjk, ?_⟩
    set ad : Matrix N N ℂ → Matrix N N ℂ := fun X => suD j k * X - X * suD j k with had
    have hadJ : ∀ X ∈ J, ad X ∈ J := fun X hX =>
      hJ _ (suD_conjTranspose j k) (suD_trace j k) X hX
    have hU : ad (ad (ad (ad W))) + ad (ad W) ∈ J :=
      J.add_mem (hadJ _ (hadJ _ (hadJ _ (hadJ _ hW)))) (hadJ _ (hadJ _ hW))
    rw [suD_filter hjk hWs ad (fun X => rfl)] at hU
    have h1 : (W j k).re • suA j k + (W j k).im • suS j k ∈ J := by
      have := J.smul_mem (1 / 12 : ℝ) hU
      rwa [smul_smul, show (1 / 12 : ℝ) * 12 = 1 by norm_num, one_smul] at this
    have h2 : (-(W j k).im) • suA j k + (W j k).re • suS j k ∈ J := by
      have := J.smul_mem (1 / 2 : ℝ) (hadJ _ h1)
      convert this using 1
      simp only [had, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      have e1 := suD_bracket_suA hjk
      have e2 := suD_bracket_suS hjk
      have : suD j k * ((W j k).re • suA j k + (W j k).im • suS j k) -
          ((W j k).re • suA j k + (W j k).im • suS j k) * suD j k =
          (W j k).re • (suD j k * suA j k - suA j k * suD j k) +
            (W j k).im • (suD j k * suS j k - suS j k * suD j k) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at this
      rw [this, e1, e2]
      module
    exact linked_of_combination hw h1 h2
  · push Not at hoff
    -- `W` is diagonal, with two different diagonal entries
    have hdiag : ∃ j k, W j j ≠ W k k := by
      by_contra hc
      push Not at hc
      apply hne
      have hentry : ∀ a, W a a = 0 := by
        intro a
        have h1 : W.trace = (Fintype.card N : ℂ) * W a a := by
          rw [Matrix.trace, Finset.sum_congr rfl (fun b _ => by rw [diag_apply, hc b a])]
          simp
        rw [htr] at h1
        have hcard : (Fintype.card N : ℂ) ≠ 0 := by
          have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨a⟩
          exact_mod_cast this.ne'
        exact (mul_eq_zero.mp h1.symm).resolve_left hcard
      ext a b
      by_cases hab : a = b
      · subst hab; exact hentry a
      · exact hoff a b hab
    obtain ⟨j, k, hjk'⟩ := hdiag
    have hjk : j ≠ k := fun e => hjk' (e ▸ rfl)
    refine ⟨j, k, hjk, ?_⟩
    have hbr : suA j k * W - W * suA j k = (W k k - W j j) • (single j k 1 + single k j 1) := by
      have hWd : W = diagonal fun a => W a a := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [diagonal_apply_ne _ hab]; exact hoff a b hab
      rw [hWd]
      ext a b
      rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, Matrix.add_apply,
        suA, Matrix.sub_apply]
      simp only [diagonal_apply_eq, single_apply]
      by_cases h1 : j = a ∧ k = b
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hjk, hjk.symm]
      · by_cases h2 : k = a ∧ j = b
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hjk, hjk.symm]
          ring
        · simp [h1, h2]
    have hS : suS j k ∈ J := by
      have h1 := hJ _ (suA_conjTranspose j k) (suA_trace hjk) W hW
      rw [hbr] at h1
      -- the difference of the diagonal entries is purely imaginary
      have him : W k k - W j j = ((W k k).im - (W j j).im : ℝ) * Complex.I := by
        have hk := apply_swap_of_conjTranspose_eq_neg hWs k k
        have hj := apply_swap_of_conjTranspose_eq_neg hWs j j
        have hk' := congrArg Complex.re hk
        have hj' := congrArg Complex.re hj
        simp at hk' hj'
        apply Complex.ext
        · simp; linarith
        · simp
      have ht : (W k k).im - (W j j).im ≠ 0 := by
        intro h
        rw [h] at him
        apply hjk'
        have : W k k - W j j = 0 := by rw [him]; simp
        exact (sub_eq_zero.mp this).symm
      have h2 : ((W k k).im - (W j j).im) • suS j k ∈ J := by
        convert h1 using 1
        rw [him, suS, ← Complex.coe_smul, smul_smul]
      have := J.smul_mem ((W k k).im - (W j j).im)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    have hA : suA j k ∈ J := by
      have h1 := hJ _ (suD_conjTranspose j k) (suD_trace j k) _ hS
      rw [suD_bracket_suS hjk] at h1
      have := J.smul_mem (-1 / 2 : ℝ) h1
      rwa [smul_smul, show (-1 / 2 : ℝ) * -2 = 1 by norm_num, one_smul] at this
    exact ⟨hA, hS⟩

/-- **The Lie algebra `su(N)` is simple.** A real subspace of matrices that is stable under the
commutators with all traceless skew-Hermitian matrices and contains a nonzero one of them
contains them all. -/
theorem mem_of_ideal {J : Submodule ℝ (Matrix N N ℂ)}
    (hJ : ∀ Z : Matrix N N ℂ, Zᴴ = -Z → Z.trace = 0 → ∀ W ∈ J, Z * W - W * Z ∈ J)
    {W : Matrix N N ℂ} (hW : W ∈ J) (hWs : Wᴴ = -W) (htr : W.trace = 0) (hne : W ≠ 0)
    {Z : Matrix N N ℂ} (hZs : Zᴴ = -Z) (hZtr : Z.trace = 0) : Z ∈ J := by
  obtain ⟨j, k, hjk, hl⟩ := exists_linked_of_ideal hJ hW hWs htr hne
  -- an index linked to one other index is linked to all
  have prop : ∀ x y, x ≠ y → Linked J x y → ∀ z, z ≠ x → Linked J x z := by
    intro x y hxy h z hzx
    by_cases hzy : z = y
    · subst hzy; exact h
    · constructor
      · have := hJ _ (suA_conjTranspose y z) (suA_trace (Ne.symm hzy)) _ h.1
        have e := suA_bracket_suA hxy (Ne.symm hzy) (Ne.symm hzx)
        rw [← e]
        have := J.neg_mem this
        rwa [neg_sub] at this
      · have := hJ _ (suS_conjTranspose y z) (suS_trace (Ne.symm hzy)) _ h.1
        have e := suA_bracket_suS hxy (Ne.symm hzy) (Ne.symm hzx)
        rw [← e]
        have := J.neg_mem this
        rwa [neg_sub] at this
  have all : ∀ m l, m ≠ l → Linked J m l := by
    intro m l hml
    by_cases hlj : l = j
    · subst hlj
      exact (prop l k hjk hl m hml).symm
    · have h1 : Linked J l j := (prop j k hjk hl l hlj).symm
      exact (prop l j hlj h1 m hml).symm
  refine mem_of_root_mem (T := Finset.univ) ?_ hZs hZtr (fun a b _ => ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩)
  intro m _ l _ hml
  refine ⟨all m l hml, ?_⟩
  have h1 := hJ _ (suA_conjTranspose m l) (suA_trace hml) _ (all m l hml).2
  rw [suA_bracket_suS_self hml] at h1
  have := J.smul_mem (1 / 2 : ℝ) h1
  rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this

/-- A nonzero traceless skew-Hermitian matrix does not commute with all traceless skew-Hermitian
matrices. -/
theorem exists_bracket_ne_zero {N : Type*} [Fintype N] [DecidableEq N] {W : Matrix N N ℂ}
    (hWs : Wᴴ = -W) (htr : W.trace = 0) (hne : W ≠ 0) :
    ∃ Z : Matrix N N ℂ, Zᴴ = -Z ∧ Z.trace = 0 ∧ Z * W - W * Z ≠ 0 := by
  by_contra hc
  push Not at hc
  -- the centraliser of the traceless skew-Hermitian matrices
  let C : Submodule ℝ (Matrix N N ℂ) :=
    { carrier := {X | ∀ Z : Matrix N N ℂ, Zᴴ = -Z → Z.trace = 0 → Z * X - X * Z = 0}
      add_mem' := by
        intro X Y hX hY Z hZ hZt
        rw [mul_add, add_mul, add_sub_add_comm, hX Z hZ hZt, hY Z hZ hZt, add_zero]
      zero_mem' := by intro Z _ _; simp
      smul_mem' := by
        intro c X hX Z hZ hZt
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hX Z hZ hZt, smul_zero] }
  have hC : ∀ Z : Matrix N N ℂ, Zᴴ = -Z → Z.trace = 0 → ∀ X ∈ C, Z * X - X * Z ∈ C := by
    intro Z hZ hZt X hX
    rw [hX Z hZ hZt]
    exact C.zero_mem
  obtain ⟨j, k, hjk, hl⟩ := exists_linked_of_ideal hC (W := W) hc hWs htr hne
  have h1 := hl.2 _ (suA_conjTranspose j k) (suA_trace hjk)
  rw [suA_bracket_suS_self hjk] at h1
  have h2 : suD j k j j = 0 := by
    have := congrFun (congrFun h1 j) j
    simpa using this
  simp [suD, hjk.symm] at h2

section Product

variable {ι : Type*} [DecidableEq ι] {N : ι → Type*} [∀ i, Fintype (N i)]
  [∀ i, DecidableEq (N i)]

/-- The components at `i` of the elements of `𝔥` that vanish at the indices of `S`. -/
def componentIdeal (𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)) (i : ι) (S : Finset ι) :
    Submodule ℝ (Matrix (N i) (N i) ℂ) where
  carrier := {Z | ∃ X ∈ 𝔥, X i = Z ∧ ∀ j ∈ S, X j = 0}
  add_mem' := by
    rintro _ _ ⟨X, hX, rfl, hX0⟩ ⟨Y, hY, rfl, hY0⟩
    exact ⟨X + Y, 𝔥.add_mem hX hY, rfl, fun j hj => by simp [hX0 j hj, hY0 j hj]⟩
  zero_mem' := ⟨0, 𝔥.zero_mem, rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, rfl, hX0⟩
    exact ⟨c • X, 𝔥.smul_mem c hX, rfl, fun j hj => by simp [hX0 j hj]⟩

variable {𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)}

omit [DecidableEq ι] in
/-- If `𝔥` is closed under commutators and projects onto the traceless skew-Hermitian matrices
at `i`, then `componentIdeal 𝔥 i S` is stable under the commutators with these matrices. -/
theorem componentIdeal_bracket (hLie : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥)
    (hproj : ∀ i (Z : Matrix (N i) (N i) ℂ), Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔥, X i = Z)
    (i : ι) (S : Finset ι) (Z : Matrix (N i) (N i) ℂ) (hZ : Zᴴ = -Z) (hZt : Z.trace = 0)
    (W : Matrix (N i) (N i) ℂ) (hW : W ∈ componentIdeal 𝔥 i S) :
    Z * W - W * Z ∈ componentIdeal 𝔥 i S := by
  obtain ⟨Y, hY, rfl⟩ := hproj i Z hZ hZt
  obtain ⟨X, hX, rfl, hX0⟩ := hW
  exact ⟨Y * X - X * Y, hLie Y hY X hX, rfl, fun j hj => by simp [hX0 j hj]⟩

/-- **Decoupling.** Let `𝔥` be a real subspace, closed under commutators, of a product of
matrix algebras, all of whose components are traceless and skew-Hermitian, and which projects
onto the traceless skew-Hermitian matrices of every factor. Suppose that all elements of `𝔥`
vanish outside a finite set `F` of factors and that any two factors in `F` are separated: some
element of `𝔥` vanishes in one of them and not in the other, unless all elements vanish in one
of them. Then `𝔥` contains every traceless skew-Hermitian matrix placed in one factor. -/
theorem single_mem_of_separated (hLie : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥)
    (hsu : ∀ X ∈ 𝔥, ∀ i, (X i)ᴴ = -X i ∧ (X i).trace = 0)
    (hproj : ∀ i (Z : Matrix (N i) (N i) ℂ), Zᴴ = -Z → Z.trace = 0 → ∃ X ∈ 𝔥, X i = Z)
    (F : Finset ι) (hF : ∀ i, i ∉ F → ∀ X ∈ 𝔥, X i = 0)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (∃ X ∈ 𝔥, X i ≠ 0 ∧ X j = 0) ∨
      (∃ X ∈ 𝔥, X i = 0 ∧ X j ≠ 0) ∨ (∀ X ∈ 𝔥, X i = 0) ∨ (∀ X ∈ 𝔥, X j = 0))
    (i : ι) (Z : Matrix (N i) (N i) ℂ) (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) :
    Pi.single i Z ∈ 𝔥 := by
  by_cases htriv : ∀ X ∈ 𝔥, X i = 0
  · obtain ⟨X, hX, rfl⟩ := hproj i Z hZ hZt
    rw [htriv X hX, Pi.single_zero]
    exact 𝔥.zero_mem
  push Not at htriv
  obtain ⟨X₀, hX₀, hX₀i⟩ := htriv
  have hiF : i ∈ F := by
    by_contra h
    exact hX₀i (hF i h X₀ hX₀)
  -- separation in the direction that we need
  have sep : ∀ j ∈ F, i ≠ j → ∃ X ∈ 𝔥, X i ≠ 0 ∧ X j = 0 := by
    intro j hj hij
    rcases hsep i hiF j hj hij with h | ⟨X, hX, hXi, hXj⟩ | h | h
    · exact h
    · -- the elements vanishing at `i` fill the factor `j`
      have hmem : X₀ j ∈ componentIdeal 𝔥 j {i} :=
        mem_of_ideal (componentIdeal_bracket hLie hproj j {i})
          (W := X j) ⟨X, hX, rfl, fun k hk => by rw [Finset.mem_singleton.mp hk, hXi]⟩
          (hsu X hX j).1 (hsu X hX j).2 hXj (hsu X₀ hX₀ j).1 (hsu X₀ hX₀ j).2
      obtain ⟨X', hX', hX'j, hX'0⟩ := hmem
      refine ⟨X₀ - X', 𝔥.sub_mem hX₀ hX', ?_, ?_⟩
      · rw [Pi.sub_apply, hX'0 i (Finset.mem_singleton_self i), sub_zero]
        exact hX₀i
      · rw [Pi.sub_apply, hX'j, sub_self]
    · exact absurd (h X₀ hX₀) hX₀i
    · exact ⟨X₀, hX₀, hX₀i, h X₀ hX₀⟩
  -- induction on the set of factors where we ask for zero
  have key : ∀ S : Finset ι, S ⊆ F → i ∉ S →
      ∀ Z : Matrix (N i) (N i) ℂ, Zᴴ = -Z → Z.trace = 0 → Z ∈ componentIdeal 𝔥 i S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _ Z hZ hZt
      obtain ⟨X, hX, rfl⟩ := hproj i Z hZ hZt
      exact ⟨X, hX, rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j S hjS ih =>
      intro hSF hiS Z hZ hZt
      have hjF : j ∈ F := hSF (Finset.mem_insert_self j S)
      have hij : i ≠ j := fun e => hiS (e ▸ Finset.mem_insert_self j S)
      have hiS' : i ∉ S := fun h => hiS (Finset.mem_insert_of_mem h)
      have ih' := ih (fun x hx => hSF (Finset.mem_insert_of_mem hx)) hiS'
      obtain ⟨X₂, hX₂, hX₂i, hX₂j⟩ := sep j hjF hij
      obtain ⟨Z₁, hZ₁, hZ₁t, hbr⟩ := exists_bracket_ne_zero (hsu X₂ hX₂ i).1 (hsu X₂ hX₂ i).2 hX₂i
      obtain ⟨X₁, hX₁, hX₁i, hX₁0⟩ := ih' Z₁ hZ₁ hZ₁t
      have hC : X₁ * X₂ - X₂ * X₁ ∈ 𝔥 := hLie X₁ hX₁ X₂ hX₂
      have hCi : (X₁ * X₂ - X₂ * X₁) i = Z₁ * X₂ i - X₂ i * Z₁ := by
        simp [hX₁i]
      refine mem_of_ideal (componentIdeal_bracket hLie hproj i (insert j S))
        (W := Z₁ * X₂ i - X₂ i * Z₁) ⟨_, hC, hCi, ?_⟩ ?_ ?_ hbr hZ hZt
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [hX₂j]
        · simp [hX₁0 k hk]
      · rw [← hCi]; exact (hsu _ hC i).1
      · rw [← hCi]; exact (hsu _ hC i).2
  obtain ⟨X, hX, hXi, hX0⟩ := key (F.erase i) (Finset.erase_subset i F)
    (Finset.notMem_erase i F) Z hZ hZt
  have : X = Pi.single i Z := by
    funext j
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same, hXi]
    · rw [Pi.single_eq_of_ne hji]
      by_cases hjF : j ∈ F
      · exact hX0 j (Finset.mem_erase.mpr ⟨hji, hjF⟩)
      · exact hF j hjF X hX
  rw [← this]
  exact hX

end Product

end JonesRep
