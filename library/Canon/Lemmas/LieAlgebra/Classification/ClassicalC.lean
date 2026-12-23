/-
The symplectic Lie algebra has a basis with the Cartan matrix of type C.
-/
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA

/-!
# The basis of the symplectic Lie algebra

The symplectic Lie algebra `sp l K` consists of the block matrices `fromBlocks a b c (-aᵀ)` with
`b` and `c` symmetric. The matrices `fromBlocks a 0 0 (-aᵀ)` form a copy of the general linear Lie
algebra (a Levi factor), which carries the generators of type `A` of
`Canon.Lemmas.LieAlgebra.Classification.ClassicalA`; the last node of the Dynkin diagram of type
`C` is the diagonal matrix unit `single k k 1` placed in the upper right block (for `e`) and in
the lower left block (for `f`). We check the Chevalley relations for `CartanMatrix.C (k + 1)` and
that these elements generate, and obtain a basis of `sp (Fin (k + 1)) K` in the sense of
`LieAlgebra.Basis`.

## Main results

* `LieAlgebra.Symplectic.levi`: the Levi embedding `a ↦ fromBlocks a 0 0 (-aᵀ)`, a morphism of Lie
  algebras.
* `LieAlgebra.Symplectic.fromBlocks_mem_sp_iff`: the block description of `sp l K`.
* `LieAlgebra.Symplectic.sp_le_of_mem`: a Lie algebra of matrices that contains the generators
  contains `sp (Fin (k + 1)) K`.
* `LieAlgebra.Symplectic.exists_basis_cartanMatrix_C`: the basis of `sp (Fin (k + 1)) K` with
  matrix `CartanMatrix.C (k + 1)`.
-/

open Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The product of two matrix units. -/
private lemma single_one_mul_single_one (a b c d : n) :
    single a b (1 : R) * single c d (1 : R) = if b = c then single a d (1 : R) else 0 := by
  split_ifs with h
  · subst h; simp
  · exact single_mul_single_of_ne _ _ _ _ h _

end Matrix

namespace CartanMatrix

/-- The Cartan matrix of type `C` restricts to that of type `A` on all nodes but the last. -/
lemma C_castSucc_castSucc (k : ℕ) (i j : Fin k) : C (k + 1) i.castSucc j.castSucc = A k i j := by
  simp only [C, A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> omega

/-- The last row of the Cartan matrix of type `C`. -/
lemma C_last_castSucc (k : ℕ) (j : Fin k) :
    C (k + 1) (Fin.last k) j.castSucc = if (j : ℕ) + 1 = k then -2 else 0 := by
  simp only [C, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> omega

/-- The last column of the Cartan matrix of type `C`. -/
lemma C_castSucc_last (k : ℕ) (i : Fin k) :
    C (k + 1) i.castSucc (Fin.last k) = if (i : ℕ) + 1 = k then -1 else 0 := by
  simp only [C, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> omega

end CartanMatrix

namespace LieAlgebra.Symplectic

variable {K : Type*} [Field K] {l : Type*} [Fintype l] [DecidableEq l]

/-- The embedding of the general linear Lie algebra as a Levi factor of the symplectic Lie
algebra: `a ↦ fromBlocks a 0 0 (-aᵀ)`. -/
def levi : Matrix l l K →ₗ⁅K⁆ Matrix (l ⊕ l) (l ⊕ l) K where
  toFun a := fromBlocks a 0 0 (-aᵀ)
  map_add' a b := by
    simp [fromBlocks_add, add_comm]
  map_smul' c a := by
    simp [fromBlocks_smul]
  map_lie' {a b} := by
    simp only [Ring.lie_def, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      transpose_add, transpose_neg, transpose_mul]
    simp [add_comm]

/-- The Levi embedding in blocks. -/
lemma levi_apply (a : Matrix l l K) : levi a = fromBlocks a 0 0 (-aᵀ) := rfl

/-- The Levi embedding is injective. -/
lemma levi_injective : Function.Injective (levi (K := K) (l := l)) := fun a b h => by
  simpa [levi_apply, fromBlocks_inj] using h

/-- The matrices with only an upper right block. -/
def upper : Matrix l l K →ₗ[K] Matrix (l ⊕ l) (l ⊕ l) K where
  toFun b := fromBlocks 0 b 0 0
  map_add' a b := by simp [fromBlocks_add]
  map_smul' c a := by simp [fromBlocks_smul]

/-- The matrices with only a lower left block. -/
def lower : Matrix l l K →ₗ[K] Matrix (l ⊕ l) (l ⊕ l) K where
  toFun c := fromBlocks 0 0 c 0
  map_add' a b := by simp [fromBlocks_add]
  map_smul' c a := by simp [fromBlocks_smul]

omit [Fintype l] [DecidableEq l] in
/-- The matrix with only an upper right block, in blocks. -/
lemma upper_apply (b : Matrix l l K) : upper b = fromBlocks 0 b 0 0 := rfl

omit [Fintype l] [DecidableEq l] in
/-- The matrix with only a lower left block, in blocks. -/
lemma lower_apply (c : Matrix l l K) : lower c = fromBlocks 0 0 c 0 := rfl

/-- The bracket of the Levi factor with the upper right block: the action `b ↦ a * b + b * aᵀ` on
bilinear forms. -/
lemma lie_levi_upper (a b : Matrix l l K) : ⁅levi a, upper b⁆ = upper (a * b + b * aᵀ) := by
  simp [Ring.lie_def, levi_apply, upper_apply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]

/-- The bracket of the Levi factor with the lower left block. -/
lemma lie_levi_lower (a c : Matrix l l K) : ⁅levi a, lower c⁆ = lower (-(aᵀ * c) - c * a) := by
  simp [Ring.lie_def, levi_apply, lower_apply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]

/-- The bracket of an upper right block with a lower left block lies in the Levi factor when
the blocks are symmetric. -/
lemma lie_upper_lower (b c : Matrix l l K) :
    ⁅upper b, lower c⁆ = fromBlocks (b * c) 0 0 (-(c * b)) := by
  simp [Ring.lie_def, upper_apply, lower_apply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]

/-- The block description of the symplectic Lie algebra. -/
lemma fromBlocks_mem_sp_iff (a b c d : Matrix l l K) :
    fromBlocks a b c d ∈ sp l K ↔ d = -aᵀ ∧ bᵀ = b ∧ cᵀ = c := by
  rw [sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.J, fromBlocks_transpose, fromBlocks_neg,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, Matrix.mul_neg, add_zero, Matrix.zero_mul,
    Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_zero, neg_inj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2.symm, h4, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, h1.symm, by rw [h1, transpose_neg, transpose_transpose], h2⟩

/-- The Levi factor lies in the symplectic Lie algebra. -/
lemma levi_mem_sp (a : Matrix l l K) : levi a ∈ sp l K :=
  (fromBlocks_mem_sp_iff _ _ _ _).mpr ⟨rfl, transpose_zero, transpose_zero⟩

/-- A symmetric upper right block lies in the symplectic Lie algebra. -/
lemma upper_mem_sp {b : Matrix l l K} (hb : bᵀ = b) : upper b ∈ sp l K :=
  (fromBlocks_mem_sp_iff _ _ _ _).mpr ⟨by simp, hb, transpose_zero⟩

/-- A symmetric lower left block lies in the symplectic Lie algebra. -/
lemma lower_mem_sp {c : Matrix l l K} (hc : cᵀ = c) : lower c ∈ sp l K :=
  (fromBlocks_mem_sp_iff _ _ _ _).mpr ⟨by simp, transpose_zero, hc⟩

/-- Every element of the symplectic Lie algebra is the sum of an element of the Levi factor and
of matrices with a symmetric upper right, resp. lower left, block. -/
lemma exists_eq_levi_add_upper_add_lower {X : Matrix (l ⊕ l) (l ⊕ l) K} (hX : X ∈ sp l K) :
    ∃ a b c : Matrix l l K, bᵀ = b ∧ cᵀ = c ∧ X = levi a + upper b + lower c := by
  rw [← fromBlocks_toBlocks X, fromBlocks_mem_sp_iff] at hX
  refine ⟨X.toBlocks₁₁, X.toBlocks₁₂, X.toBlocks₂₁, hX.2.1, hX.2.2, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks X, hX.1]
  simp [levi_apply, upper_apply, lower_apply, fromBlocks_add]

/-- A matrix unit in the upper right block is an eigenvector of a diagonal matrix unit of the
Levi factor. -/
lemma lie_levi_single_upper_single (p a b : l) :
    ⁅levi (single p p (1 : K)), upper (single a b (1 : K))⁆ =
      ((if p = a then 1 else 0) + if p = b then 1 else 0 : ℤ) • upper (single a b (1 : K)) := by
  rw [lie_levi_upper, transpose_single, single_one_mul_single_one, single_one_mul_single_one]
  by_cases h1 : p = a <;> by_cases h2 : p = b
  · subst h1 h2; simp [two_smul]
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1]
  · simp [h1, h2, Ne.symm h2]

/-- A matrix unit in the lower left block is an eigenvector of a diagonal matrix unit of the
Levi factor. -/
lemma lie_levi_single_lower_single (p a b : l) :
    ⁅levi (single p p (1 : K)), lower (single a b (1 : K))⁆ =
      -((if p = a then 1 else 0) + if p = b then 1 else 0 : ℤ) • lower (single a b (1 : K)) := by
  rw [lie_levi_lower, transpose_single, single_one_mul_single_one, single_one_mul_single_one]
  by_cases h1 : p = a <;> by_cases h2 : p = b
  · subst h1 h2; simp [two_smul]; abel
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1]
  · simp [h1, h2, Ne.symm h2]

section Generation

variable {k : ℕ}

/-- A subspace of matrices that contains the last diagonal matrix unit and is stable under
`b ↦ a * b + b * aᵀ` for the matrices `a` of trace zero contains all symmetric matrices, if `2` is
invertible. -/
lemma mem_of_transpose_eq {T : Submodule K (Matrix (Fin (k + 1)) (Fin (k + 1)) K)}
    (h2 : (2 : K) ≠ 0) (h0 : single (Fin.last k) (Fin.last k) (1 : K) ∈ T)
    (hT : ∀ a : Matrix (Fin (k + 1)) (Fin (k + 1)) K, Matrix.trace a = 0 → ∀ b ∈ T,
      a * b + b * aᵀ ∈ T) {b : Matrix (Fin (k + 1)) (Fin (k + 1)) K} (hb : bᵀ = b) : b ∈ T := by
  have hA : ∀ p, single p (Fin.last k) (1 : K) + single (Fin.last k) p (1 : K) ∈ T := fun p => by
    by_cases hp : p = Fin.last k
    · subst hp
      rw [← two_smul K]
      exact T.smul_mem 2 h0
    · have h := hT _ (Matrix.trace_single_eq_of_ne p (Fin.last k) (1 : K) hp) _ h0
      rwa [transpose_single, single_one_mul_single_one, single_one_mul_single_one, if_pos rfl,
        if_pos rfl] at h
  have hB : ∀ p q, single p q (1 : K) + single q p (1 : K) ∈ T := fun p q => by
    by_cases hq : q = Fin.last k
    · subst hq; exact hA p
    by_cases hp : p = Fin.last k
    · subst hp
      rw [add_comm (single (Fin.last k) q (1 : K))]
      exact hA q
    have h := hT _ (Matrix.trace_single_eq_of_ne q (Fin.last k) (1 : K) hq) _ (hA p)
    rwa [transpose_single, mul_add, add_mul, single_one_mul_single_one, single_one_mul_single_one,
      single_one_mul_single_one, single_one_mul_single_one, if_neg (Ne.symm hp), if_pos rfl,
      if_pos rfl, if_neg hp, zero_add, add_zero, add_comm (single q p (1 : K))] at h
  have key : (2 : K) • b = ∑ p, ∑ q, b p q • (single p q (1 : K) + single q p (1 : K)) := by
    simp only [smul_add, Finset.sum_add_distrib, smul_single, smul_eq_mul, mul_one]
    rw [two_smul]
    congr 1
    · exact matrix_eq_sum_single b
    · rw [Finset.sum_comm]
      conv_lhs => rw [matrix_eq_sum_single b]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [← hb, transpose_apply, hb]
  have h3 : (2 : K) • b ∈ T := by
    rw [key]
    exact sum_mem fun p _ => sum_mem fun q _ => T.smul_mem _ (hB p q)
  have := T.smul_mem (2 : K)⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this

variable {S : LieSubalgebra K (Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K)}
  (h2 : (2 : K) ≠ 0)
  (hE : ∀ i : Fin k, levi (single i.castSucc i.succ (1 : K)) ∈ S)
  (hF : ∀ i : Fin k, levi (single i.succ i.castSucc (1 : K)) ∈ S)
  (hu : upper (single (Fin.last k) (Fin.last k) (1 : K)) ∈ S)
  (hl : lower (single (Fin.last k) (Fin.last k) (1 : K)) ∈ S)

include hE hF in
/-- A Lie algebra containing the images of the matrix units next to the diagonal under the Levi
embedding contains the image of every matrix of trace zero. -/
lemma levi_mem_of_trace_eq_zero {a : Matrix (Fin (k + 1)) (Fin (k + 1)) K}
    (ha : Matrix.trace a = 0) : levi a ∈ S :=
  LieAlgebra.SpecialLinear.sl_le_of_single_mem (S := S.comap levi) hE hF ha

include h2 hE hF hu hl in
/-- A Lie algebra of matrices that contains the images of the matrix units next to the diagonal
under the Levi embedding and the last diagonal matrix unit in the upper right and in the lower
left block contains the symplectic Lie algebra. -/
theorem sp_le_of_mem : sp (Fin (k + 1)) K ≤ S := by
  have hup : ∀ b : Matrix (Fin (k + 1)) (Fin (k + 1)) K, bᵀ = b → upper b ∈ S := fun b hb =>
    mem_of_transpose_eq (T := S.toSubmodule.comap upper) h2 hu (fun a ha b hb => by
      have := S.lie_mem (levi_mem_of_trace_eq_zero hE hF ha) hb
      rwa [lie_levi_upper] at this) hb
  have hlo : ∀ c : Matrix (Fin (k + 1)) (Fin (k + 1)) K, cᵀ = c → lower c ∈ S := fun c hc =>
    mem_of_transpose_eq (T := S.toSubmodule.comap lower) h2 hl (fun a ha c hc => by
      have ha' : Matrix.trace (-aᵀ) = 0 := by rw [Matrix.trace_neg, Matrix.trace_transpose, ha,
        neg_zero]
      have := S.lie_mem (levi_mem_of_trace_eq_zero hE hF ha') hc
      rw [lie_levi_lower] at this
      simpa [sub_eq_add_neg] using this) hc
  have hlast : levi (single (Fin.last k) (Fin.last k) (1 : K)) ∈ S := by
    have := S.lie_mem hu hl
    rw [lie_upper_lower, single_one_mul_single_one, if_pos rfl] at this
    rwa [levi_apply, transpose_single]
  have hlev : ∀ a : Matrix (Fin (k + 1)) (Fin (k + 1)) K, levi a ∈ S := fun a => by
    have h1 : Matrix.trace (a - Matrix.trace a • single (Fin.last k) (Fin.last k) (1 : K)) = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one,
        sub_self]
    have h3 := S.add_mem (levi_mem_of_trace_eq_zero hE hF h1) (S.smul_mem (Matrix.trace a) hlast)
    rwa [← map_smul, ← map_add, sub_add_cancel] at h3
  intro X hX
  obtain ⟨a, b, c, hb, hc, rfl⟩ := exists_eq_levi_add_upper_add_lower hX
  exact S.add_mem (S.add_mem (hlev a) (hup b hb)) (hlo c hc)

end Generation

section Basis

variable (K) (k : ℕ)

/-- The generators `h` of the basis of the symplectic Lie algebra: the diagonal matrices
`single i i 1 - single (i + 1) (i + 1) 1` in the Levi factor, and `single k k 1` in the Levi
factor for the last node. -/
def chevalleyH :
    Fin (k + 1) → Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  Fin.snoc (fun i : Fin k => levi (single i.castSucc i.castSucc (1 : K) - single i.succ i.succ 1))
    (levi (single (Fin.last k) (Fin.last k) 1))

/-- The generators `e` of the basis of the symplectic Lie algebra: the matrix units
`single i (i + 1) 1` in the Levi factor, and `single k k 1` in the upper right block for the last
node. -/
def chevalleyE :
    Fin (k + 1) → Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  Fin.snoc (fun i : Fin k => levi (single i.castSucc i.succ (1 : K)))
    (upper (single (Fin.last k) (Fin.last k) 1))

/-- The generators `f` of the basis of the symplectic Lie algebra: the matrix units
`single (i + 1) i 1` in the Levi factor, and `single k k 1` in the lower left block for the last
node. -/
def chevalleyF :
    Fin (k + 1) → Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  Fin.snoc (fun i : Fin k => levi (single i.succ i.castSucc (1 : K)))
    (lower (single (Fin.last k) (Fin.last k) 1))

/-- The relation `⁅h j, e i⁆ = C i j • e i` with the Cartan matrix of type `C`. -/
lemma lie_chevalleyH_chevalleyE (i j : Fin (k + 1)) :
    ⁅chevalleyH K k j, chevalleyE K k i⁆ = CartanMatrix.C (k + 1) i j • chevalleyE K k i := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [chevalleyH, chevalleyE, Fin.snoc_last, lie_levi_single_upper_single,
        CartanMatrix.C_diag]
      simp
    | cast j =>
      simp only [chevalleyH, chevalleyE, Fin.snoc_last, Fin.snoc_castSucc, map_sub, sub_lie,
        lie_levi_single_upper_single, CartanMatrix.C_last_castSucc, ← sub_smul]
      congr 1
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      split_ifs <;> omega
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [chevalleyH, chevalleyE, Fin.snoc_last, Fin.snoc_castSucc, ← LieHom.map_lie,
        Matrix.lie_single_self_single, CartanMatrix.C_castSucc_last, map_zsmul]
      congr 1
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      split_ifs <;> omega
    | cast j =>
      simp only [chevalleyH, chevalleyE, Fin.snoc_castSucc, ← LieHom.map_lie,
        LieAlgebra.SpecialLinear.lie_single_sub_single_single_castSucc_succ,
        CartanMatrix.C_castSucc_castSucc, map_zsmul]

/-- The relation `⁅h j, f i⁆ = -C i j • f i` with the Cartan matrix of type `C`. -/
lemma lie_chevalleyH_chevalleyF (i j : Fin (k + 1)) :
    ⁅chevalleyH K k j, chevalleyF K k i⁆ = -CartanMatrix.C (k + 1) i j • chevalleyF K k i := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [chevalleyH, chevalleyF, Fin.snoc_last, lie_levi_single_lower_single,
        CartanMatrix.C_diag]
      simp
    | cast j =>
      simp only [chevalleyH, chevalleyF, Fin.snoc_last, Fin.snoc_castSucc, map_sub, sub_lie,
        lie_levi_single_lower_single, CartanMatrix.C_last_castSucc, ← sub_smul]
      congr 1
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      split_ifs <;> omega
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [chevalleyH, chevalleyF, Fin.snoc_last, Fin.snoc_castSucc, ← LieHom.map_lie,
        Matrix.lie_single_self_single, CartanMatrix.C_castSucc_last, map_zsmul]
      congr 1
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      split_ifs <;> omega
    | cast j =>
      simp only [chevalleyH, chevalleyF, Fin.snoc_castSucc, ← LieHom.map_lie,
        LieAlgebra.SpecialLinear.lie_single_sub_single_single_succ_castSucc,
        CartanMatrix.C_castSucc_castSucc, map_zsmul]

/-- The relation `⁅e i, f i⁆ = h i`. -/
lemma lie_chevalleyE_chevalleyF (i : Fin (k + 1)) :
    ⁅chevalleyE K k i, chevalleyF K k i⁆ = chevalleyH K k i := by
  induction i using Fin.lastCases with
  | last =>
    simp only [chevalleyH, chevalleyE, chevalleyF, Fin.snoc_last, lie_upper_lower,
      single_one_mul_single_one, if_pos, levi_apply, transpose_single]
  | cast i =>
    simp only [chevalleyH, chevalleyE, chevalleyF, Fin.snoc_castSucc, ← LieHom.map_lie,
      LieAlgebra.SpecialLinear.lie_single_castSucc_succ_single_succ_castSucc]

/-- The relation `⁅e i, f j⁆ = 0` for `i ≠ j`. -/
lemma lie_chevalleyE_chevalleyF_of_ne {i j : Fin (k + 1)} (hij : i ≠ j) :
    ⁅chevalleyE K k i, chevalleyF K k j⁆ = 0 := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      have h1 : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
      rw [← lie_skew]
      simp only [chevalleyE, chevalleyF, Fin.snoc_last, Fin.snoc_castSucc, lie_levi_upper,
        transpose_single, single_one_mul_single_one, if_neg h1, if_neg (Ne.symm h1), add_zero,
        map_zero, neg_zero]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have h1 : i.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i).ne
      simp only [chevalleyE, chevalleyF, Fin.snoc_last, Fin.snoc_castSucc, lie_levi_lower,
        transpose_single, single_one_mul_single_one, if_neg h1, if_neg (Ne.symm h1), neg_zero,
        sub_zero, map_zero]
    | cast j =>
      simp only [chevalleyE, chevalleyF, Fin.snoc_castSucc, ← LieHom.map_lie]
      rw [LieAlgebra.SpecialLinear.lie_single_castSucc_succ_single_succ_castSucc_of_ne K k
        (fun h => hij (by rw [h])), map_zero]

/-- The generators `h i` commute. -/
lemma lie_chevalleyH_chevalleyH (i j : Fin (k + 1)) :
    ⁅chevalleyH K k i, chevalleyH K k j⁆ = 0 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [chevalleyH, Fin.snoc_last, Fin.snoc_castSucc, ← LieHom.map_lie, sub_lie, lie_sub,
      Matrix.lie_single_self_single_self, sub_self, map_zero]

/-- The generators `h i` are linearly independent. -/
lemma linearIndependent_chevalleyH : LinearIndependent K (chevalleyH K k) := by
  have h1 : LinearIndependent K (Fin.snoc (fun i : Fin k =>
      (single i.castSucc i.castSucc (1 : K) - single i.succ i.succ 1 :
        Matrix (Fin (k + 1)) (Fin (k + 1)) K)) (single (Fin.last k) (Fin.last k) (1 : K)) :
      Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K) := by
    refine linearIndependent_finSnoc.mpr
      ⟨LieAlgebra.SpecialLinear.linearIndependent_single_sub_single K k, fun hmem => ?_⟩
    have hle : Submodule.span K (range fun i : Fin k =>
        (single i.castSucc i.castSucc (1 : K) - single i.succ i.succ 1 :
          Matrix (Fin (k + 1)) (Fin (k + 1)) K)) ≤
        LinearMap.ker (Matrix.traceLinearMap (Fin (k + 1)) K K) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [Matrix.trace_sub, Matrix.trace_single_eq_same]
    have := hle hmem
    simp [Matrix.trace_single_eq_same] at this
  have hinj : Function.Injective (levi (K := K) (l := Fin (k + 1))).toLinearMap := levi_injective
  have h2 := h1.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  rw [Fin.comp_snoc] at h2
  exact h2

/-- The generators `e i` and `f i` generate the symplectic Lie algebra. -/
lemma lieSpan_chevalleyE_chevalleyF (h2 : (2 : K) ≠ 0) :
    LieSubalgebra.lieSpan K _ (range (chevalleyE K k) ∪ range (chevalleyF K k)) =
      sp (Fin (k + 1)) K := by
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · induction i using Fin.lastCases with
      | last =>
        simp only [chevalleyE, Fin.snoc_last]
        exact upper_mem_sp (transpose_single _ _ _)
      | cast i =>
        simp only [chevalleyE, Fin.snoc_castSucc]
        exact levi_mem_sp _
    · induction i using Fin.lastCases with
      | last =>
        simp only [chevalleyF, Fin.snoc_last]
        exact lower_mem_sp (transpose_single _ _ _)
      | cast i =>
        simp only [chevalleyF, Fin.snoc_castSucc]
        exact levi_mem_sp _
  · have hE : ∀ i, chevalleyE K k i ∈ LieSubalgebra.lieSpan K _
        (range (chevalleyE K k) ∪ range (chevalleyF K k)) := fun i =>
      LieSubalgebra.subset_lieSpan (Or.inl (mem_range_self i))
    have hF : ∀ i, chevalleyF K k i ∈ LieSubalgebra.lieSpan K _
        (range (chevalleyE K k) ∪ range (chevalleyF K k)) := fun i =>
      LieSubalgebra.subset_lieSpan (Or.inr (mem_range_self i))
    refine sp_le_of_mem h2 (fun i => ?_) (fun i => ?_) ?_ ?_
    · simpa only [chevalleyE, Fin.snoc_castSucc] using hE i.castSucc
    · simpa only [chevalleyF, Fin.snoc_castSucc] using hF i.castSucc
    · simpa only [chevalleyE, Fin.snoc_last] using hE (Fin.last k)
    · simpa only [chevalleyF, Fin.snoc_last] using hF (Fin.last k)

/-- The symplectic Lie algebra `sp (Fin (k + 1)) K` has a basis, in the sense of
`LieAlgebra.Basis`, with the Cartan matrix `CartanMatrix.C (k + 1)`. -/
theorem exists_basis_cartanMatrix_C [CharZero K] :
    ∃ (H : LieSubalgebra K (sp (Fin (k + 1)) K)) (b : LieAlgebra.Basis (Fin (k + 1)) H),
      b.A = CartanMatrix.C (k + 1) :=
  LieSubalgebra.exists_basis_of_generators (sp (Fin (k + 1)) K) (CartanMatrix.C (k + 1))
    (chevalleyH K k) (chevalleyE K k) (chevalleyF K k)
    (lieSpan_chevalleyE_chevalleyF K k two_ne_zero)
    (LieSubalgebra.matrixTraceForm_nondegenerate_sp (R := K) (l := Fin (k + 1))
      two_ne_zero.isUnit)
    (linearIndependent_chevalleyH K k) (CartanMatrix.C_diag _)
    (lie_chevalleyE_chevalleyF K k) (lie_chevalleyH_chevalleyH K k)
    (lie_chevalleyH_chevalleyE K k) (lie_chevalleyH_chevalleyF K k)
    (fun _ _ hij => lie_chevalleyE_chevalleyF_of_ne K k hij)

end Basis

end LieAlgebra.Symplectic
