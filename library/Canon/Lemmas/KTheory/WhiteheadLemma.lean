/-
The Whitehead lemma: the group `K₁` of a ring is commutative.
-/
import Canon.RingTheory.KTheory.K1
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The Whitehead lemma

The group `AlgebraicKTheory.K₁ R` of a ring `R` is the quotient of the stable general linear
group by the normal closure of the elementary matrices.  It is commutative: for invertible
matrices `A`, `B` of size `n`, the block matrix `diag(A, 1)` is conjugate to `diag(1, A)` by the
signed block swap, which is a product of three block unipotent matrices, hence of elementary
matrices; and `diag(1, A)` commutes with `diag(B, 1)`.

## Main results

* `Matrix.GeneralLinearGroup.stabilize_apply`: the entries of a stabilised matrix.
* `Matrix.StableGeneralLinearGroup.blockHom_upper_mem`,
  `Matrix.StableGeneralLinearGroup.blockHom_lower_mem`: block unipotent matrices are products
  of elementary matrices.
* `AlgebraicKTheory.K₁.mul_comm`, `AlgebraicKTheory.ReducedK₁.mul_comm`: the groups `K₁ R`
  and `K̄₁ R` are commutative.
* `AlgebraicKTheory.ReducedK₁.prod_eq_of_perm`: in `K̄₁ R` the product of a list does not
  depend on the order of its members.
-/

universe u

open Matrix

namespace Matrix.GeneralLinearGroup

variable {R : Type u} [Ring R]

/-- The stabilisation of a matrix to the next size, as a matrix. -/
theorem coe_stabilizeSucc (n : ℕ) (A : GL (Fin n) R) :
    ((stabilizeSucc R n A : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      Matrix.of fun i j => Fin.lastCases (motive := fun _ => R)
        (Fin.lastCases (motive := fun _ => R) 1 (fun _ => 0) j)
        (fun i' => Fin.lastCases (motive := fun _ => R) 0
          (fun j' => (A : Matrix (Fin n) (Fin n) R) i' j') j) i :=
  rfl

/-- The stabilisation to the same size is the identity. -/
theorem stabilize_self (n : ℕ) (A : GL (Fin n) R) : stabilize R n n le_rfl A = A :=
  Nat.leRecOn_self (C := fun k => GL (Fin k) R) (next := fun {k} B => stabilizeSucc R k B) A

/-- The stabilisation to a size one larger is the stabilisation followed by one more step. -/
theorem stabilize_succ (n m : ℕ) (h : n ≤ m) (A : GL (Fin n) R) :
    stabilize R n (m + 1) (Nat.le_succ_of_le h) A = stabilizeSucc R m (stabilize R n m h A) := by
  simp only [stabilize, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Nat.leRecOn_succ h]

/-- The entries of a stabilised matrix: the matrix in the upper left corner, the identity in the
lower right corner, and zero elsewhere. -/
theorem stabilize_apply (n m : ℕ) (h : n ≤ m) (A : GL (Fin n) R) (i j : Fin m) :
    (stabilize R n m h A : Matrix (Fin m) (Fin m) R) i j =
      if hij : (i : ℕ) < n ∧ (j : ℕ) < n then
        (A : Matrix (Fin n) (Fin n) R) ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else if i = j then 1 else 0 := by
  induction m, h using Nat.le_induction with
  | base => rw [stabilize_self, dif_pos ⟨i.2, j.2⟩]
  | succ k hk ih =>
    rw [stabilize_succ n k hk, coe_stabilizeSucc, Matrix.of_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last, Fin.lastCases_last,
          dif_neg (fun h => absurd h.1 (by simp only [Fin.val_last]; omega)), if_pos rfl]
      | cast j =>
        rw [Fin.lastCases_last, Fin.lastCases_castSucc,
          dif_neg (fun h => absurd h.1 (by simp only [Fin.val_last]; omega)),
          if_neg (Fin.castSucc_ne_last j).symm]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_last,
          dif_neg (fun h => absurd h.2 (by simp only [Fin.val_last]; omega)),
          if_neg (Fin.castSucc_ne_last i)]
      | cast j =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, ih]
        simp only [Fin.val_castSucc, Fin.castSucc_inj]

end Matrix.GeneralLinearGroup

namespace Matrix.StableGeneralLinearGroup

open Matrix.GeneralLinearGroup

variable {R : Type u} [Ring R]

/-- A matrix and its stabilisation have the same class in the stable general linear group. -/
theorem of_stabilize (n m : ℕ) (h : n ≤ m) (A : GL (Fin n) R) :
    of R m (stabilize R n m h A) = of R n A := by
  show (⟦⟨m, stabilize R n m h A⟩⟧ : StableGeneralLinearGroup R) = ⟦⟨n, A⟩⟧
  exact DirectLimit.mk_apply (F := fun k : ℕ => GL (Fin k) R) (f := stabilize R) n m A h

/-- Reindexing of square matrices along a bijection of the index types, as a homomorphism of
monoids. -/
def reindexHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) : Matrix ι ι R →* Matrix κ κ R where
  toFun M := M.submatrix e.symm e.symm
  map_one' := Matrix.submatrix_one_equiv e.symm
  map_mul' M N := (Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm).symm

/-- The class in the stable general linear group of an invertible matrix of size `n + n` written
in four blocks of size `n`. -/
noncomputable def blockHom (n : ℕ) : GL (Fin n ⊕ Fin n) R →* StableGeneralLinearGroup R :=
  (of R (n + n)).comp (Units.map (reindexHom finSumFinEquiv))

/-- The block matrix `diag(A, 1)`, as a homomorphism of groups. -/
def blockLeft (n : ℕ) : GL (Fin n) R →* GL (Fin n ⊕ Fin n) R :=
  Units.map
    { toFun := fun A => Matrix.fromBlocks A 0 0 1
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun A B => by
        simp only [Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_mul, mul_one, zero_add] }

/-- The block matrix `diag(1, A)`, as a homomorphism of groups. -/
def blockRight (n : ℕ) : GL (Fin n) R →* GL (Fin n ⊕ Fin n) R :=
  Units.map
    { toFun := fun A => Matrix.fromBlocks 1 0 0 A
      map_one' := Matrix.fromBlocks_one
      map_mul' := fun A B => by
        simp only [Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_mul, mul_one, zero_add] }

/-- The class of a matrix in the stable general linear group is the class of the block matrix
`diag(A, 1)`. -/
theorem blockHom_blockLeft (n : ℕ) (A : GL (Fin n) R) :
    blockHom n (blockLeft n A) = of R n A := by
  rw [← of_stabilize n (n + n) (Nat.le_add_right n n) A]
  refine congrArg (of R (n + n)) (Units.ext ?_)
  ext i j
  rw [stabilize_apply]
  show (Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) R) 0 0 1).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm i j = _
  rw [Matrix.submatrix_apply]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₁, dif_pos ⟨by simp, by simp⟩]
      rfl
    | right j =>
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, dif_neg (fun h => absurd h.2 (by simp)),
        if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
      rfl
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₂₁, dif_neg (fun h => absurd h.1 (by simp)),
        if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
      rfl
    | right j =>
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₂, dif_neg (fun h => absurd h.1 (by simp)), Matrix.one_apply]
      simp only [Fin.natAdd_inj]

/-- The elementary matrix `1 + r e_{pq}` over any finite index type, as an invertible matrix. -/
def transvection {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) (h : p ≠ q) (r : R) :
    GL ι R where
  val := 1 + Matrix.single p q r
  inv := 1 - Matrix.single p q r
  val_inv := by
    simp only [mul_sub, mul_one, add_mul, one_mul, ne_eq, h.symm, not_false_eq_true,
      Matrix.single_mul_single_of_ne, add_zero, add_sub_cancel_right]
  inv_val := by
    simp only [mul_add, mul_one, sub_mul, one_mul, ne_eq, h.symm, not_false_eq_true,
      Matrix.single_mul_single_of_ne, sub_zero, sub_add_cancel]

/-- The class of an elementary matrix written in blocks lies in the elementary subgroup. -/
theorem blockHom_transvection_mem (n : ℕ) (p q : Fin n ⊕ Fin n) (h : p ≠ q) (r : R) :
    blockHom n (transvection p q h r) ∈ elementarySubgroup R := by
  refine Subgroup.subset_closure ⟨n + n, finSumFinEquiv p, finSumFinEquiv q,
    fun h' => h (finSumFinEquiv.injective h'), r, congrArg (of R (n + n)) (Units.ext ?_)⟩
  show (1 : Matrix (Fin (n + n)) (Fin (n + n)) R) + Matrix.single _ _ r =
    ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) + Matrix.single p q r).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, Matrix.submatrix_one_equiv,
    Matrix.submatrix_single_equiv, Equiv.symm_symm]

/-- The upper block unipotent matrix with the block `X` in the upper right corner. -/
def upper {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : GL (Fin n ⊕ Fin n) R where
  val := Matrix.fromBlocks 1 X 0 1
  inv := Matrix.fromBlocks 1 (-X) 0 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- The lower block unipotent matrix with the block `X` in the lower left corner. -/
def lower {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : GL (Fin n ⊕ Fin n) R where
  val := Matrix.fromBlocks 1 0 X 1
  inv := Matrix.fromBlocks 1 0 (-X) 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Upper block unipotent matrices multiply by adding their blocks. -/
theorem upper_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) :
    upper (X + Y) = upper X * upper Y :=
  Units.ext (by
    show Matrix.fromBlocks 1 (X + Y) 0 1 = Matrix.fromBlocks 1 X 0 1 * Matrix.fromBlocks 1 Y 0 1
    simp only [Matrix.fromBlocks_multiply, mul_one, mul_zero, add_zero, one_mul, zero_add,
      zero_mul, add_comm Y X])

/-- Lower block unipotent matrices multiply by adding their blocks. -/
theorem lower_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) :
    lower (X + Y) = lower X * lower Y :=
  Units.ext (by
    show Matrix.fromBlocks 1 0 (X + Y) 1 = Matrix.fromBlocks 1 0 X 1 * Matrix.fromBlocks 1 0 Y 1
    simp only [Matrix.fromBlocks_multiply, mul_one, mul_zero, add_zero, one_mul, zero_add,
      zero_mul])

/-- The upper block unipotent matrix of the zero block is the identity. -/
theorem upper_zero {n : ℕ} : upper (0 : Matrix (Fin n) (Fin n) R) = 1 :=
  Units.ext Matrix.fromBlocks_one

/-- The lower block unipotent matrix of the zero block is the identity. -/
theorem lower_zero {n : ℕ} : lower (0 : Matrix (Fin n) (Fin n) R) = 1 :=
  Units.ext Matrix.fromBlocks_one

/-- The upper block unipotent matrix of a block with one nonzero entry is elementary. -/
theorem upper_single {n : ℕ} (i j : Fin n) (r : R) :
    upper (Matrix.single i j r) = transvection (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr r :=
  Units.ext (by
    show Matrix.fromBlocks 1 (Matrix.single i j r) 0 1 = 1 + Matrix.single (Sum.inl i) (Sum.inr j) r
    ext (a | a) (b | b) <;>
      simp [Matrix.single_apply, Matrix.one_apply])

/-- The lower block unipotent matrix of a block with one nonzero entry is elementary. -/
theorem lower_single {n : ℕ} (i j : Fin n) (r : R) :
    lower (Matrix.single i j r) = transvection (Sum.inr i) (Sum.inl j) Sum.inr_ne_inl r :=
  Units.ext (by
    show Matrix.fromBlocks 1 0 (Matrix.single i j r) 1 = 1 + Matrix.single (Sum.inr i) (Sum.inl j) r
    ext (a | a) (b | b) <;>
      simp [Matrix.single_apply, Matrix.one_apply])

/-- The class of an upper block unipotent matrix lies in the elementary subgroup. -/
theorem blockHom_upper_mem {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    blockHom n (upper X) ∈ elementarySubgroup R := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [upper_zero, map_one]; exact one_mem _
  | h_add X Y hX hY => rw [upper_add, map_mul]; exact mul_mem hX hY
  | h_std_basis i j r => rw [upper_single]; exact blockHom_transvection_mem n _ _ _ r

/-- The class of a lower block unipotent matrix lies in the elementary subgroup. -/
theorem blockHom_lower_mem {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    blockHom n (lower X) ∈ elementarySubgroup R := by
  induction X using Matrix.induction_on' with
  | h_zero => rw [lower_zero, map_one]; exact one_mem _
  | h_add X Y hX hY => rw [lower_add, map_mul]; exact mul_mem hX hY
  | h_std_basis i j r => rw [lower_single]; exact blockHom_transvection_mem n _ _ _ r

/-- The signed block swap, a product of three block unipotent matrices. -/
def blockSwap (n : ℕ) : GL (Fin n ⊕ Fin n) R :=
  upper 1 * lower (-1) * upper 1

/-- The class of the signed block swap lies in the elementary subgroup. -/
theorem blockHom_blockSwap_mem (n : ℕ) :
    blockHom n (blockSwap n : GL (Fin n ⊕ Fin n) R) ∈ elementarySubgroup R := by
  rw [blockSwap, map_mul, map_mul]
  exact mul_mem (mul_mem (blockHom_upper_mem 1) (blockHom_lower_mem (-1))) (blockHom_upper_mem 1)

/-- The signed block swap conjugates `diag(A, 1)` to `diag(1, A)`. -/
theorem blockSwap_mul_blockLeft (n : ℕ) (A : GL (Fin n) R) :
    blockSwap n * blockLeft n A = blockRight n A * blockSwap n :=
  Units.ext (by
    show Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1 *
        Matrix.fromBlocks (A : Matrix (Fin n) (Fin n) R) 0 0 1 =
      Matrix.fromBlocks 1 0 0 (A : Matrix (Fin n) (Fin n) R) *
        (Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 * Matrix.fromBlocks 1 1 0 1)
    simp only [Matrix.fromBlocks_multiply, mul_one, mul_zero, add_zero, one_mul, zero_add,
      zero_mul, mul_neg, neg_mul, add_neg_cancel, neg_add_cancel, neg_zero])

/-- The block matrices `diag(1, A)` and `diag(B, 1)` commute. -/
theorem blockRight_mul_blockLeft (n : ℕ) (A B : GL (Fin n) R) :
    blockRight n A * blockLeft n B = blockLeft n B * blockRight n A :=
  Units.ext (by
    show Matrix.fromBlocks 1 0 0 (A : Matrix (Fin n) (Fin n) R) *
        Matrix.fromBlocks (B : Matrix (Fin n) (Fin n) R) 0 0 1 =
      Matrix.fromBlocks (B : Matrix (Fin n) (Fin n) R) 0 0 1 *
        Matrix.fromBlocks 1 0 0 (A : Matrix (Fin n) (Fin n) R)
    simp only [Matrix.fromBlocks_multiply, mul_one, mul_zero, add_zero, one_mul, zero_add,
      zero_mul])

end Matrix.StableGeneralLinearGroup

namespace AlgebraicKTheory

open Matrix.StableGeneralLinearGroup

variable {R : Type u} [Ring R]

/-- The classes in `K₁` of two invertible matrices of the same size commute. -/
theorem K₁.mk_of_mul_comm (n : ℕ) (A B : GL (Fin n) R) :
    (QuotientGroup.mk (of R n A) : K₁ R) * QuotientGroup.mk (of R n B) =
      QuotientGroup.mk (of R n B) * QuotientGroup.mk (of R n A) := by
  have hW : (QuotientGroup.mk (blockHom n (blockSwap n : GL (Fin n ⊕ Fin n) R)) : K₁ R) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (blockHom_blockSwap_mem n))
  have hA : (QuotientGroup.mk (blockHom n (blockLeft n A)) : K₁ R) =
      QuotientGroup.mk (blockHom n (blockRight n A)) := by
    have h := congrArg (fun g => (QuotientGroup.mk (blockHom n g) : K₁ R))
      (blockSwap_mul_blockLeft n A)
    simp only [map_mul, QuotientGroup.mk_mul, hW, one_mul, mul_one] at h
    exact h
  have hc := congrArg (fun g => (QuotientGroup.mk (blockHom n g) : K₁ R))
    (blockRight_mul_blockLeft n A B)
  simp only [map_mul, QuotientGroup.mk_mul] at hc
  rw [← blockHom_blockLeft n A, ← blockHom_blockLeft n B, hA]
  exact hc

/-- **The Whitehead lemma**: the group `K₁` of a ring is commutative. -/
protected theorem K₁.mul_comm (x y : K₁ R) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      induction x, y using DirectLimit.induction₂ with
      | ih n A B => exact K₁.mk_of_mul_comm n A B

/-- The reduced group `K̄₁` of a ring is commutative. -/
protected theorem ReducedK₁.mul_comm (x y : ReducedK₁ R) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, K₁.mul_comm]

/-- In `K̄₁` of a ring the product of a list does not depend on the order of its members. -/
theorem ReducedK₁.prod_eq_of_perm {l l' : List (ReducedK₁ R)} (h : l.Perm l') :
    l.prod = l'.prod :=
  h.prod_eq' (List.pairwise_of_forall fun x y => ReducedK₁.mul_comm x y)

end AlgebraicKTheory
