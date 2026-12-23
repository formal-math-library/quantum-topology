/-
Unitary systems of multipliers are sums of irreducible ones.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Decomposition of unitary systems

A finite-dimensional space with unitary operators is the orthogonal sum of irreducible invariant
subspaces.  In matrices: isometries `U j` with `∑ j, U j * (U j)ᴴ = 1` intertwine irreducible
systems with the given one.

## Main definitions

* `LaszloTheta.UnitaryDecomposition`.

## Main results

* `LaszloTheta.nonempty_unitaryDecomposition`.
-/

noncomputable section

open Module Matrix
open scoped ComplexOrder

namespace LaszloTheta

/-- The matrix with given columns. -/
def columnMatrix {N n : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin n) ℂ :=
  Matrix.of fun i j => b j i

/-- The products of the columns of two matrices. -/
theorem columnMatrix_conjTranspose_mul {N n m : ℕ} (b : Fin n → EuclideanSpace ℂ (Fin N))
    (c : Fin m → EuclideanSpace ℂ (Fin N)) (i : Fin n) (j : Fin m) :
    ((columnMatrix b)ᴴ * columnMatrix c) i j = inner ℂ (b i) (c j) := by
  simp [columnMatrix, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- A subspace and its orthogonal complement as the images of isometries. -/
theorem exists_isometries {N : ℕ} (S : Submodule ℂ (Fin N → ℂ)) :
    ∃ (n₁ n₂ : ℕ) (V₁ : Matrix (Fin N) (Fin n₁) ℂ) (V₂ : Matrix (Fin N) (Fin n₂) ℂ),
      n₁ = finrank ℂ S ∧ n₁ + n₂ = N ∧ V₁ᴴ * V₁ = 1 ∧ V₂ᴴ * V₂ = 1 ∧ V₁ᴴ * V₂ = 0 ∧
        V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1 ∧ (∀ v, V₁.mulVec v ∈ S) ∧ ∀ v ∈ S, V₂ᴴ.mulVec v = 0 := by
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    S.map (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap
  have hK : finrank ℂ K = finrank ℂ S := LinearEquiv.finrank_map_eq _ S
  let b₁ := stdOrthonormalBasis ℂ K
  let b₂ := stdOrthonormalBasis ℂ Kᗮ
  let V₁ := columnMatrix fun j => (b₁ j : EuclideanSpace ℂ (Fin N))
  let V₂ := columnMatrix fun j => (b₂ j : EuclideanSpace ℂ (Fin N))
  have hdim : finrank ℂ K + finrank ℂ Kᗮ = N := by
    rw [K.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have h11 : V₁ᴴ * V₁ = 1 := by
    ext i j
    rw [columnMatrix_conjTranspose_mul, ← Submodule.coe_inner, orthonormal_iff_ite.1 b₁.orthonormal,
      Matrix.one_apply]
  have h22 : V₂ᴴ * V₂ = 1 := by
    ext i j
    rw [columnMatrix_conjTranspose_mul, ← Submodule.coe_inner, orthonormal_iff_ite.1 b₂.orthonormal,
      Matrix.one_apply]
  have h12 : V₁ᴴ * V₂ = 0 := by
    ext i j
    rw [columnMatrix_conjTranspose_mul]
    exact Submodule.inner_right_of_mem_orthogonal (b₁ i).2 (b₂ j).2
  have h21 : V₂ᴴ * V₁ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose V₁, ← Matrix.conjTranspose_mul, h12,
      Matrix.conjTranspose_zero]
  have hsum : V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1 := by
    rw [← Matrix.fromCols_mul_fromRows]
    refine (Matrix.mul_eq_one_comm_of_card_eq (Fin N) (Fin _ ⊕ Fin _) ℂ (by simp [hdim])).2 ?_
    rw [Matrix.fromRows_mul_fromCols, h11, h12, h21, h22, Matrix.fromBlocks_one]
  refine ⟨_, _, V₁, V₂, hK, hdim, h11, h22, h12, hsum, fun v => ?_, fun v hv => ?_⟩
  · have h : V₁.mulVec v = ∑ j, v j • ((b₁ j : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ) := by
      funext i
      simp [V₁, columnMatrix, Matrix.mulVec, dotProduct, mul_comm]
    rw [h]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨w, hw, hwj⟩ := (b₁ j).2
    rw [← hwj]
    exact hw
  · funext i
    have h : inner ℂ (b₂ i : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 v) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K := K) ⟨v, hv, rfl⟩ (b₂ i).2
    simpa [V₂, columnMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using h

variable {g : ℕ}

/-- A decomposition of a system of unitary matrices into irreducible ones: isometries onto
orthogonal subspaces that span the space. -/
structure UnitaryDecomposition {N : ℕ} (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) where
  /-- The indices of the parts. -/
  index : Type
  /-- There are finitely many parts. -/
  fintype : Fintype index
  /-- The dimensions of the parts. -/
  rank : index → ℕ
  /-- The isometries onto the parts. -/
  embed : ∀ j, Matrix (Fin N) (Fin (rank j)) ℂ
  /-- The irreducible systems. -/
  part : ∀ j, Fin g × Fin 2 → Matrix (Fin (rank j)) (Fin (rank j)) ℂ
  rank_pos : ∀ j, 0 < rank j
  unitary : ∀ j x, part j x ∈ unitaryGroup (Fin (rank j)) ℂ
  irreducible : ∀ j, IsIrreducibleSystem (part j)
  mul_embed : ∀ j x, R x * embed j = embed j * part j x
  isometry : ∀ j, (embed j)ᴴ * embed j = 1
  orthogonal : ∀ i j, i ≠ j → (embed i)ᴴ * embed j = 0
  sum_eq : ∑ j, embed j * (embed j)ᴴ = 1

instance {N : ℕ} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} (D : UnitaryDecomposition R) :
    Fintype D.index :=
  D.fintype

/-- The parts of a system have at most its dimension. -/
theorem UnitaryDecomposition.rank_le {N : ℕ} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (D : UnitaryDecomposition R) (j : D.index) : D.rank j ≤ N := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := (D.embed j).mulVecLin) <|
    Function.LeftInverse.injective (g := (D.embed j)ᴴ.mulVecLin) fun v => by
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, D.isometry, one_mulVec]
  simpa using h1

/-- Multipliers of rank one are irreducible. -/
theorem isIrreducibleSystem_one (R : Fin g × Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) :
    IsIrreducibleSystem R := fun S _ => by
  rcases eq_or_ne S ⊥ with hS | hS
  · exact .inl hS
  · refine .inr (Submodule.eq_top_of_finrank_eq (le_antisymm S.finrank_le ?_))
    rw [Module.finrank_fin_fun]
    exact Nat.pos_of_ne_zero fun h0 => hS (Submodule.finrank_eq_zero.1 h0)

/-- The irreducible unitary systems of rank at most `N`. -/
structure IrreducibleSystem (g N : ℕ) where
  /-- The rank. -/
  rank : ℕ
  /-- The matrices. -/
  system : Fin g × Fin 2 → Matrix (Fin rank) (Fin rank) ℂ
  rank_le : rank ≤ N
  unitary : ∀ x, system x ∈ unitaryGroup (Fin rank) ℂ
  irreducible : IsIrreducibleSystem system

/-- The irreducible parts of a unitary system. -/
def UnitaryDecomposition.constituent {N : ℕ} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (D : UnitaryDecomposition R) (j : D.index) : IrreducibleSystem g N :=
  ⟨D.rank j, D.part j, D.rank_le j, D.unitary j, D.irreducible j⟩

/-- The part of a unitary matrix on an invariant subspace is unitary. -/
theorem mem_unitaryGroup_of_mul_eq {N n : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R ∈ unitaryGroup (Fin N) ℂ) {V : Matrix (Fin N) (Fin n) ℂ} (hV : Vᴴ * V = 1)
    {A : Matrix (Fin n) (Fin n) ℂ} (h : R * V = V * A) : A ∈ unitaryGroup (Fin n) ℂ := by
  refine mem_unitaryGroup_iff'.2 ?_
  have h1 : (V * A)ᴴ * (V * A) = 1 := by
    rw [← h, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ,
      show Rᴴ * R = 1 from mem_unitaryGroup_iff'.1 hR, Matrix.one_mul, hV]
  rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul] at h1

/-- The complement of an invariant subspace of a unitary matrix is invariant. -/
theorem conjTranspose_mul_mul_eq_zero {N n₁ n₂ : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : R ∈ unitaryGroup (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin n₁) ℂ}
    {V₂ : Matrix (Fin N) (Fin n₂) ℂ} (h11 : V₁ᴴ * V₁ = 1) (hsum : V₁ * V₁ᴴ + V₂ * V₂ᴴ = 1)
    {A : Matrix (Fin n₁) (Fin n₁) ℂ} (h : R * V₁ = V₁ * A) : V₁ᴴ * R * V₂ = 0 := by
  have hA : A * Aᴴ = 1 := mem_unitaryGroup_iff.1 (mem_unitaryGroup_of_mul_eq hR h11 h)
  have hA' : A = V₁ᴴ * R * V₁ := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h11, Matrix.one_mul]
  refine self_mul_conjTranspose_eq_zero.1 ?_
  have h1 : V₁ᴴ * R * (V₁ * V₁ᴴ + V₂ * V₂ᴴ) * (V₁ᴴ * R)ᴴ = 1 := by
    rw [hsum, Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc R, show R * Rᴴ = 1 from mem_unitaryGroup_iff.1 hR, Matrix.one_mul, h11]
  have h2 : V₁ᴴ * R * V₁ * (V₁ᴴ * R * V₁)ᴴ + V₁ᴴ * R * V₂ * (V₁ᴴ * R * V₂)ᴴ = 1 := by
    rw [← h1, Matrix.mul_add, Matrix.add_mul, conjTranspose_mul (V₁ᴴ * R) V₁,
      conjTranspose_mul (V₁ᴴ * R) V₂]
    simp only [Matrix.mul_assoc]
  rwa [← hA', hA, add_eq_left] at h2

/-- **A unitary system is an orthogonal sum of irreducible ones.** -/
theorem nonempty_unitaryDecomposition {N : ℕ} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ x, R x ∈ unitaryGroup (Fin N) ℂ) : Nonempty (UnitaryDecomposition R) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨{
      index := Empty, fintype := inferInstance, rank := Empty.elim, embed := fun j => j.elim
      part := fun j => j.elim, rank_pos := fun j => j.elim, unitary := fun j => j.elim
      irreducible := fun j => j.elim, mul_embed := fun j => j.elim, isometry := fun j => j.elim
      orthogonal := fun j => j.elim, sum_eq := Subsingleton.elim _ _ }⟩
  by_cases hirr : IsIrreducibleSystem R
  · exact ⟨{
      index := Unit, fintype := inferInstance, rank := fun _ => N, embed := fun _ => 1
      part := fun _ => R, rank_pos := fun _ => hN, unitary := fun _ => hR
      irreducible := fun _ => hirr, mul_embed := fun _ x => by rw [Matrix.mul_one, Matrix.one_mul]
      isometry := fun _ => by simp
      orthogonal := fun i j h => absurd (Subsingleton.elim i j) h, sum_eq := by simp }⟩
  simp only [IsIrreducibleSystem, not_forall, not_or] at hirr
  obtain ⟨S, hS, hbot, htop⟩ := hirr
  obtain ⟨n₁, n₂, V₁, V₂, hn₁, hn, h11, h22, h12, hsum, hV₁, hV₂⟩ := exists_isometries S
  have hpos : 0 < n₁ := hn₁ ▸ Nat.pos_of_ne_zero fun h => hbot (Submodule.finrank_eq_zero.1 h)
  have hlt : n₁ < N := by
    have h := Submodule.finrank_lt htop
    rwa [Module.finrank_fin_fun, ← hn₁] at h
  have hinv : ∀ x, V₂ᴴ * (R x * V₁) = 0 := fun x => by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact hV₂ _ (hS x _ (hV₁ _))
  have h1 : ∀ x, R x * V₁ = V₁ * (V₁ᴴ * R x * V₁) := fun x => by
    calc R x * V₁ = (V₁ * V₁ᴴ + V₂ * V₂ᴴ) * (R x * V₁) := by rw [hsum, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.add_mul, Matrix.mul_assoc V₂, hinv, Matrix.mul_zero, add_zero]
        simp only [Matrix.mul_assoc]
  have h2 : ∀ x, R x * V₂ = V₂ * (V₂ᴴ * R x * V₂) := fun x => by
    calc R x * V₂ = (V₁ * V₁ᴴ + V₂ * V₂ᴴ) * (R x * V₂) := by rw [hsum, Matrix.one_mul]
      _ = V₁ * (V₁ᴴ * R x * V₂) + V₂ * (V₂ᴴ * R x * V₂) := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [conjTranspose_mul_mul_eq_zero (hR x) h11 hsum (h1 x), Matrix.mul_zero, zero_add]
  obtain ⟨D₁⟩ := ih n₁ hlt (R := fun x => V₁ᴴ * R x * V₁) fun x =>
    mem_unitaryGroup_of_mul_eq (hR x) h11 (h1 x)
  obtain ⟨D₂⟩ := ih n₂ ((lt_add_of_pos_left _ hpos).trans_eq hn) (R := fun x => V₂ᴴ * R x * V₂)
      fun x =>
    mem_unitaryGroup_of_mul_eq (hR x) h22 (h2 x)
  have h21 : V₂ᴴ * V₁ = 0 := by
    rw [← conjTranspose_conjTranspose V₁, ← conjTranspose_mul, h12, conjTranspose_zero]
  have hmul : ∀ {m n : ℕ} {V : Matrix (Fin N) (Fin m) ℂ} {U : Matrix (Fin m) (Fin n) ℂ}
      {A : Fin g × Fin 2 → Matrix (Fin m) (Fin m) ℂ} {B : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
      (_ : ∀ x, R x * V = V * A x) (_ : ∀ x, A x * U = U * B x) (x),
      R x * (V * U) = V * U * B x := fun hV hU x => by
    rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc, hU, Matrix.mul_assoc]
  have hprod : ∀ {m m' n n' : ℕ} (V : Matrix (Fin N) (Fin m) ℂ) (V' : Matrix (Fin N) (Fin m') ℂ)
      (U : Matrix (Fin m) (Fin n) ℂ) (U' : Matrix (Fin m') (Fin n') ℂ),
      (V * U)ᴴ * (V' * U') = Uᴴ * (Vᴴ * V' * U') := fun V V' U U' => by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have i11 : ∀ j, (V₁ * D₁.embed j)ᴴ * (V₁ * D₁.embed j) = 1 := fun j => by
    rw [hprod, h11, Matrix.one_mul, D₁.isometry]
  have i22 : ∀ j, (V₂ * D₂.embed j)ᴴ * (V₂ * D₂.embed j) = 1 := fun j => by
    rw [hprod, h22, Matrix.one_mul, D₂.isometry]
  have o11 : ∀ i j, i ≠ j → (V₁ * D₁.embed i)ᴴ * (V₁ * D₁.embed j) = 0 := fun i j h => by
    rw [hprod, h11, Matrix.one_mul, D₁.orthogonal i j h]
  have o12 : ∀ i j, (V₁ * D₁.embed i)ᴴ * (V₂ * D₂.embed j) = 0 := fun i j => by
    rw [hprod, h12, Matrix.zero_mul, Matrix.mul_zero]
  have o21 : ∀ i j, (V₂ * D₂.embed i)ᴴ * (V₁ * D₁.embed j) = 0 := fun i j => by
    rw [hprod, h21, Matrix.zero_mul, Matrix.mul_zero]
  have o22 : ∀ i j, i ≠ j → (V₂ * D₂.embed i)ᴴ * (V₂ * D₂.embed j) = 0 := fun i j h => by
    rw [hprod, h22, Matrix.one_mul, D₂.orthogonal i j h]
  exact ⟨{
    index := D₁.index ⊕ D₂.index
    fintype := inferInstance
    rank := Sum.elim D₁.rank D₂.rank
    embed := Sum.rec (fun j => V₁ * D₁.embed j) fun j => V₂ * D₂.embed j
    part := Sum.rec D₁.part D₂.part
    rank_pos := Sum.rec D₁.rank_pos D₂.rank_pos
    unitary := Sum.rec D₁.unitary D₂.unitary
    irreducible := Sum.rec D₁.irreducible D₂.irreducible
    mul_embed := Sum.rec (fun j => hmul h1 (D₁.mul_embed j)) fun j => hmul h2 (D₂.mul_embed j)
    isometry := Sum.rec i11 i22
    orthogonal := Sum.rec
      (fun i => Sum.rec (fun j h => o11 i j fun e => h (congrArg _ e)) fun j _ => o12 i j)
      fun i => Sum.rec (fun j _ => o21 i j) fun j h => o22 i j fun e => h (congrArg _ e)
    sum_eq := by
      have hV : ∀ {m n : ℕ} (V : Matrix (Fin N) (Fin m) ℂ) (U : Matrix (Fin m) (Fin n) ℂ),
          V * U * (V * U)ᴴ = V * (U * Uᴴ) * Vᴴ := fun V U => by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hV V₁ (D₁.embed j))
        (Finset.sum_congr rfl fun j _ => hV V₂ (D₂.embed j))).trans ?_
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, D₁.sum_eq, ← Matrix.sum_mul, ← Matrix.mul_sum,
        D₂.sum_eq, Matrix.mul_one, Matrix.mul_one, hsum] }⟩

end LaszloTheta
