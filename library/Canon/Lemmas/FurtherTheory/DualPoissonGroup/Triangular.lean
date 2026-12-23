/-
Triangular matrices: exponentials, inverses and pairs with inverse diagonals.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.TypeA
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Pairs of triangular matrices with inverse diagonals

The pairs `(b₊, b₋)` of an upper and a lower triangular matrix with `(b₊)ᵢᵢ (b₋)ᵢᵢ = 1` form a
group under multiplication. The exponential maps the strictly upper triangular matrices onto the
unipotent upper triangular ones. The image of the pairs under `(b₊, b₋) ↦ b₊ b₋⁻¹` is the big
cell of products of an upper and a lower triangular invertible matrix.

* `FurtherTheory.DualPoissonTypeA.exists_exp_eq`: every unipotent is an exponential.
* `FurtherTheory.DualPoissonTypeA.IsDualPair`: the pairs with inverse diagonals, with `mul`,
  `inv`, and `isDualPair_image_eq`, `isDualPair_fibre`.
-/

noncomputable section

open Matrix

namespace FurtherTheory.DualPoissonTypeA

variable {N : ℕ} {M M' : Matrix (Fin N) (Fin N) ℂ}

/-- An upper triangular matrix is `BlockTriangular` for the identity. -/
theorem IsUpperBy.blockTriangular (h : IsUpperBy 0 M) : BlockTriangular M id :=
  fun a b hab => h a b (by simpa using hab)

/-- The diagonal of a product of upper triangular matrices. -/
theorem IsUpperBy.diag_mul (h : IsUpperBy 0 M) (h' : IsUpperBy 0 M') (a : Fin N) :
    (M * M') a a = M a a * M' a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hb | hb
    · rw [h a b (by simpa using hb), zero_mul]
    · rw [h' b a (by simpa using hb), mul_zero]
  · simp

/-- Diagonal matrices are upper triangular. -/
theorem isUpperBy_diagonal (d : Fin N → ℂ) : IsUpperBy 0 (diagonal d) :=
  fun a b hb => diagonal_apply_ne _ (fun h => by subst h; omega)

/-- A unipotent upper triangular matrix. -/
def IsUnipotentUpper (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUpperBy 0 M ∧ ∀ a, M a a = 1

/-- An upper triangular matrix with nonzero diagonal is invertible, with such an inverse. -/
theorem IsUpperBy.exists_inverse (h : IsUpperBy 0 M) (hd : ∀ a, M a a ≠ 0) :
    IsUnit M.det ∧ IsUpperBy 0 M⁻¹ ∧ ∀ a, M⁻¹ a a = (M a a)⁻¹ := by
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular h.blockTriangular, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hd a
  have : Invertible M := Matrix.invertibleOfIsUnitDet M hdet
  have hi : IsUpperBy 0 M⁻¹ := fun a b hb =>
    Matrix.blockTriangular_inv_of_blockTriangular h.blockTriangular (show id b < id a from by
      simpa using hb)
  refine ⟨hdet, hi, fun a => ?_⟩
  have he : (M * M⁻¹) a a = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply_eq]
  rw [h.diag_mul hi] at he
  exact eq_inv_of_mul_eq_one_right he

/-! ### Exponentials -/

/-- Strictly upper triangular matrices have vanishing `N`-th power. -/
theorem IsUpperBy.pow_eq_zero (h : IsUpperBy 1 M) : M ^ N = 0 := by
  have hp : ∀ k, IsUpperBy k (M ^ k) := fun k => by
    induction k with
    | zero =>
      intro a b hb
      rw [pow_zero, Matrix.one_apply_ne (fun e => by subst e; omega)]
    | succ k ih => rw [pow_succ]; exact ih.mul h
  ext a b
  exact hp N a b (by omega)

/-- A strictly upper triangular matrix is nilpotent. -/
theorem IsUpperBy.isNilpotent (h : IsUpperBy 1 M) : IsNilpotent M := ⟨N, h.pow_eq_zero⟩

/-- The exponential as a sum. -/
theorem exp_eq_sum_smul {k : ℕ} (h : M ^ k = 0) :
    IsNilpotent.exp M = ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹) • M ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp [Rat.smul_def]

/-- The exponential commutes with transposition. -/
theorem exp_transpose (h : IsNilpotent M) :
    IsNilpotent.exp Mᵀ = (IsNilpotent.exp M)ᵀ := by
  obtain ⟨k, hk⟩ := h
  rw [exp_eq_sum_smul hk, exp_eq_sum_smul (k := k) (by rw [← transpose_pow, hk, transpose_zero]),
    transpose_sum]
  simp [transpose_pow]

/-- Changing `X` by a matrix `D` higher in the filtration changes its powers higher still. -/
theorem IsUpperBy.pow_add_sub {X D : Matrix (Fin N) (Fin N) ℂ} {k : ℕ} (hX : IsUpperBy 1 X)
    (hD : IsUpperBy k D) (hk : 1 ≤ k) :
    ∀ m, IsUpperBy (k + m) ((X + D) ^ (m + 1) - X ^ (m + 1))
  | 0 => by simpa using hD
  | m + 1 => by
    have h1 : IsUpperBy 1 (X + D) := fun a b h => by
      simp [hX a b h, hD a b (by omega)]
    have hp : ∀ j, IsUpperBy (j + 1) (X ^ (j + 1)) := fun j => by
      induction j with
      | zero => simpa using hX
      | succ j ih => rw [pow_succ]; exact ih.mul hX
    have e : (X + D) ^ (m + 1 + 1) - X ^ (m + 1 + 1) =
        (X + D) * ((X + D) ^ (m + 1) - X ^ (m + 1)) + D * X ^ (m + 1) := by
      rw [pow_succ' (X + D), pow_succ' X]
      noncomm_ring
    rw [e]
    intro a b hb
    rw [Matrix.add_apply, (h1.mul (IsUpperBy.pow_add_sub hX hD hk m)) a b (by omega),
      (hD.mul (hp m)) a b (by omega), add_zero]

/-- **Every unipotent upper triangular matrix is the exponential of a strictly upper one.** -/
theorem exists_exp_eq {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnipotentUpper U) :
    ∃ X, IsUpperBy 1 X ∧ IsNilpotent.exp X = U := by
  suffices h : ∀ k, 1 ≤ k → ∃ X, IsUpperBy 1 X ∧ IsUpperBy k (U - IsNilpotent.exp X) by
    obtain ⟨X, hX, hk⟩ := h (N + 1) (by omega)
    exact ⟨X, hX, (sub_eq_zero.1 (by ext a b; exact hk a b (by omega))).symm⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, fun _ _ _ => rfl, fun a b hb => ?_⟩
    rw [IsNilpotent.exp_zero, Matrix.sub_apply]
    by_cases hab : a = b
    · subst hab; rw [hU.2, Matrix.one_apply_eq, sub_self]
    · rw [hU.1 a b (by have := Fin.val_ne_iff.2 hab; omega), Matrix.one_apply_ne hab, sub_zero]
  | succ k hk ih =>
    obtain ⟨X, hX, hD⟩ := ih
    generalize hDdef : U - IsNilpotent.exp X = D at hD
    have hXD : IsUpperBy 1 (X + D) := fun a b h => by simp [hX a b h, hD a b (by omega)]
    refine ⟨X + D, hXD, ?_⟩
    have hsum : IsNilpotent.exp (X + D) - IsNilpotent.exp X - D =
        ∑ i ∈ Finset.range N, (((i + 2).factorial : ℂ)⁻¹) •
          ((X + D) ^ (i + 2) - X ^ (i + 2)) := by
      rw [exp_eq_sum_smul (k := N + 2) (by rw [pow_add, hXD.pow_eq_zero, zero_mul]),
        exp_eq_sum_smul (k := N + 2) (by rw [pow_add, hX.pow_eq_zero, zero_mul]),
        ← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ']
      simp [smul_sub]
    intro a b hb
    have e : U - IsNilpotent.exp (X + D) = -(IsNilpotent.exp (X + D) - IsNilpotent.exp X - D) := by
      rw [← hDdef]; abel
    rw [e, hsum, Matrix.neg_apply, Matrix.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.smul_apply, (IsUpperBy.pow_add_sub hX hD hk (i + 1)) a b (by omega), smul_zero]

/-- The exponential of a strictly upper triangular matrix is unipotent upper triangular. -/
theorem isUnipotentUpper_exp (h : IsUpperBy 1 M) : IsUnipotentUpper (IsNilpotent.exp M) := by
  have hp : ∀ j, IsUpperBy (j + 1) (M ^ (j + 1)) := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [pow_succ]; exact ih.mul h
  rw [exp_eq_sum_smul (k := N + 1) (by rw [pow_succ, h.pow_eq_zero, zero_mul]),
    Finset.sum_range_succ']
  constructor
  · intro a b hb
    rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero fun i _ => by
      rw [Matrix.smul_apply, hp i a b (by omega), smul_zero]]
    simp [Matrix.one_apply_ne (show a ≠ b from fun e => by subst e; omega)]
  · intro a
    rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero fun i _ => by
      rw [Matrix.smul_apply, hp i a a (by omega), smul_zero]]
    simp

/-! ### Pairs with inverse diagonals -/

/-- An upper and a lower triangular matrix with inverse diagonals. -/
def IsDualPair (p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUpperBy 0 p.1 ∧ IsUpperBy 0 p.2ᵀ ∧ ∀ a, p.1 a a * p.2 a a = 1

/-- The diagonal entries of a pair do not vanish. -/
theorem IsDualPair.diag_ne_zero {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (h : IsDualPair p) (a : Fin N) : p.1 a a ≠ 0 ∧ p.2ᵀ a a ≠ 0 :=
  ⟨left_ne_zero_of_mul_eq_one (h.2.2 a), right_ne_zero_of_mul_eq_one (h.2.2 a)⟩

/-- Both members of a pair are invertible. -/
theorem IsDualPair.isUnit_det {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (h : IsDualPair p) : IsUnit p.1.det ∧ IsUnit p.2.det :=
  ⟨(h.1.exists_inverse fun a => (h.diag_ne_zero a).1).1,
    by simpa [det_transpose] using (h.2.1.exists_inverse fun a => (h.diag_ne_zero a).2).1⟩

/-- The pairs are closed under products. -/
theorem IsDualPair.mul {p q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (hp : IsDualPair p) (hq : IsDualPair q) : IsDualPair (p * q) := by
  refine ⟨hp.1.mul hq.1, ?_, fun a => ?_⟩
  · rw [Prod.snd_mul, transpose_mul]
    exact hq.2.1.mul hp.2.1
  · have h2 := hq.2.1.diag_mul hp.2.1 a
    rw [← transpose_mul, transpose_apply, transpose_apply, transpose_apply] at h2
    rw [Prod.fst_mul, Prod.snd_mul, hp.1.diag_mul hq.1, h2]
    linear_combination (q.1 a a * q.2 a a) * hp.2.2 a + hq.2.2 a

/-- The pairs are closed under inverses. -/
theorem IsDualPair.inv {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (h : IsDualPair p) : IsDualPair (p.1⁻¹, p.2⁻¹) := by
  obtain ⟨-, h1, d1⟩ := h.1.exists_inverse fun a => (h.diag_ne_zero a).1
  obtain ⟨-, h2, d2⟩ := h.2.1.exists_inverse fun a => (h.diag_ne_zero a).2
  rw [← transpose_nonsing_inv] at h2 d2
  refine ⟨h1, h2, fun a => ?_⟩
  have := d2 a
  rw [transpose_apply, transpose_apply] at this
  change p.1⁻¹ a a * p.2⁻¹ a a = 1
  rw [d1, this, ← mul_inv, h.2.2, inv_one]

/-- **The image of the pairs under `(g, h) ↦ g h⁻¹` is the big cell.** -/
theorem isDualPair_image_eq :
    {m : Matrix (Fin N) (Fin N) ℂ | ∃ p, IsDualPair p ∧ p.1 * p.2⁻¹ = m} =
      {m | ∃ b c, IsUpperBy 0 b ∧ IsUpperBy 0 cᵀ ∧ IsUnit b.det ∧ IsUnit c.det ∧ m = b * c} := by
  ext m
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2⁻¹, hp.1, hp.inv.2.1, hp.isUnit_det.1,
      Matrix.isUnit_nonsing_inv_det _ hp.isUnit_det.2, rfl⟩
  · rintro ⟨b, c, hb, hc, hbu, hcu, rfl⟩
    have hb0 : ∀ a, b a a ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hb.blockTriangular, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff] at hbu
      exact fun a => hbu a (Finset.mem_univ a)
    have hc0 : ∀ a, cᵀ a a ≠ 0 := by
      rw [← det_transpose, Matrix.det_of_isUpperTriangular hc.blockTriangular, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff] at hcu
      exact fun a => hcu a (Finset.mem_univ a)
    have hc0' : ∀ a, c a a ≠ 0 := hc0
    choose r hr using fun a => IsAlgClosed.exists_eq_mul_self (b a a * c a a)
    have hr0 : ∀ a, r a ≠ 0 := fun a h => mul_ne_zero (hb0 a) (hc0' a) (by rw [hr, h, mul_zero])
    obtain ⟨hcdet, hcinv, hcd⟩ := hc.exists_inverse hc0
    rw [← transpose_nonsing_inv] at hcinv hcd
    refine ⟨(b * diagonal (fun a => r a / b a a), c⁻¹ * diagonal (fun a => r a / b a a)),
      ⟨hb.mul (isUpperBy_diagonal _), ?_, fun a => ?_⟩, ?_⟩
    · rw [transpose_mul, diagonal_transpose]
      exact (isUpperBy_diagonal _).mul hcinv
    · have h2 := hcd a
      rw [transpose_apply, transpose_apply] at h2
      change (b * diagonal fun a => r a / b a a : Matrix _ _ ℂ) a a *
        (c⁻¹ * diagonal fun a => r a / b a a : Matrix _ _ ℂ) a a = 1
      rw [mul_diagonal, mul_diagonal, h2]
      have := hb0 a
      have := hc0' a
      field_simp
      linear_combination -(hr a)
    · have hd : IsUnit (diagonal fun a => r a / b a a).det := by
        rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
        exact fun a _ => div_ne_zero (hr0 a) (hb0 a)
      change b * diagonal _ * (c⁻¹ * diagonal _)⁻¹ = b * c
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hcu, ← mul_assoc, mul_assoc b,
        Matrix.mul_nonsing_inv _ hd, mul_one]

/-- **Two pairs have one image exactly when they differ by signs on the diagonal.** -/
theorem isDualPair_fibre {p q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (hp : IsDualPair p) (hq : IsDualPair q) :
    p.1 * p.2⁻¹ = q.1 * q.2⁻¹ ↔
      ∃ e : Fin N → ℂ, (∀ a, e a = 1 ∨ e a = -1) ∧
        q = (p.1 * diagonal e, p.2 * diagonal e) := by
  obtain ⟨hp1, hp2⟩ := hp.isUnit_det
  obtain ⟨hq1, hq2⟩ := hq.isUnit_det
  constructor
  · intro h
    set s : Matrix (Fin N) (Fin N) ℂ := p.1⁻¹ * q.1 with hs
    have hs' : s = p.2⁻¹ * q.2 := by
      rw [hs]
      calc p.1⁻¹ * q.1 = p.1⁻¹ * (q.1 * q.2⁻¹) * q.2 := by
            rw [mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ hq2, mul_one]
        _ = p.1⁻¹ * (p.1 * p.2⁻¹) * q.2 := by rw [h]
        _ = p.2⁻¹ * q.2 := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hp1, one_mul]
    have hu : IsUpperBy 0 s := hp.inv.1.mul hq.1
    have hl : IsUpperBy 0 sᵀ := by rw [hs', transpose_mul]; exact hq.2.1.mul hp.inv.2.1
    have hdiag : s = diagonal fun a => s a a := by
      ext a b
      rcases lt_trichotomy a b with hab | rfl | hab
      · rw [diagonal_apply_ne _ hab.ne]
        exact hl b a (by simpa using hab)
      · rw [diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hab.ne']
        exact hu a b (by simpa using hab)
    have hq1' : q.1 = p.1 * s := by
      rw [hs, ← mul_assoc, Matrix.mul_nonsing_inv _ hp1, one_mul]
    have hq2' : q.2 = p.2 * s := by
      rw [hs', ← mul_assoc, Matrix.mul_nonsing_inv _ hp2, one_mul]
    refine ⟨fun a => s a a, fun a => ?_, ?_⟩
    · have h3 := hq.2.2 a
      rw [hq1', hq2'] at h3
      rw [hp.1.diag_mul hu] at h3
      rw [show (p.2 * s) a a = p.2 a a * s a a by rw [hdiag, mul_diagonal, diagonal_apply_eq]] at h3
      exact mul_self_eq_one_iff.1 (by linear_combination h3 - (s a a * s a a) * hp.2.2 a)
    · rw [← hdiag, ← hq1', ← hq2']
  · rintro ⟨e, he, rfl⟩
    have hd : IsUnit (diagonal e).det := by
      rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro a _
      rcases he a with h | h <;> simp [h]
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc p.1, Matrix.mul_nonsing_inv _ hd, mul_one]

/-- A point of the big cell has a nonzero last diagonal entry. -/
theorem IsDualPair.image_last_ne_zero {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ}
    (h : IsDualPair p) {a : Fin N} (ha : a.val + 1 = N) : (p.1 * p.2⁻¹) a a ≠ 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by
    rw [h.1 a b (by have := Fin.val_ne_iff.2 hb; omega), zero_mul]) (by simp)]
  exact mul_ne_zero (h.diag_ne_zero a).1 (h.inv.diag_ne_zero a).2

end FurtherTheory.DualPoissonTypeA

end
