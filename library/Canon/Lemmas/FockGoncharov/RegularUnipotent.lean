/-
Unipotent matrices with one Jordan block, and the matrices that conjugate them to their squares.
-/
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.NoncommRing

/-!
# Regular unipotent matrices

A unipotent matrix `U` of size `n + 1` has one Jordan block when `(U - 1)^n ≠ 0`, that is, when its
minimal polynomial is `(X - 1)^(n + 1)`.  Any two such matrices are conjugate, also together with
matrices that conjugate them to their squares.

## Main statements

* `FockGoncharov.PrincipalChoice.exists_conj`: nilpotent matrices with one Jordan block are
  conjugate.
* `FockGoncharov.PrincipalChoice.exists_conj_pair`: a unipotent matrix with one Jordan block and a
  matrix that conjugates it to its square are determined up to conjugation and a scalar.
* `FockGoncharov.PrincipalChoice.minpoly_eq_iff`: the minimal polynomial.
-/

open scoped MatrixGroups Polynomial
open Matrix

noncomputable section

namespace FockGoncharov.PrincipalChoice

variable {n : ℕ}

/-- The vectors `T^k v`, as the columns of a matrix. -/
def krylov (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i k => (T ^ (k : ℕ) *ᵥ v) i

theorem krylov_mulVec_single (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : krylov T v *ᵥ Pi.single k 1 = T ^ (k : ℕ) *ᵥ v := by
  rw [mulVec_single_one]
  rfl

variable {T T' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {v v' : Fin (n + 1) → ℝ}

/-- If `T` is nilpotent with one Jordan block and `v` is not in the image of `T`, the vectors
`T^k v` are linearly independent. -/
theorem isUnit_krylov (hT : T ^ (n + 1) = 0) (hv : T ^ n *ᵥ v ≠ 0) : IsUnit (krylov T v) := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (krylov T v).mulVecLin).2
    fun a ha => ?_)
  have h (m : ℕ) : ∑ k, a k • (T ^ (m + k) *ᵥ v) = 0 := by
    have e : T ^ m *ᵥ (krylov T v *ᵥ a) = 0 := by
      rw [← mulVecLin_apply (krylov T v), ha, mulVec_zero]
    rw [← e]
    conv_rhs => rw [pi_eq_sum_univ' a]
    simp only [mulVec_sum, mulVec_smul, krylov_mulVec_single, mulVec_mulVec, pow_add]
  funext k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have hk := h (n - k)
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ k) h),
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 k.2), smul_eq_zero_iff_left hv] at hk
    · exact hk
    · obtain hj | hj := lt_or_gt_of_ne hj
      · rw [ih j hj, Pi.zero_apply, zero_smul]
      · rw [show n - (k : ℕ) + j = (n + 1) + (j - k - 1) by have := Fin.lt_def.1 hj; omega, pow_add,
          hT, zero_mul, zero_mulVec, smul_zero]

/-- Two matrices that agree on the vectors `T^k v` are equal. -/
theorem eq_of_mulVec_pow (hT : T ^ (n + 1) = 0) (hv : T ^ n *ᵥ v ≠ 0)
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : ∀ k : ℕ, A *ᵥ (T ^ k *ᵥ v) = B *ᵥ (T ^ k *ᵥ v)) : A = B := by
  refine (isUnit_krylov hT hv).mul_left_injective (Matrix.ext_of_mulVec_single fun k => ?_)
  simp only [← mulVec_mulVec, krylov_mulVec_single, h]

/-- **Nilpotent matrices with one Jordan block are conjugate**, by a matrix that takes a given
vector off the image to another one. -/
theorem exists_conj (hT : T ^ (n + 1) = 0) (hv : T ^ n *ᵥ v ≠ 0) (hT' : T' ^ (n + 1) = 0)
    (hv' : T' ^ n *ᵥ v' ≠ 0) :
    ∃ A : GL (Fin (n + 1)) ℝ, A.val * T = T' * A.val ∧ A.val *ᵥ v = v' := by
  obtain ⟨K, hK⟩ := isUnit_krylov hT hv
  obtain ⟨K', hK'⟩ := isUnit_krylov hT' hv'
  have key (k : ℕ) : (K' * K⁻¹).val *ᵥ (T ^ k *ᵥ v) = T' ^ k *ᵥ v' := by
    obtain hk | hk := lt_or_ge k (n + 1)
    · rw [← krylov_mulVec_single T v ⟨k, hk⟩, ← krylov_mulVec_single T' v' ⟨k, hk⟩, ← hK, ← hK',
        mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
    · rw [pow_eq_zero_of_le hk hT, pow_eq_zero_of_le hk hT', zero_mulVec, zero_mulVec, mulVec_zero]
  refine ⟨K' * K⁻¹, eq_of_mulVec_pow hT hv fun k => ?_, by simpa using key 0⟩
  have h := key (k + 1)
  rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, ← key k] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h]

/-- The nilpotent matrix with one Jordan block, below the diagonal. -/
def shift (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem shift_mulVec_zero (x : Fin (n + 1) → ℝ) : (shift n *ᵥ x) 0 = 0 := by
  simp [mulVec, dotProduct, shift]

theorem shift_mulVec_succ (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (shift n *ᵥ x) i.succ = x i.castSucc := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i.castSucc]
  · simp [shift]
  · intro l _ hl
    have : (i : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
    simp [shift, this]
  · simp

theorem pow_shift_mulVec (k : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (shift n ^ k *ᵥ x) i = if h : k ≤ i then x ⟨i - k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rw [shift_mulVec_zero, dif_neg (by simp)]
    · rw [shift_mulVec_succ, ih]
      simp [Nat.add_sub_add_right]

theorem shift_pow_succ (n : ℕ) : shift n ^ (n + 1) = 0 :=
  Matrix.ext_of_mulVec_single fun j => funext fun i => by
    rw [pow_shift_mulVec, dif_neg (by omega), zero_mulVec, Pi.zero_apply]

theorem shift_pow_mulVec (x : Fin (n + 1) → ℝ) :
    shift n ^ n *ᵥ x = x 0 • Pi.single (Fin.last n) 1 := by
  funext i
  rw [pow_shift_mulVec, Pi.smul_apply, Pi.single_apply]
  obtain rfl | hi := eq_or_ne i (Fin.last n)
  · simp
  · have : ¬ n ≤ i := fun h => hi (Fin.ext (le_antisymm (Fin.le_last i) h))
    simp [hi, this]

theorem eq_smul_of_shift_mulVec {x : Fin (n + 1) → ℝ} (hx : shift n *ᵥ x = 0) :
    x = x (Fin.last n) • Pi.single (Fin.last n) 1 := by
  funext i
  rw [Pi.smul_apply, Pi.single_apply]
  obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · rw [← shift_mulVec_succ x j, hx]
    simp [(Fin.castSucc_lt_last j).ne]
  · simp

/-- On vectors killed by `T ^ (k + 1)` the power `(T (2 + T)) ^ k` is `2 ^ k T ^ k`. -/
theorem pow_mul_two_add_mulVec {k : ℕ} (hv : T ^ (k + 1) *ᵥ v = 0) :
    (T * (2 + T)) ^ k *ᵥ v = (2 ^ k : ℝ) • T ^ k *ᵥ v := by
  have hc : Commute T (2 + T) := (Commute.ofNat_right T 2).add_right (.refl T)
  have h (m : ℕ) : (2 + T) ^ m *ᵥ (T ^ k *ᵥ v) = (2 ^ m : ℝ) • T ^ k *ᵥ v := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (T ^ k *ᵥ v) =
          (2 : ℝ) • (T ^ k *ᵥ v) := by
        rw [ofNat_mulVec]
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, add_mulVec, e, mulVec_mulVec, ← pow_succ',
        hv, add_zero, smul_smul, pow_succ]
  rw [hc.mul_pow, (hc.pow_pow k k).eq, ← mulVec_mulVec, h]

/-- An invertible matrix that conjugates `1 + N` to its square, `N` the nilpotent matrix with one
Jordan block, has an eigenvector off the image of `N`. -/
theorem exists_eigenvector {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hH : IsUnit H)
    (h : H * shift n = shift n * (2 + shift n) * H) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v, H *ᵥ v = c • v ∧ shift n ^ n *ᵥ v ≠ 0 := by
  have hrow (j : Fin n) : H 0 j.succ = 0 := by
    have e := shift_mulVec_zero ((2 + shift n) *ᵥ (H *ᵥ Pi.single j.castSucc 1))
    rw [mulVec_mulVec, mulVec_mulVec, ← h, ← mulVec_mulVec] at e
    have e' : shift n *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
      funext i
      obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · rw [shift_mulVec_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
      · rw [shift_mulVec_succ, Pi.single_apply, Pi.single_apply]
        simp
    rwa [e', mulVec_single_one] at e
  have h0 (x : Fin (n + 1) → ℝ) : (H *ᵥ x) 0 = H 0 0 * x 0 := by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    simp [hrow]
  have hc : H 0 0 ≠ 0 := fun hc => by
    obtain ⟨x, hx⟩ := (mulVec_surjective_iff_isUnit.2 hH) (Pi.single 0 1)
    have e := h0 x
    rw [hx, hc, zero_mul, Pi.single_eq_same] at e
    exact one_ne_zero e
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.2
    (det_eq_zero_of_row_eq_zero (A := H - H 0 0 • 1) 0 fun j => by
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · simp
      · simp [hrow, one_apply_ne (Fin.succ_ne_zero j).symm])
  replace e : H *ᵥ v = H 0 0 • v := by
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e
  refine ⟨H 0 0, hc, v, e, fun hn => ?_⟩
  have hpow (k : ℕ) : H * shift n ^ k = (shift n * (2 + shift n)) ^ k * H :=
    (show SemiconjBy H (shift n) (shift n * (2 + shift n)) from h).pow_right k
  classical
  have hex : ∃ k, shift n ^ k *ᵥ v = 0 := ⟨n, hn⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hv (by simpa [h] using Nat.find_spec hex)
  have hm1 : shift n ^ (m + 1) *ᵥ v = 0 := hm ▸ Nat.find_spec hex
  have hm0 : shift n ^ m *ᵥ v ≠ 0 := Nat.find_min hex (hm ▸ m.lt_succ_self)
  have hmn : m + 1 ≤ n := hm ▸ Nat.find_min' hex hn
  have e1 : H *ᵥ (shift n ^ m *ᵥ v) = (H 0 0 * 2 ^ m) • (shift n ^ m *ᵥ v) := by
    rw [mulVec_mulVec, hpow, ← mulVec_mulVec, e, mulVec_smul, pow_mul_two_add_mulVec hm1, smul_smul]
  have e2 : H *ᵥ Pi.single (Fin.last n) 1 = (H 0 0 * 2 ^ n) • Pi.single (Fin.last n) 1 := by
    have e3 := shift_pow_mulVec (Pi.single 0 1 : Fin (n + 1) → ℝ)
    rw [Pi.single_eq_same, one_smul] at e3
    rw [← e3, mulVec_mulVec, hpow, ← mulVec_mulVec, pow_mul_two_add_mulVec, shift_pow_mulVec, h0,
      Pi.single_eq_same, mul_one, smul_smul, mul_comm, e3]
    rw [shift_pow_succ, zero_mulVec]
  rw [pow_succ', ← mulVec_mulVec] at hm1
  rw [eq_smul_of_shift_mulVec hm1] at e1 hm0
  rw [mulVec_smul, e2, smul_comm] at e1
  have e3 := mul_left_cancel₀ hc (smul_left_injective ℝ hm0 e1)
  exact (Nat.lt_of_succ_le hmn).ne' (pow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) e3)

/-- Powers of a strictly upper triangular matrix. -/
theorem pow_apply_of_strict {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, j ≤ i → A i j = 0) (hA' : ∀ i : Fin n, A i.castSucc i.succ ≠ 0) (k : ℕ)
    (i j : Fin (n + 1)) :
    ((j : ℕ) < i + k → (A ^ k) i j = 0) ∧ ((j : ℕ) = i + k → (A ^ k) i j ≠ 0) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, add_zero]
    exact ⟨fun h => one_apply_ne (Fin.ne_of_gt h), fun h => by
      rw [Fin.ext h, one_apply_eq]
      exact one_ne_zero⟩
  | succ k ih =>
    rw [pow_succ', mul_apply]
    constructor
    · refine fun h => Finset.sum_eq_zero fun l _ => ?_
      obtain hl | hl := le_or_gt l i
      · rw [hA i l hl, zero_mul]
      · rw [(ih l).1 (by have := Fin.lt_def.1 hl; omega), mul_zero]
    · intro h
      obtain ⟨i, rfl⟩ : ∃ i' : Fin n, i = i'.castSucc := ⟨⟨i, by omega⟩, rfl⟩
      rw [Finset.sum_eq_single i.succ]
      · exact mul_ne_zero (hA' i) ((ih _).2 (by simp at h ⊢; omega))
      · intro l _ hl
        obtain hl' | hl' := le_or_gt l i.castSucc
        · rw [hA _ l hl', zero_mul]
        · rw [(ih l).1 (by
            have := Fin.lt_def.1 hl'
            have h' : (l : ℕ) ≠ i + 1 := fun e => hl (Fin.ext e)
            simp at h this
            omega), mul_zero]
      · simp

/-- Two matrices that intertwine a nilpotent matrix with one Jordan block with the same matrix, and
take one vector off its image to proportional vectors, are proportional. -/
theorem eq_smul_of_semiconjBy {Q K D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : ℝ}
    (hT : T ^ (n + 1) = 0) (hv : T ^ n *ᵥ v ≠ 0) (hK : SemiconjBy K T Q) (hD : SemiconjBy D T Q)
    (h : K *ᵥ v = c • D *ᵥ v) : K = c • D := by
  refine eq_of_mulVec_pow hT hv fun k => ?_
  rw [mulVec_mulVec, (hK.pow_right k).eq, ← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec,
    ← (hD.pow_right k).eq, ← mulVec_mulVec, smul_mulVec]

/-- An invertible matrix that conjugates a unipotent matrix `U` with one Jordan block to its square
has an eigenvector off the image of `U - 1`. -/
theorem exists_eigenvector_of_semiconjBy {U H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hU : (U - 1) ^ (n + 1) = 0) (h0 : (U - 1) ^ n ≠ 0) (hH : IsUnit H)
    (h : SemiconjBy H U (U ^ 2)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ v, H *ᵥ v = c • v ∧ (U - 1) ^ n *ᵥ v ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, (U - 1) ^ n *ᵥ w ≠ 0 := by
    by_contra! hw
    exact h0 (Matrix.ext_of_mulVec_single fun i => by rw [hw, zero_mulVec])
  have hs : shift n ^ n *ᵥ Pi.single 0 1 ≠ 0 := by
    rw [shift_pow_mulVec, Pi.single_eq_same, one_smul]
    exact Pi.single_ne_zero_iff.2 one_ne_zero
  obtain ⟨A, hA, -⟩ := exists_conj hU hw (shift_pow_succ n) hs
  have hA : SemiconjBy A.val (U - 1) (shift n) := hA
  have hA' : SemiconjBy A⁻¹.val (shift n) (U - 1) := hA.units_inv_symm_left
  have h2 : SemiconjBy A.val ((U - 1) * (2 + (U - 1))) (shift n * (2 + shift n)) :=
    hA.mul_right (.add_right (Nat.cast_commute 2 A.val).symm hA)
  have h3 : SemiconjBy H (U - 1) ((U - 1) * (2 + (U - 1))) := by
    rw [show (U - 1) * (2 + (U - 1)) = U ^ 2 - 1 by noncomm_ring]
    exact h.sub_right (.one_right H)
  obtain ⟨c, hc, v, hv, hv'⟩ := exists_eigenvector (H := A.val * H * A⁻¹.val)
    ((A.isUnit.mul hH).mul A⁻¹.isUnit) ((h2.mul_left h3).mul_left hA').eq
  refine ⟨c, hc, A⁻¹.val *ᵥ v, ?_, fun h => hv' ?_⟩
  · have e := congrArg (A⁻¹.val *ᵥ ·) hv
    simpa only [mulVec_mulVec, ← mul_assoc, Units.inv_mul, one_mul, mulVec_smul] using e
  · rw [mulVec_mulVec, ← (hA'.pow_right n).eq, ← mulVec_mulVec] at h
    simpa using congrArg (A.val *ᵥ ·) h

/-- A unipotent matrix with one Jordan block, together with a matrix that conjugates it to its
square, is determined up to conjugation and a scalar. -/
theorem exists_conj_pair {U U' H H' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hU : (U - 1) ^ (n + 1) = 0) (h0 : (U - 1) ^ n ≠ 0) (hU' : (U' - 1) ^ (n + 1) = 0)
    (h0' : (U' - 1) ^ n ≠ 0) (hH : IsUnit H) (hH' : IsUnit H') (h : SemiconjBy H U (U ^ 2))
    (h' : SemiconjBy H' U' (U' ^ 2)) :
    ∃ (B : GL (Fin (n + 1)) ℝ) (c : ℝ), SemiconjBy B.val U U' ∧ SemiconjBy B.val H (c • H') := by
  obtain ⟨c, hc, v, hv, hn⟩ := exists_eigenvector_of_semiconjBy hU h0 hH h
  obtain ⟨c', hc', v', hv', hn'⟩ := exists_eigenvector_of_semiconjBy hU' h0' hH' h'
  obtain ⟨B, hB, hBv⟩ := exists_conj hU hn hU' hn'
  have hB : SemiconjBy B.val (U - 1) (U' - 1) := hB
  have hB1 : SemiconjBy B.val U U' := by simpa using hB.add_right (.one_right B.val)
  refine ⟨B, c / c', hB1, ?_⟩
  have e : B.val * H * B⁻¹.val = (c / c') • H' := by
    refine eq_smul_of_semiconjBy (Q := U' ^ 2 - 1) hU' hn'
      ((((hB1.pow_right 2).mul_left h).mul_left hB1.units_inv_symm_left).sub_right (.one_right _))
      (h'.sub_right (.one_right _)) ?_
    rw [hv', smul_smul, div_mul_cancel₀ _ hc', ← hBv, mulVec_mulVec, mul_assoc, Units.inv_mul,
      mul_one, ← mulVec_mulVec, hv, mulVec_smul]
  rw [SemiconjBy, ← e, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- Products of upper triangular unipotent matrices: the entries next to the diagonal add up. -/
theorem mul_apply_of_unipotent {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, j ≤ i → A i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
    (hB : ∀ i j, j ≤ i → B i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j) :
    (A * B) 0 0 = 1 ∧ ∀ i : Fin n, (A * B) i.castSucc i.succ =
      A i.castSucc i.succ + B i.castSucc i.succ := by
  refine ⟨?_, fun i => ?_⟩
  · rw [mul_apply, Finset.sum_eq_single 0 (fun l _ hl => ?_) (by simp), hA 0 0 le_rfl,
      hB 0 0 le_rfl, one_apply_eq, mul_one]
    rw [hB l 0 (Fin.zero_le l), one_apply_ne hl, mul_zero]
  · rw [mul_apply, Finset.sum_eq_add i.succ i.castSucc (Fin.castSucc_lt_succ).ne' (fun l _ hl => ?_)
      (by simp) (by simp), hB i.succ i.succ le_rfl, hA i.castSucc i.castSucc le_rfl, one_apply_eq,
      one_apply_eq, mul_one, one_mul]
    obtain h | h := lt_or_gt_of_ne hl.2
    · rw [hA _ l h.le, one_apply_ne h.ne', zero_mul]
    · have h' : i.succ < l := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) hl.1.symm
      rw [hB l _ h'.le, one_apply_ne h'.ne', mul_zero]

/-- A matrix of size `n + 1` has minimal polynomial `(X - 1)^(n + 1)` when it is unipotent with one
Jordan block. -/
theorem minpoly_eq_iff {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    minpoly ℝ U = (Polynomial.X - 1) ^ (n + 1) ↔ (U - 1) ^ (n + 1) = 0 ∧ (U - 1) ^ n ≠ 0 := by
  have ha (k : ℕ) : Polynomial.aeval U ((Polynomial.X - 1 : ℝ[X]) ^ k) = (U - 1) ^ k := by simp
  have hm : (Polynomial.X - 1 : ℝ[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℝ)
  have hp : Prime (Polynomial.X - 1 : ℝ[X]) := by simpa using Polynomial.prime_X_sub_C (1 : ℝ)
  constructor
  · intro h
    refine ⟨by rw [← ha, ← h, minpoly.aeval], fun h0 => ?_⟩
    have h1 : minpoly ℝ U ∣ (Polynomial.X - 1) ^ n := minpoly.dvd ℝ U (by rw [ha, h0])
    rw [h] at h1
    exact absurd ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).1 h1) (by omega)
  · rintro ⟨h1, h0⟩
    obtain ⟨k, hk, h⟩ := (dvd_prime_pow hp (n + 1)).1 (minpoly.dvd ℝ U (by rw [ha, h1]))
    have h := Polynomial.eq_of_monic_of_associated (minpoly.monic (.of_finite ℝ U)) (hm.pow k) h
    have h2 : (U - 1) ^ k = 0 := by rw [← ha, ← h, minpoly.aeval]
    obtain rfl : k = n + 1 := le_antisymm hk (by
      by_contra! h3
      exact h0 (pow_eq_zero_of_le (Nat.lt_succ_iff.1 h3) h2))
    exact h

/-- Conjugate matrices of which one is unipotent with one Jordan block. -/
theorem unipotent_of_conj {U U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (X : GL (Fin (n + 1)) ℝ)
    (hX : SemiconjBy X.val U U') (h : (U - 1) ^ (n + 1) = 0 ∧ (U - 1) ^ n ≠ 0) :
    (U' - 1) ^ (n + 1) = 0 ∧ (U' - 1) ^ n ≠ 0 := by
  have hk (k : ℕ) := ((hX.sub_right (.one_right X.val)).pow_right k).eq
  refine ⟨?_, fun h0 => h.2 ?_⟩
  · have e := hk (n + 1)
    rw [h.1, mul_zero] at e
    exact (X.isUnit.mul_left_eq_zero).1 e.symm
  · have e := hk n
    rw [h0, zero_mul] at e
    exact (X.isUnit.mul_right_eq_zero).1 e

end FockGoncharov.PrincipalChoice
