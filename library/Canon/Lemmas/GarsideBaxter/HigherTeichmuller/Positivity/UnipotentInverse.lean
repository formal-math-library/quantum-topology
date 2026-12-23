/-
The inverse of a totally positive unitriangular matrix, with alternating signs.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentMinors
import Mathlib.GroupTheory.Perm.Fin

/-!
# The inverse of a totally positive unitriangular matrix

If `u` is totally positive unitriangular and `s` is diagonal with alternating signs, so is
`s u⁻¹ s⁻¹`.  The minor of an inverse in the upper right corner is, up to a sign, the complementary
corner minor divided by the determinant; applied to principal intervals this gives all solid
minors of `u⁻¹`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.det_mul_cornerMinor_inverse`
* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_sign_conj_inv`
-/

open scoped MatrixGroups
open Matrix FockGoncharov
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- An iterated rotation adds the number of its steps. -/
theorem val_finRotate_pow {n : ℕ} (a : ℕ) (i : Fin n) :
    (((finRotate n) ^ a) i : ℕ) = (i + a) % n := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.2; omega⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, ← add_assoc]

/-- The sign of the rotation that moves `l` of `k + l` places to the front. -/
theorem sign_finRotate_pow (k l : ℕ) :
    ((Equiv.Perm.sign ((finRotate (k + l)) ^ l) : ℤ) : ℝ) = (-1) ^ (k * l) := by
  rcases Nat.eq_zero_or_pos (k + l) with h | h
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp
  obtain ⟨n, hn⟩ : ∃ n, k + l = n + 1 := ⟨k + l - 1, by omega⟩
  rw [map_pow, hn, sign_finRotate]
  push_cast
  rw [← pow_mul]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_mul]
  constructor
  · rintro (⟨a, ha⟩ | h)
    · by_cases hl : Even l
      · exact .inr hl
      · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.1 hl
        exact .inl ⟨a - b, by omega⟩
    · exact .inr h
  · rintro (⟨a, ha⟩ | h)
    · by_cases hl : Even l
      · exact .inr hl
      · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.1 hl
        exact .inl ⟨a + b, by omega⟩
    · exact .inr h

/-- **Corner minors of an inverse**: the determinant times the minor of the inverse on the first
`k` rows and the last `k` columns is, up to sign, the minor on the first `l` rows and the last `l`
columns, `k + l` being the size. -/
theorem det_mul_cornerMinor_inverse {k l : ℕ} {P Q : Matrix (Fin (k + l)) (Fin (k + l)) ℝ}
    (hPQ : P * Q = 1) :
    P.det * windowMinor Q (window k 0 (by omega)) l (by omega) =
      (-1) ^ (k * l) * windowMinor P (window l 0 (by omega)) k le_rfl := by
  set σ := (finRotate (k + l)) ^ l
  set M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ :=
    Matrix.of fun i j => if (j : ℕ) < k then Q i (σ j) else (1 : Matrix _ _ ℝ) i j with hM
  have hσ₁ : ∀ j : Fin k, σ (Fin.castAdd l j) = window k l (by omega) j := fun j => Fin.ext (by
    rw [val_finRotate_pow, Fin.val_castAdd, Nat.mod_eq_of_lt (by omega)]
    simp [window, add_comm])
  have hσ₂ : ∀ j : Fin l, σ (Fin.natAdd k j) = window l 0 (by omega) j := fun j => Fin.ext (by
    rw [val_finRotate_pow, Fin.val_natAdd, show k + (j : ℕ) + l = j + (k + l) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [window])
  have hw₁ : ∀ j : Fin k, Fin.castAdd l j = window k 0 (by omega) j :=
    fun j => Fin.ext (by simp [window])
  have hw₂ : ∀ j : Fin l, Fin.natAdd k j = window l k le_rfl j :=
    fun j => Fin.ext (by simp [window])
  have hMdet : M.det = windowMinor Q (window k 0 (by omega)) l (by omega) := by
    rw [← det_submatrix_equiv_self finSumFinEquiv M, ← mul_one (windowMinor Q _ _ _),
      ← det_one (n := Fin l) (R := ℝ), windowMinor,
      ← det_fromBlocks_zero₁₂ _ (Q.submatrix (Fin.natAdd k) (window k l (by omega)))]
    congr 1
    ext (i | i) (j | j)
    · simp [hM, hσ₁, ← hw₁]
    · simp [hM, Matrix.one_apply, Fin.ext_iff]
      omega
    · simp [hM, hσ₁]
    · simp [hM, Matrix.one_apply, Fin.ext_iff]
  have hprod : ∀ i j, (P.submatrix σ id * M) i j =
      if (j : ℕ) < k then (1 : Matrix _ _ ℝ) i j else P (σ i) j := by
    intro i j
    rw [Matrix.mul_apply]
    split_ifs with hj
    · simp only [hM, of_apply, if_pos hj, submatrix_apply, id_eq, ← Matrix.mul_apply, hPQ,
        Matrix.one_apply, σ.injective.eq_iff]
    · simp only [hM, of_apply, if_neg hj, submatrix_apply, id_eq, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hPM : (P.submatrix σ id * M).det = windowMinor P (window l 0 (by omega)) k le_rfl := by
    rw [← det_submatrix_equiv_self finSumFinEquiv, ← one_mul (windowMinor P _ _ _),
      ← det_one (n := Fin k) (R := ℝ), windowMinor,
      ← det_fromBlocks_zero₂₁ _ (P.submatrix (window k l (by omega)) (window l k le_rfl))]
    congr 1
    ext (i | i) (j | j)
    · simp [hprod, Matrix.one_apply, Fin.ext_iff]
    · simp [hprod, hσ₁, ← hw₂]
    · simp [hprod, Matrix.one_apply, Fin.ext_iff]
      omega
    · simp [hprod, hσ₂, ← hw₂]
  rw [det_mul, det_permute, sign_finRotate_pow, hMdet] at hPM
  rw [← hPM, ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

/-- A diagonal matrix with alternating signs. -/
theorem exists_alternating (m : ℕ) : ∃ s : GL (Fin m) ℝ,
    (s : Matrix (Fin m) (Fin m) ℝ).IsDiag ∧ ∀ i, s i i = (-1) ^ (i : ℕ) :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => (-1) ^ (i : ℕ)) (by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by norm_num)),
    isDiag_diagonal _, fun i => diagonal_apply_eq _ i⟩

/-- **The inverse with alternating signs** of a totally positive unitriangular matrix is totally
positive unitriangular. -/
theorem isTotallyPositiveUnipotent_sign_conj_inv {s u : GL (Fin m) ℝ}
    (hs : (s : Matrix (Fin m) (Fin m) ℝ).IsDiag) (hs' : ∀ i, s i i = (-1) ^ (i : ℕ))
    (hu : IsTotallyPositiveUnipotent u) : IsTotallyPositiveUnipotent (s * u⁻¹ * s⁻¹) := by
  set v := u⁻¹
  have hv : (v : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
    (smul_plusFlag_eq_self_iff v).1
      (inv_smul_eq_iff.2 ((smul_plusFlag_eq_self_iff u).2 hu.2.1).symm)
  have hv1 : ∀ i, v i i = 1 := fun i => by
    have h := mul_apply_self_of_isUpperTriangular hu.2.1 hv i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, hu.1, one_mul] at h
    exact h.symm
  have hXt : ((s * v * s⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
    fun i j hij => by rw [conj_apply_of_isDiag hs, hv hij, mul_zero, zero_div]
  refine ⟨fun i => ?_, isTotallyPositiveUpperTriangular_of_solid hXt ?_⟩
  · rw [conj_apply_of_isDiag hs, hv1, mul_one, div_self (apply_self_ne_zero_of_isDiag hs i)]
  intro k a b ha hb hab
  obtain ⟨l, rfl⟩ : ∃ l, b = a + l := ⟨b - a, by omega⟩
  set e := window (k + l) a (show a + (k + l) ≤ m by omega)
  set P := (u : Matrix (Fin m) (Fin m) ℝ).submatrix e e with hP
  set Q := (v : Matrix (Fin m) (Fin m) ℝ).submatrix e e with hQ
  have he : StrictMono e := strictMono_window _
  have hPQ : P * Q = 1 := by
    ext i j
    have h := congrFun₂ u.mul_inv (e i) (e j)
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.one_apply, he.injective.eq_iff] at h ⊢
    rw [← h]
    refine Fintype.sum_of_injective e he.injective _ _ (fun t ht => ?_) fun t => rfl
    by_cases h1 : (t : ℕ) < e i
    · exact mul_eq_zero_of_left (hu.2.1 h1) _
    by_cases h2 : (e j : ℕ) < t
    · exact mul_eq_zero_of_right _ (hv h2)
    refine absurd ⟨⟨(t : ℕ) - a, ?_⟩, Fin.ext ?_⟩ ht <;> simp [e, window] at h1 h2 ⊢ <;> omega
  have hPdet : P.det = 1 := by
    have hPt : P.IsUpperTriangular := fun i j hij => hu.2.1 (he hij)
    rw [det_of_isUpperTriangular hPt]
    exact Finset.prod_eq_one fun i _ => hu.1 _
  have hcorner := det_mul_cornerMinor_inverse hPQ
  rw [hPdet, one_mul] at hcorner
  have hQm : windowMinor Q (window k 0 (by omega)) l (by omega) =
      windowMinor (v : Matrix (Fin m) (Fin m) ℝ) (window k a ha) (a + l) hb := by
    rw [windowMinor, windowMinor, hQ, submatrix_submatrix]
    congr 2 <;> exact funext fun i => Fin.ext (by simp [e, window, add_assoc])
  have hPm : 0 < windowMinor P (window l 0 (by omega)) k le_rfl := by
    rw [windowMinor, hP, submatrix_submatrix]
    refine minor_pos hu.2 (he.comp (strictMono_window _)) (he.comp (strictMono_window _))
      fun i => he.monotone (Fin.le_def.2 (by simp [window]))
  have hX : windowMinor ((s * v * s⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
      (window k a ha) (a + l) hb =
        (-1) ^ (k * l) * windowMinor (v : Matrix (Fin m) (Fin m) ℝ) (window k a ha) (a + l) hb := by
    rw [windowMinor, show ((s * v * s⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
        (window k a ha) (window k (a + l) hb) = Matrix.of fun (i j : Fin k) =>
          (-1 : ℝ) ^ (a + (i : ℕ)) * ((-1) ^ (a + l + (j : ℕ)) *
            v (window k a ha i) (window k (a + l) hb j)) from ?_]
    · rw [show (Matrix.of fun i j : Fin k => (-1 : ℝ) ^ (a + (i : ℕ)) * ((-1) ^ (a + l + (j : ℕ)) *
          v (window k a ha i) (window k (a + l) hb j))) =
          diagonal (fun i : Fin k => (-1 : ℝ) ^ (a + (i : ℕ))) *
            (v : Matrix (Fin m) (Fin m) ℝ).submatrix (window k a ha) (window k (a + l) hb) *
              diagonal (fun j : Fin k => (-1 : ℝ) ^ (a + l + (j : ℕ))) from ?_,
        det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib,
        windowMinor]
      · congr 1
        rw [Finset.prod_congr rfl fun (i : Fin k) _ => show
          (-1 : ℝ) ^ (a + (i : ℕ)) * (-1) ^ (a + l + (i : ℕ)) = (-1) ^ l by
            rw [← pow_add, show a + (i : ℕ) + (a + l + i) = 2 * (a + i) + l by omega, pow_add,
              pow_mul]
            simp,
          Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm l k]
      · ext i j
        rw [mul_diagonal, diagonal_mul, of_apply, submatrix_apply]
        ring
    ext i j
    rw [submatrix_apply, of_apply, conj_apply_of_isDiag hs, hs', hs', mul_div_assoc, div_eq_mul_inv,
      ← inv_pow, inv_neg_one, mul_comm (v _ _)]
    rfl
  rw [hX, ← hQm, hcorner, ← mul_assoc, ← mul_pow]
  simpa using hPm

end GarsideBaxter.HigherTeichmuller
