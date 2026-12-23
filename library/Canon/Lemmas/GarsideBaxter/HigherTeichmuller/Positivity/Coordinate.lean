/-
The unitriangular coordinate of the image of the opposite flag.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentInverse

/-!
# The coordinate of `A E⁻`

If the minors of `A` on the last columns have, for each size, the sign of the one on the last
rows, then `A E⁻ = v E⁻` for a totally positive unitriangular `v`.  In particular, with `w` the
reversal of the basis, `w q E⁻` has such a coordinate for `q` totally positive, and the coordinates
of `w (q u) E⁻` and of `w q E⁻` differ by a totally positive factor.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_smul_minusFlag_eq`
* `GarsideBaxter.HigherTeichmuller.exists_coordinate_rev`
* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_coordinate_step`
-/

open scoped MatrixGroups
open Matrix FockGoncharov
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- A minor of a product is a product of minors if only the indices in the image of `s` occur. -/
theorem det_submatrix_mul_eq {R : Type*} [CommRing R] {p q n : Type*} [Fintype n] {k : ℕ}
    (A : Matrix p n R) (B : Matrix n q R) (r : Fin k → p) (c : Fin k → q) {s : Fin k → n}
    (hs : Function.Injective s)
    (h : ∀ t ∉ Set.range s, ∀ i j, A (r i) t * B t (c j) = 0) :
    ((A * B).submatrix r c).det = (A.submatrix r s).det * (B.submatrix s c).det := by
  rw [← det_mul]
  congr 1
  ext i j
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective s hs _ _ (fun t ht => h t ht i j) fun t => rfl).symm

/-- An index outside a final segment lies in front of it. -/
theorem lt_of_notMem_range_window {k t : ℕ} (ht : t + k = m) {i : Fin m}
    (hi : i ∉ Set.range (window k t ht.le)) : (i : ℕ) < t := by
  by_contra h
  exact hi ⟨⟨i - t, by omega⟩, Fin.ext (by simp [window]; omega)⟩

/-- An increasing sequence of indices stays behind its positions. -/
theorem val_le_val_apply {k : ℕ} {r : Fin k → Fin m} (hr : StrictMono r) (i : Fin k) :
    (i : ℕ) ≤ r i := by
  obtain ⟨a, ha⟩ := i
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    have h := hr (show (⟨a, by omega⟩ : Fin k) < ⟨a + 1, ha⟩ by simp [Fin.lt_def])
    rw [Fin.lt_def] at h
    have := ih (by omega)
    dsimp at this h ⊢
    omega

/-- The final segment is the last increasing sequence of indices. -/
theorem apply_le_window_final {k t : ℕ} {r : Fin k → Fin m} (hr : StrictMono r) (ht : t + k = m)
    (i : Fin k) : r i ≤ window k t ht.le i := by
  have h : StrictMono (Fin.rev ∘ r ∘ Fin.rev) :=
    fun a b hab => by simpa using hr (Fin.rev_lt_rev.2 hab)
  have h' := val_le_val_apply h i.rev
  simp only [Function.comp_apply, Fin.rev_rev, Fin.val_rev] at h'
  rw [Fin.le_def]
  simp only [window]
  omega

/-- Elimination above the diagonal: a row combination with later rows that has zeros behind the
diagonal place. -/
theorem exists_eliminating_row {A : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ (k t : ℕ) (ht : t + k = m), windowMinor A (window k t ht.le) t ht.le ≠ 0) (i : Fin m) :
    ∃ z : Fin m → ℝ, z i = 1 ∧ (∀ j < i, z j = 0) ∧ ∀ c, i < c → (z ᵥ* A) c = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) + 1 + k = m := ⟨m - (i + 1), by omega⟩
  set W := window k ((i : ℕ) + 1) hk.le
  set B := A.submatrix W W
  have hB : IsUnit B.det := isUnit_iff_ne_zero.2 (h k _ hk)
  set x : Fin k → ℝ := -((fun c => A i (W c)) ᵥ* B⁻¹)
  refine ⟨Pi.single i 1 + Function.extend W x 0, ?_, fun j hj => ?_, fun c hc => ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_same, Function.extend_apply' _ _ _ ?_, Pi.zero_apply, add_zero]
    rintro ⟨a, ha⟩
    simp [W, window, Fin.ext_iff] at ha
    omega
  · rw [Pi.add_apply, Pi.single_eq_of_ne hj.ne, Function.extend_apply' _ _ _ ?_, Pi.zero_apply,
      add_zero]
    rintro ⟨a, ha⟩
    rw [Fin.lt_def] at hj
    simp [W, window, Fin.ext_iff] at ha
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, W q = c := ⟨⟨c - (i + 1), by rw [Fin.lt_def] at hc; omega⟩,
      Fin.ext (by simp [W, window]; rw [Fin.lt_def] at hc; omega)⟩
    have hW : Function.Injective W := (strictMono_window hk.le).injective
    rw [add_vecMul, Pi.add_apply, single_one_vecMul]
    have e : (Function.extend W x 0 ᵥ* A) (W q) = (x ᵥ* B) q := by
      simp only [vecMul, dotProduct]
      refine (Fintype.sum_of_injective W hW _ _ (fun t ht => ?_) fun t => ?_).symm
      · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ht ⟨a, ha⟩, Pi.zero_apply, zero_mul]
      · rw [hW.extend_apply]
        rfl
    rw [e, show x ᵥ* B = -fun c => A i (W c) by
      rw [neg_vecMul, vecMul_vecMul, nonsing_inv_mul _ hB, vecMul_one]]
    simp [Matrix.row]

/-- An upper unitriangular matrix carries `A` to a lower triangular one if the final principal
minors of `A` do not vanish. -/
theorem exists_upper_smul_minusFlag (A : GL (Fin m) ℝ)
    (h : ∀ (k t : ℕ) (ht : t + k = m),
      windowMinor (A : Matrix (Fin m) (Fin m) ℝ) (window k t ht.le) t ht.le ≠ 0) :
    ∃ v : GL (Fin m) ℝ, (v : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧ (∀ i, v i i = 1) ∧
      A • minusFlag m = v • minusFlag m := by
  choose z hz1 hz0 hzA using exists_eliminating_row h
  have hyt : (Matrix.of z).IsUpperTriangular := fun i j hij => hz0 i j hij
  set y : GL (Fin m) ℝ := GeneralLinearGroup.mkOfDetNeZero (Matrix.of z) (by
    rw [det_of_isUpperTriangular hyt]
    simp [hz1])
  have hy : (y : Matrix (Fin m) (Fin m) ℝ) = Matrix.of z := rfl
  have hv : ((y⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
    (smul_plusFlag_eq_self_iff y⁻¹).1
      (inv_smul_eq_iff.2 ((smul_plusFlag_eq_self_iff y).2 (hy ▸ hyt)).symm)
  refine ⟨y⁻¹, hv, fun i => ?_, ?_⟩
  · have h1 := mul_apply_self_of_isUpperTriangular (hy ▸ hyt) hv i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, hy, of_apply, hz1,
      one_mul] at h1
    exact h1.symm
  · rw [eq_inv_smul_iff, smul_smul, smul_minusFlag_eq_self_iff]
    intro i j hij
    exact hzA i j hij

/-- The minor on the last rows and columns of a product with a unitriangular left factor. -/
theorem det_final_rows_mul {v : GL (Fin m) ℝ}
    (hv : (v : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular)
    (hv1 : ∀ i, v i i = 1) (B : Matrix (Fin m) (Fin m) ℝ) {k t : ℕ} (ht : t + k = m)
    (c : Fin k → Fin m) :
    (((v : Matrix (Fin m) (Fin m) ℝ) * B).submatrix (window k t ht.le) c).det =
      (B.submatrix (window k t ht.le) c).det := by
  have hW : StrictMono (window k t ht.le) := strictMono_window _
  rw [det_submatrix_mul_eq _ _ _ _ hW.injective fun i hi a b => mul_eq_zero_of_left (hv ?_) _]
  · have hsub : ((v : Matrix (Fin m) (Fin m) ℝ).submatrix (window k t ht.le)
        (window k t ht.le)).IsUpperTriangular := fun a b hab => hv (hW hab)
    rw [det_of_isUpperTriangular hsub]
    simp [hv1]
  · have := lt_of_notMem_range_window ht hi
    show i < window k t ht.le a
    rw [Fin.lt_def]
    simp only [window]
    omega

/-- **The coordinate is totally positive.**  If all minors of `A` on the last `k` columns have the
sign of the one on the last `k` rows, then `A E⁻` is `v E⁻` with `v` totally positive. -/
theorem exists_smul_minusFlag_eq (A : GL (Fin m) ℝ)
    (h : ∀ (k t : ℕ) (ht : t + k = m) (r : Fin k → Fin m), StrictMono r →
      0 < windowMinor (A : Matrix (Fin m) (Fin m) ℝ) r t ht.le *
        windowMinor (A : Matrix (Fin m) (Fin m) ℝ) (window k t ht.le) t ht.le) :
    ∃ v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent v ∧ A • minusFlag m = v • minusFlag m := by
  obtain ⟨v, hv, hv1, hA⟩ := exists_upper_smul_minusFlag A fun k t ht h0 => by
    have := h k t ht _ (strictMono_window ht.le)
    rw [h0, mul_zero] at this
    exact this.false
  refine ⟨v, ⟨hv1, isTotallyPositiveUpperTriangular_of_final hv fun k t ht r hr => ?_⟩, hA⟩
  have hl := (smul_minusFlag_eq_self_iff (v⁻¹ * A)).1 (by rw [mul_smul, hA, inv_smul_smul])
  have key : ∀ r : Fin k → Fin m, windowMinor (A : Matrix (Fin m) (Fin m) ℝ) r t ht.le =
      windowMinor (v : Matrix (Fin m) (Fin m) ℝ) r t ht.le *
        windowMinor ((v⁻¹ * A : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) (window k t ht.le) t
          ht.le := fun r => by
    conv_lhs => rw [← mul_inv_cancel_left v A]
    rw [windowMinor, Units.val_mul]
    refine det_submatrix_mul_eq _ _ _ _ (strictMono_window _).injective fun i hi a b =>
      mul_eq_zero_of_right _ (hl ?_)
    have := lt_of_notMem_range_window ht hi
    show i < window k t ht.le b
    rw [Fin.lt_def]
    simp only [window]
    omega
  have hW : windowMinor (v : Matrix (Fin m) (Fin m) ℝ) (window k t ht.le) t ht.le = 1 := by
    have hsub : ((v : Matrix (Fin m) (Fin m) ℝ).submatrix (window k t ht.le)
        (window k t ht.le)).IsUpperTriangular :=
      fun a b hab => hv (strictMono_window ht.le hab)
    rw [windowMinor, det_of_isUpperTriangular hsub]
    exact Finset.prod_eq_one fun i _ => hv1 _
  have hpos := h k t ht r hr
  rw [key, key, hW, one_mul, mul_assoc] at hpos
  exact pos_of_mul_pos_left hpos (mul_self_nonneg _)

/-- Reversing the order of the rows does not change the product of two minors with the same
columns. -/
theorem det_mul_det_comp_rev {k : ℕ} (M M' : Matrix (Fin k) (Fin k) ℝ) :
    (M.submatrix Fin.rev id).det * (M'.submatrix Fin.rev id).det = M.det * M'.det := by
  rw [show Fin.rev = ⇑(Fin.revPerm : Equiv.Perm (Fin k)) from rfl, det_permute, det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))) with h | h <;>
    simp [h]

/-- The flag `w q E⁻`, for the reversal `w`, has a totally positive coordinate for totally
positive `q`. -/
theorem exists_coordinate_rev {q : GL (Fin m) ℝ} (hq : IsTotallyPositiveUnipotent q) :
    ∃ v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent v ∧
      (revFrame * q) • minusFlag m = v • minusFlag m := by
  refine exists_smul_minusFlag_eq _ fun k t ht r hr => ?_
  have key : ∀ r : Fin k → Fin m,
      windowMinor ((revFrame * q : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) r t ht.le =
        (((q : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.rev ∘ r ∘ Fin.rev)
          (window k t ht.le)).submatrix Fin.rev id).det := fun r => by
    rw [windowMinor]
    congr 1
    ext i j
    simp only [submatrix_apply, id_eq, revFrame_mul_apply, Function.comp_apply, Fin.rev_rev]
  have hm : ∀ r : Fin k → Fin m, StrictMono r → StrictMono (Fin.rev ∘ r ∘ Fin.rev) :=
    fun r hr i j hij => by simpa using hr (Fin.rev_lt_rev.2 hij)
  have hpos : ∀ r : Fin k → Fin m, StrictMono r →
      0 < ((q : Matrix (Fin m) (Fin m) ℝ).submatrix r (window k t ht.le)).det :=
    fun r hr => minor_pos hq.2 hr (strictMono_window _) fun i =>
      apply_le_window_final hr ht i
  rw [key, key, det_mul_det_comp_rev]
  exact mul_pos (hpos _ (hm r hr)) (hpos _ (hm _ (strictMono_window _)))

/-- The coordinates of `w (q u) E⁻` and of `w q E⁻` differ by a totally positive factor. -/
theorem isTotallyPositiveUnipotent_coordinate_step {q u v v' : GL (Fin m) ℝ}
    (hq : IsTotallyPositiveUnipotent q) (hu : IsTotallyPositiveUnipotent u)
    (hv : IsTotallyPositiveUnipotent v) (hv' : IsTotallyPositiveUnipotent v')
    (hqv : (revFrame * q) • minusFlag m = v • minusFlag m)
    (hquv : (revFrame * (q * u)) • minusFlag m = v' • minusFlag m) :
    IsTotallyPositiveUnipotent (v'⁻¹ * v) := by
  obtain ⟨c, hc, huc⟩ := exists_coordinate_rev hu
  set w : GL (Fin m) ℝ := revFrame with hw
  -- `A` carries `E⁺, E⁻` to the two flags
  set A := w * q * w * c with hA
  have hAm : A • minusFlag m = v' • minusFlag m := by
    rw [← hquv, hA, mul_smul _ c, ← huc, ← mul_smul, ← mul_assoc, mul_assoc (w * q) w w,
      revFrame_mul_self, mul_one, mul_assoc]
  have hAp : A • plusFlag m = v • minusFlag m := by
    rw [← hqv, hA, mul_smul _ c, (smul_plusFlag_eq_self_iff c).2 hc.2.1, mul_smul _ w,
      ← minusFlag_eq_smul_plusFlag]
  set B := ((q : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev)ᵀ with hB
  have hBtp : B.IsTotallyPositiveUpperTriangular :=
    isTotallyPositiveUpperTriangular_of_minor_pos (fun i j hij => hq.2.1 (by simpa using hij))
      fun k r s hr hs hrs => by
        rw [det_submatrix_antiTranspose]
        exact minor_pos hq.2 (fun i j hij => by simpa using hs (Fin.rev_lt_rev.2 hij))
          (fun i j hij => by simpa using hr (Fin.rev_lt_rev.2 hij))
          fun i => by simpa using hrs i.rev
  have hAmat : (A : Matrix (Fin m) (Fin m) ℝ) = Bᵀ * c := by
    rw [hA, Units.val_mul]
    congr 1
    ext i j
    rw [mul_revFrame_apply, revFrame_mul_apply]
    rfl
  -- the minors of `A` on the last rows
  have hrows : ∀ (k t : ℕ) (ht : t + k = m) (s : Fin k → Fin m), StrictMono s →
      0 < ((A : Matrix (Fin m) (Fin m) ℝ).submatrix (window k t ht.le) s).det := by
    intro k t ht s hs
    rw [hAmat, det_submatrix_mul_eq_sum_orderEmbedding]
    have e : ∀ σ : Fin k → Fin m, (Bᵀ.submatrix (window k t ht.le) σ).det =
        (B.submatrix σ (window k t ht.le)).det := fun σ => by
      rw [← det_transpose]
      rfl
    refine Finset.sum_pos' (fun σ _ => mul_nonneg ?_ (minor_nonneg hc.2 σ.strictMono hs))
      ⟨OrderEmbedding.ofStrictMono _ (strictMono_window (show 0 + k ≤ m by omega)),
        Finset.mem_univ _, mul_pos ?_
          (minor_pos hc.2 (strictMono_window (show 0 + k ≤ m by omega)) hs fun i => ?_)⟩
    · rw [e]
      exact minor_nonneg hBtp σ.strictMono (strictMono_window _)
    · rw [e]
      exact minor_pos hBtp (strictMono_window (show 0 + k ≤ m by omega)) (strictMono_window _)
        fun i => Fin.le_def.2 (by simp [window])
    · have := val_le_val_apply hs i
      simpa [Fin.le_def, window] using this
  -- the lower triangular part
  set ℓ := v'⁻¹ * A with hℓ'
  have hℓ := (smul_minusFlag_eq_self_iff ℓ).1 (by rw [hℓ', mul_smul, hAm, inv_smul_smul])
  have hC : ((ℓ : Matrix (Fin m) (Fin m) ℝ)ᵀ).IsTotallyPositiveUpperTriangular :=
    isTotallyPositiveUpperTriangular_of_final (fun i j hij => hℓ hij) fun k t ht r hr => by
      have h := hrows k t ht r hr
      rw [← mul_inv_cancel_left v' A, Units.val_mul, det_final_rows_mul hv'.2.1 hv'.1 _ ht] at h
      rwa [windowMinor, ← det_transpose, transpose_submatrix, transpose_transpose]
  obtain ⟨y, hy, hyℓ⟩ : ∃ y, IsTotallyPositiveUnipotent y ∧
      (ℓ * w) • minusFlag m = y • minusFlag m := by
    refine exists_smul_minusFlag_eq _ fun k t ht r hr => ?_
    have key : ∀ r : Fin k → Fin m, windowMinor ((ℓ * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
        r t ht.le = (((ℓ : Matrix (Fin m) (Fin m) ℝ)ᵀ.submatrix (window k 0 (by omega)) r).submatrix
          Fin.rev id).det := fun r => by
      rw [windowMinor, ← det_transpose]
      congr 1
      ext i j
      simp only [hw, transpose_apply, submatrix_apply, id_eq, mul_revFrame_apply]
      exact congrArg ((ℓ : Matrix (Fin m) (Fin m) ℝ) (r j))
        (Fin.ext (by simp [window, Fin.val_rev]; omega))
    rw [key, key, det_mul_det_comp_rev]
    exact mul_pos (minor_pos hC (strictMono_window _) hr fun i => Fin.le_def.2 (by
        simpa [window] using val_le_val_apply hr i))
      (minor_pos hC (strictMono_window _) (strictMono_window _) fun i =>
        Fin.le_def.2 (by simp [window]))
  have hkey : v • minusFlag m = (v' * y) • minusFlag m := by
    have e : (ℓ * w) • minusFlag m = ℓ • plusFlag m := by
      rw [minusFlag_eq_smul_plusFlag, smul_smul, mul_assoc, revFrame_mul_self, mul_one]
    rw [mul_smul, ← hyℓ, e, hℓ', mul_smul, smul_inv_smul, hAp]
  have hvy := IsTotallyPositiveUnipotent.mul hv' hy
  have he := eq_of_smul_minusFlag_eq hv.2.1 hv.1 hvy.2.1 hvy.1 hkey
  rwa [he, inv_mul_cancel_left]

end GarsideBaxter.HigherTeichmuller
