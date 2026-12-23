/-
The inequality between the gaps and the traces of the compounds.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.CornerRatio
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.SUnitEquation.CompoundAlgebra

/-!
# The gap inequality

Let `B` carry `E⁻` to `u E⁻` and `E⁺` to `u w E⁻`, for totally positive unitriangular `u` and `w`.
The leading minor of order `k` of `B` times the complementary trailing one is the determinant
times the quotient of the corner minors of order `k` of `u w` and of `w`, and this quotient is at
least `1 + u (k - 1) k / w (k - 1) k`.  If moreover a multiple of `B` is totally positive, each
principal minor is bounded by the trace of the compound, so the quotient is bounded by invariants
of the conjugacy class of `B`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.abs_det_mul_le_abs_leading_mul_trailing`
* `GarsideBaxter.HigherTeichmuller.abs_det_mul_le_abs_trace_compound`
-/

open scoped MatrixGroups
open Matrix FockGoncharov GarsideBaxter.Anosov
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The last columns of `w` are the first ones of `M` recombined, if `M` carries `E⁺` to
`w E⁻`. -/
theorem exists_submatrix_trailing_eq {M w : GL (Fin m) ℝ}
    (h : M • plusFlag m = w • minusFlag m) {k : ℕ} (hk : k ≤ m) :
    ∃ T : Matrix (Fin k) (Fin k) ℝ, ∀ (X : Matrix (Fin m) (Fin m) ℝ) (r : Fin k → Fin m),
      (X * (w : Matrix (Fin m) (Fin m) ℝ)).submatrix r (trailing hk) =
        (X * (M : Matrix (Fin m) (Fin m) ℝ)).submatrix r (Fin.castLE hk) * T := by
  obtain ⟨U, hU, hMU⟩ := exists_upper_of_smul_plusFlag_eq h
  refine ⟨U.submatrix (Fin.castLE hk) fun l : Fin k => Fin.castLE hk l.rev, fun X r => ?_⟩
  ext a b
  have h1 : (X * (w : Matrix (Fin m) (Fin m) ℝ)) (r a) (trailing hk b) =
      (X * (M : Matrix (Fin m) (Fin m) ℝ) * U) (r a) (Fin.castLE hk b.rev) := by
    rw [Matrix.mul_assoc, hMU, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [submatrix_apply, h1, Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_castLE hk]
  · rfl
  intro l hl
  refine mul_eq_zero_of_right _ (hU _ _ ?_)
  simp only [Fin.lt_def, Fin.val_castLE, Fin.val_rev]
  omega

/-- If `M` carries `E⁺` to `w E⁻`, a leading minor of `M` vanishes exactly when the corner minor
of `w` of the same order does. -/
theorem det_corner_ne_zero_iff {M w : GL (Fin m) ℝ} (h : M • plusFlag m = w • minusFlag m)
    {k : ℕ} (hk : k ≤ m) :
    ((w : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det ≠ 0 ↔
      ((M : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_submatrix_trailing_eq h hk
  have h1 := congrArg det (hT ((w⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) (trailing hk))
  rw [Units.inv_mul, submatrix_one _ (strictMono_trailing hk).injective, det_one, det_mul] at h1
  have h2 := hT 1 (Fin.castLE hk)
  rw [Matrix.one_mul, Matrix.one_mul] at h2
  rw [h2, det_mul, mul_ne_zero_iff, and_iff_left (right_ne_zero_of_mul (h1 ▸ one_ne_zero))]

/-- The corner minor is the one on the first rows and the window at the right end. -/
theorem windowMinor_corner (w : Matrix (Fin m) (Fin m) ℝ) {k : ℕ} (hk : k ≤ m)
    (r : Fin k → Fin m) :
    windowMinor w r (m - k) (by omega) = (w.submatrix r (trailing hk)).det := by
  rw [windowMinor]
  congr 2
  ext l
  rw [val_trailing]
  rfl

variable {B u w : GL (Fin m) ℝ}

/-- **The product of the complementary leading and trailing minors.** -/
theorem leading_mul_trailing_mul_corner (hu : (u : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id)
    (hu1 : ∀ i, u i i = 1) (hminus : B • minusFlag m = u • minusFlag m)
    (hplus : B • plusFlag m = (u * w) • minusFlag m) {k : ℕ} (hk : k ≤ m) :
    ((B : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det *
        ((B : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
          (trailing (Nat.sub_le m k))).det *
        ((w : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det =
      (B : Matrix (Fin m) (Fin m) ℝ).det *
        (((u * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk)
          (trailing hk)).det := by
  set M := u⁻¹ * B with hMdef
  have hBM : (B : Matrix (Fin m) (Fin m) ℝ) = (u : Matrix (Fin m) (Fin m) ℝ) * M := by
    rw [← Units.val_mul, hMdef, mul_inv_cancel_left]
  have hM : ∀ i j, i < j → (M : Matrix (Fin m) (Fin m) ℝ) i j = 0 :=
    lower_of_smul_minusFlag_eq hminus
  obtain ⟨T, hT⟩ := exists_submatrix_trailing_eq (M := M) (w := w)
    (by rw [hMdef, mul_smul, hplus, mul_smul, inv_smul_smul]) hk
  -- the corner minors of `w` and of `u * w`
  have hw := hT 1 (Fin.castLE hk)
  have huw := hT u (Fin.castLE hk)
  rw [Matrix.one_mul, Matrix.one_mul] at hw
  rw [← hBM, ← Units.val_mul] at huw
  have hMk : ((M : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk)
      (Fin.castLE hk)).IsLowerTriangular := fun a b hab => hM _ _ hab
  rw [hw, huw, det_mul, det_mul, det_of_isLowerTriangular _ hMk]
  -- the trailing block
  have htr : (B : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
      (trailing (Nat.sub_le m k)) =
      (u : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
          (trailing (Nat.sub_le m k)) *
        (M : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
          (trailing (Nat.sub_le m k)) := by
    ext a b
    rw [hBM, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.map
      ⟨trailing (Nat.sub_le m k), (strictMono_trailing _).injective⟩))
      fun j _ hj => mul_eq_zero_of_left (hu (show j < trailing _ a from ?_)) _).symm).trans
      (Finset.sum_map _ _ _)
    have hv := val_trailing (Nat.sub_le m k) a
    rw [Fin.lt_def, hv]
    by_contra hcon
    refine hj (Finset.mem_map.2 ⟨⟨j - k, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩)
    simp only [Function.Embedding.coeFn_mk, val_trailing]
    omega
  have hdet : (B : Matrix (Fin m) (Fin m) ℝ).det =
      (∏ i : Fin k, (M : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hk i) (Fin.castLE hk i)) *
        ∏ i : Fin (m - k), (M : Matrix (Fin m) (Fin m) ℝ) (trailing (Nat.sub_le m k) i)
          (trailing (Nat.sub_le m k) i) := by
    rw [hBM, det_mul, det_of_isUpperTriangular hu, Finset.prod_eq_one fun i _ => hu1 i, one_mul,
      det_of_isLowerTriangular _ fun a b hab => hM a b hab,
      ← Equiv.prod_comp (finCongr (show k + (m - k) = m by omega)), Fin.prod_univ_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show finCongr (show k + (m - k) = m by omega) (Fin.natAdd k i) =
      trailing (Nat.sub_le m k) i from Fin.ext (by simp [val_trailing]; omega)]
  have hut : ((u : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
      (trailing (Nat.sub_le m k))).IsUpperTriangular := fun a b hab =>
    hu (strictMono_trailing _ hab)
  have hMt : ((M : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m k))
      (trailing (Nat.sub_le m k))).IsLowerTriangular := fun a b hab =>
    hM _ _ (strictMono_trailing _ hab)
  rw [htr, det_mul, det_of_isUpperTriangular hut, Finset.prod_eq_one fun i _ => ?_, one_mul,
    det_of_isLowerTriangular _ hMt, hdet]
  swap
  · exact hu1 _
  simp only [submatrix_apply]
  ring

variable (hu : IsTotallyPositiveUnipotent u) (hw : IsTotallyPositiveUnipotent w)
  (hminus : B • minusFlag m = u • minusFlag m)
  (hplus : B • plusFlag m = (u * w) • minusFlag m)

include hu hw in
/-- The corner minor of a product exceeds that of the right factor by the raised minor. -/
theorem corner_add_le_corner_mul {n : ℕ} (hn : n + 2 ≤ m) :
    ((w : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE (by omega))
          (trailing (show n + 1 ≤ m by omega))).det +
        u ⟨n, by omega⟩ ⟨n + 1, by omega⟩ *
          ((w : Matrix (Fin m) (Fin m) ℝ).submatrix (raisedRows n hn)
            (trailing (show n + 1 ≤ m by omega))).det ≤
      (((u * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE (by omega))
        (trailing (show n + 1 ≤ m by omega))).det := by
  classical
  have hk : n + 1 ≤ m := by omega
  set s₁ := OrderEmbedding.ofStrictMono _ (Fin.strictMono_castLE hk)
  set s₂ := OrderEmbedding.ofStrictMono _ (strictMono_raisedRows hn)
  have hne : s₁ ≠ s₂ := fun e => by
    have := congrArg (fun s : Fin (n + 1) ↪o Fin m => (s (Fin.last n) : ℕ)) e
    simp [s₁, s₂, raisedRows] at this
  have h1 : ((u : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) s₁).det = 1 := by
    rw [OrderEmbedding.coe_ofStrictMono,
      det_of_isUpperTriangular fun a b hab => ?_]
    swap
    · exact hu.2.1 (show Fin.castLE hk b < Fin.castLE hk a from hab)
    exact Finset.prod_eq_one fun i _ => hu.1 _
  have h2 : ((u : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) s₂).det =
      u ⟨n, by omega⟩ ⟨n + 1, by omega⟩ := by
    rw [OrderEmbedding.coe_ofStrictMono, det_of_isUpperTriangular fun a b hab => ?_,
      Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => ?_, one_mul]
    · simp [raisedRows]
      congr 1
    · have e : raisedRows n hn i.castSucc = Fin.castLE hk i.castSucc := by
        ext
        simp [raisedRows]
      rw [submatrix_apply, e]
      exact hu.1 _
    · have hb : (b : ℕ) < n := by
        have h3 : (b : ℕ) < a := hab
        omega
      refine hu.2.1 (show raisedRows n hn b < Fin.castLE hk a from ?_)
      rw [Fin.lt_def]
      simp only [raisedRows, hb, if_true, Fin.val_castLE]
      exact hab
  rw [Units.val_mul, det_submatrix_mul_eq_sum_orderEmbedding]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ {s₁, s₂}) fun s _ _ => mul_nonneg
      (minor_nonneg hu.2 (Fin.strictMono_castLE hk) s.strictMono)
      (minor_nonneg hw.2 s.strictMono (strictMono_trailing hk)))
  rw [Finset.sum_pair hne, h1, h2, one_mul]
  rfl

include hu hw hminus hplus

/-- **The gap inequality**: the two complementary minors against the determinant. -/
theorem abs_det_mul_le_abs_leading_mul_trailing {n : ℕ} (hn : n + 2 ≤ m) :
    |(B : Matrix (Fin m) (Fin m) ℝ).det| *
        (w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ + u ⟨n, by omega⟩ ⟨n + 1, by omega⟩) ≤
      |((B : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE (show n + 1 ≤ m by omega))
            (Fin.castLE (by omega))).det *
          ((B : Matrix (Fin m) (Fin m) ℝ).submatrix (trailing (Nat.sub_le m (n + 1)))
            (trailing (Nat.sub_le m (n + 1)))).det| *
        w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ := by
  have hk : n + 1 ≤ m := by omega
  have hP : 0 < ((w : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (trailing hk)).det :=
    minor_pos hw.2 (Fin.strictMono_castLE hk) (strictMono_trailing hk)
      (le_trailing hk (Fin.strictMono_castLE hk))
  have hcorner := cornerMinor_le hw.2 hw.1 hn
  rw [windowMinor_corner _ hk, windowMinor_corner _ hk,
    show window (n + 1) 0 (show 0 + (n + 1) ≤ m by omega) = Fin.castLE hk from
      funext fun i => Fin.ext (Nat.zero_add _)] at hcorner
  have hsum := corner_add_le_corner_mul hu hw hn
  have hkey := congrArg abs (leading_mul_trailing_mul_corner hu.2.1 hu.1 hminus hplus hk)
  rw [abs_mul _ ((w : Matrix (Fin m) (Fin m) ℝ).submatrix _ _).det, abs_of_pos hP,
    abs_mul (B : Matrix (Fin m) (Fin m) ℝ).det] at hkey
  have hupos : 0 < u ⟨n, by omega⟩ ⟨n + 1, by omega⟩ :=
    IsTotallyPositiveUnipotent.apply_pos hu (Fin.le_def.2 n.le_succ)
  have hwpos : 0 < w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ :=
    IsTotallyPositiveUnipotent.apply_pos hw (Fin.le_def.2 n.le_succ)
  have hQ := le_abs_self (((u * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
    (Fin.castLE hk) (trailing hk)).det
  refine le_of_mul_le_mul_right ?_ hP
  calc _ ≤ |(B : Matrix (Fin m) (Fin m) ℝ).det| *
        (|(((u * w : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
          (Fin.castLE hk) (trailing hk)).det| * w ⟨n, by omega⟩ ⟨n + 1, by omega⟩) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith
    _ = _ := by
        rw [← mul_assoc, ← hkey]
        ring

omit hu hw hminus hplus

/-- A principal minor of a matrix that is totally positive up to a factor is bounded by the trace
of the compound. -/
theorem abs_minor_le_abs_trace_compound {A : Matrix (Fin m) (Fin m) ℝ} {s : ℝ}
    (hs : (s • A).IsTotallyPositive) {k : ℕ} {r : Fin k → Fin m} (hr : StrictMono r) :
    |(A.submatrix r r).det| ≤ |(SUnitEquation.compound k A).trace| := by
  classical
  set i₀ : SUnitEquation.Sub (Fin m) k :=
    ⟨Finset.univ.image r, by rw [Finset.card_image_of_injective _ hr.injective, Finset.card_fin]⟩
  have hi₀ : r = i₀.1.orderEmbOfFin i₀.2 :=
    Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hr
  have hpos : ∀ t : SUnitEquation.Sub (Fin m) k,
      0 < s ^ k * SUnitEquation.compound k A t t := fun t => by
    have h := hs k _ _ (t.1.orderEmbOfFin t.2).strictMono (t.1.orderEmbOfFin t.2).strictMono
    rw [show (s • A).submatrix (t.1.orderEmbOfFin t.2) (t.1.orderEmbOfFin t.2) =
      s • A.submatrix (t.1.orderEmbOfFin t.2) (t.1.orderEmbOfFin t.2) from rfl, det_smul,
      Fintype.card_fin] at h
    exact h
  have h1 : s ^ k * SUnitEquation.compound k A i₀ i₀ ≤
      s ^ k * (SUnitEquation.compound k A).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    exact Finset.single_le_sum (fun t _ => (hpos t).le) (Finset.mem_univ i₀)
  have h2 : |s ^ k * SUnitEquation.compound k A i₀ i₀| ≤
      |s ^ k * (SUnitEquation.compound k A).trace| := by
    rw [abs_of_pos (hpos i₀), abs_of_pos ((hpos i₀).trans_le h1)]
    exact h1
  rw [abs_mul, abs_mul] at h2
  rw [hi₀]
  refine le_of_mul_le_mul_left h2 (abs_pos.2 fun h0 => ?_)
  simpa [h0] using hpos i₀

/-- The traces of the compounds are invariant under conjugation. -/
theorem trace_compound_conj (g A : GL (Fin m) ℝ) (k : ℕ) :
    (SUnitEquation.compound k
        ((g * A * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).trace =
      (SUnitEquation.compound k (A : Matrix (Fin m) (Fin m) ℝ)).trace := by
  rw [Units.val_mul, SUnitEquation.compound_mul, trace_mul_comm, ← SUnitEquation.compound_mul,
    ← Units.val_mul, inv_mul_cancel_left]

include hu hw hminus hplus

/-- **The gap inequality in invariants of the conjugacy class.** -/
theorem abs_det_mul_le_abs_trace_compound {s : ℝ}
    (hB : (s • (B : Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive) {n : ℕ} (hn : n + 2 ≤ m) :
    |(B : Matrix (Fin m) (Fin m) ℝ).det| *
        (w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ + u ⟨n, by omega⟩ ⟨n + 1, by omega⟩) ≤
      |(SUnitEquation.compound (n + 1) (B : Matrix (Fin m) (Fin m) ℝ)).trace *
          (SUnitEquation.compound (m - (n + 1)) (B : Matrix (Fin m) (Fin m) ℝ)).trace| *
        w ⟨n, by omega⟩ ⟨n + 1, by omega⟩ := by
  refine (abs_det_mul_le_abs_leading_mul_trailing hu hw hminus hplus hn).trans
    (mul_le_mul_of_nonneg_right ?_
      (IsTotallyPositiveUnipotent.apply_pos hw (Fin.le_def.2 n.le_succ)).le)
  rw [abs_mul, abs_mul]
  exact mul_le_mul (abs_minor_le_abs_trace_compound hB (Fin.strictMono_castLE _))
    (abs_minor_le_abs_trace_compound hB (strictMono_trailing _)) (abs_nonneg _) (abs_nonneg _)

end GarsideBaxter.HigherTeichmuller
