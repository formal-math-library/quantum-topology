/-
The standard pair of flags: stabilisers, the coordinates of the flags opposite to the first one,
and the torus.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Reversal
import Canon.Lemmas.GarsideBaxter.UpperTriangular

/-!
# The standard pair of flags

The stabiliser of `E⁺` is the upper, that of `E⁻` the lower triangular group, so that of the pair
is the torus.  An upper unitriangular `u` is determined by the flag `u E⁻`.  A torus element that
carries `u E⁻` to `u' E⁻`, both with positive superdiagonal, has entries of one sign, and such an
element keeps total positivity.

## Main statements

* `GarsideBaxter.HigherTeichmuller.eq_of_smul_minusFlag_eq`
* `GarsideBaxter.HigherTeichmuller.mul_pos_of_smul_eq`
* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_conj`
-/

open scoped MatrixGroups
open Matrix FockGoncharov
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-! ### Stabilisers -/

/-- The stabiliser of `E⁺` consists of the upper triangular matrices. -/
theorem smul_plusFlag_eq_self_iff (g : GL (Fin m) ℝ) :
    g • plusFlag m = plusFlag m ↔ (g : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id := by
  change ((g * 1 : GL (Fin m) ℝ) : RealFlag m) = ((1 : GL (Fin m) ℝ) : RealFlag m) ↔ _
  rw [QuotientGroup.eq, mul_one, mul_one, Subgroup.inv_mem_iff]
  rfl

/-- The flag of a frame is the image of `E⁺` under it. -/
theorem coe_eq_smul_plusFlag (g : GL (Fin m) ℝ) : (g : RealFlag m) = g • plusFlag m :=
  congrArg QuotientGroup.mk (mul_one g).symm

/-- The opposite flag is the translate of `E⁺` by the reversal. -/
theorem minusFlag_eq_smul_plusFlag : minusFlag m = (revFrame : GL (Fin m) ℝ) • plusFlag m :=
  minusFlag_eq.trans (coe_eq_smul_plusFlag _)

/-- The stabiliser of `E⁻` consists of the lower triangular matrices. -/
theorem smul_minusFlag_eq_self_iff (g : GL (Fin m) ℝ) :
    g • minusFlag m = minusFlag m ↔
      (g : Matrix (Fin m) (Fin m) ℝ).BlockTriangular OrderDual.toDual := by
  rw [minusFlag_eq_smul_plusFlag, smul_smul, ← inv_smul_eq_iff, smul_smul, revFrame_inv,
    smul_plusFlag_eq_self_iff]
  have key : ∀ i j, ((revFrame * (g * revFrame) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j =
      (g : Matrix (Fin m) (Fin m) ℝ) i.rev j.rev := fun i j => by
    rw [revFrame_mul_apply, mul_revFrame_apply]
  refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · simpa [key] using h (i := i.rev) (j := j.rev) (by simpa using hij)
  · rw [key]
    exact h (by simpa using hij)

/-- A matrix fixing both standard flags is diagonal. -/
theorem isDiag_of_smul_eq_self {g : GL (Fin m) ℝ} (hp : g • plusFlag m = plusFlag m)
    (hn : g • minusFlag m = minusFlag m) : (g : Matrix (Fin m) (Fin m) ℝ).IsDiag := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (smul_minusFlag_eq_self_iff g).1 hn h
  · exact (smul_plusFlag_eq_self_iff g).1 hp h

/-- Diagonal matrices fix `E⁺`. -/
theorem smul_plusFlag_of_isDiag {g : GL (Fin m) ℝ} (hg : (g : Matrix (Fin m) (Fin m) ℝ).IsDiag) :
    g • plusFlag m = plusFlag m :=
  (smul_plusFlag_eq_self_iff g).2 fun _ _ h => hg h.ne'

/-- Diagonal matrices fix `E⁻`. -/
theorem smul_minusFlag_of_isDiag {g : GL (Fin m) ℝ} (hg : (g : Matrix (Fin m) (Fin m) ℝ).IsDiag) :
    g • minusFlag m = minusFlag m :=
  (smul_minusFlag_eq_self_iff g).2 fun _ _ h => hg (fun e => h.ne' (congrArg _ e))

/-! ### The coordinate `u` of `u E⁻` -/

/-- An upper unitriangular matrix is determined by the flag to which it carries `E⁻`. -/
theorem eq_of_smul_minusFlag_eq {u u' : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id) (hu1 : ∀ i, u i i = 1)
    (hu' : (u' : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id) (hu'1 : ∀ i, u' i i = 1)
    (h : u • minusFlag m = u' • minusFlag m) : u = u' := by
  set d := u'⁻¹ * u
  have hd : (d : Matrix (Fin m) (Fin m) ℝ).IsDiag := isDiag_of_smul_eq_self
    (by rw [mul_smul, (smul_plusFlag_eq_self_iff u).2 hu, inv_smul_eq_iff,
      (smul_plusFlag_eq_self_iff u').2 hu'])
    (by rw [mul_smul, h, inv_smul_smul])
  have hmul : (u : Matrix (Fin m) (Fin m) ℝ) = (u' : Matrix (Fin m) (Fin m) ℝ) * d := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  have hd1 : ∀ i, (d : Matrix (Fin m) (Fin m) ℝ) i i = 1 := fun i => by
    have := congrFun₂ hmul i i
    rw [hu1, Matrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hk => by rw [hd hk, mul_zero]) (by simp), hu'1, one_mul]
      at this
    exact this.symm
  refine Units.ext ?_
  rw [hmul, show (d : Matrix (Fin m) (Fin m) ℝ) = 1 from Matrix.ext fun i j => ?_, Matrix.mul_one]
  by_cases hij : i = j
  · rw [hij, hd1, Matrix.one_apply_eq]
  · rw [hd hij, Matrix.one_apply_ne hij]

/-! ### The torus -/

/-- Conjugation by a diagonal matrix scales the entry `(i, j)` by `tᵢᵢ / tⱼⱼ`. -/
theorem conj_apply_of_isDiag {t : GL (Fin m) ℝ} (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    (u : GL (Fin m) ℝ) (i j : Fin m) :
    (t * u * t⁻¹) i j = t i i * u i j / t j j := by
  have hmul : ∀ (a : GL (Fin m) ℝ) (i j : Fin m), (a * t) i j = a i j * t j j := fun a i j => by
    rw [Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_single j (fun k _ hk => by rw [ht hk, mul_zero]) (by simp)]
  have hne : t j j ≠ 0 := fun h0 => by
    have h1 := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A j j) t.inv_mul
    simp only [← Units.val_mul, hmul, h0, mul_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  rw [eq_div_iff hne, ← hmul, inv_mul_cancel_right, Units.val_mul, Matrix.mul_apply,
    Finset.sum_eq_single i (fun k _ hk => by rw [ht hk.symm, zero_mul]) (by simp)]

/-- The diagonal entries of an invertible diagonal matrix are non-zero. -/
theorem apply_self_ne_zero_of_isDiag {t : GL (Fin m) ℝ}
    (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag) (i : Fin m) : t i i ≠ 0 := fun h0 =>
  (t.isUnit.map Matrix.detMonoidHom).ne_zero <|
    det_eq_zero_of_row_eq_zero i fun j => by
      by_cases hij : i = j
      · rw [← hij, h0]
      · exact ht hij

/-- A torus element carries `u E⁻` to `t u t⁻¹ E⁻`. -/
theorem smul_smul_minusFlag_of_isDiag {t : GL (Fin m) ℝ}
    (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag) (u : GL (Fin m) ℝ) :
    t • u • minusFlag m = (t * u * t⁻¹) • minusFlag m := by
  rw [smul_smul]
  conv_rhs => rw [← smul_minusFlag_of_isDiag ht, smul_smul, inv_mul_cancel_right]

/-- The coordinate of the image of `u E⁻` under a torus element is the conjugate of `u`. -/
theorem conj_eq_of_smul_eq {t : GL (Fin m) ℝ} (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    {u u' : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id) (hu1 : ∀ i, u i i = 1)
    (hu' : (u' : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id) (hu'1 : ∀ i, u' i i = 1)
    (h : t • u • minusFlag m = u' • minusFlag m) : t * u * t⁻¹ = u' := by
  refine eq_of_smul_minusFlag_eq (fun i j hij => ?_) (fun i => ?_) hu' hu'1
    ((smul_smul_minusFlag_of_isDiag ht u).symm.trans h)
  · rw [conj_apply_of_isDiag ht, hu hij, mul_zero, zero_div]
  · rw [conj_apply_of_isDiag ht, hu1, mul_one, div_self (apply_self_ne_zero_of_isDiag ht i)]

/-- The entries above the diagonal of a totally positive unitriangular matrix are positive. -/
theorem IsTotallyPositiveUnipotent.apply_pos {u : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) {i j : Fin m} (hij : i ≤ j) : 0 < u i j := by
  have h := minor_pos hu.2 (r := fun _ : Fin 1 => i) (c := fun _ : Fin 1 => j)
    (Subsingleton.strictMono _) (Subsingleton.strictMono _) fun _ => hij
  rwa [det_fin_one] at h

/-- The product of totally positive unitriangular matrices is one. -/
theorem IsTotallyPositiveUnipotent.mul {u v : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hv : IsTotallyPositiveUnipotent v) :
    IsTotallyPositiveUnipotent (u * v) := by
  refine ⟨fun i => ?_, by simpa using IsTotallyPositiveUpperTriangular.mul hu.2 hv.2⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp),
    hu.1, hv.1, one_mul]
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hu.2.1 h, zero_mul]
  · rw [hv.2.1 h, mul_zero]

/-- The first superdiagonal is additive on the unitriangular matrices. -/
theorem mul_apply_succ {u v : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hv : IsTotallyPositiveUnipotent v)
    {i j : Fin m} (hij : (i : ℕ) + 1 = j) : (u * v) i j = u i j + v i j := by
  have hne : i ≠ j := fun e => by simp [e] at hij
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {i, j}),
    Finset.sum_pair hne, hu.1, hv.1, one_mul, mul_one, add_comm]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  by_cases h : k < i
  · rw [hu.2.1 h, zero_mul]
  · have h1 := Fin.val_ne_of_ne hk.1
    have h2 := Fin.val_ne_of_ne hk.2
    rw [Fin.lt_def] at h
    rw [hv.2.1 (show j < k by rw [Fin.lt_def]; omega), mul_zero]

/-- **The sign of a torus element**: if it carries `u E⁻` to `u' E⁻`, both totally positive, its
entries have one sign. -/
theorem mul_pos_of_smul_eq {t : GL (Fin m) ℝ} (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag)
    {u u' : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hu' : IsTotallyPositiveUnipotent u')
    (h : t • u • minusFlag m = u' • minusFlag m) (i j : Fin m) : 0 < t i i * t j j := by
  wlog hij : i ≤ j generalizing i j
  · rw [mul_comm]
    exact this j i (le_of_not_ge hij)
  have h1 := conj_apply_of_isDiag ht u i j
  rw [conj_eq_of_smul_eq ht hu.2.1 hu.1 hu'.2.1 hu'.1 h] at h1
  have hpos : 0 < u i j * (t i i / t j j) := by
    rw [mul_div_assoc', mul_comm (u i j), ← h1]
    exact IsTotallyPositiveUnipotent.apply_pos hu' hij
  rcases div_pos_iff.1 (pos_of_mul_pos_right hpos
    (IsTotallyPositiveUnipotent.apply_pos hu hij).le) with h | h
  · exact mul_pos h.1 h.2
  · exact mul_pos_of_neg_of_neg h.1 h.2

/-- A torus element with entries of one sign keeps total positivity. -/
theorem isTotallyPositiveUnipotent_conj {t u : GL (Fin m) ℝ}
    (ht : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag) (hs : ∀ i j, 0 < t i i * t j j)
    (hu : IsTotallyPositiveUnipotent u) : IsTotallyPositiveUnipotent (t * u * t⁻¹) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun k r c hr hc hW => ?_⟩
  · rw [conj_apply_of_isDiag ht, hu.1, mul_one, div_self (apply_self_ne_zero_of_isDiag ht i)]
  · rw [conj_apply_of_isDiag ht, hu.2.1 hij, mul_zero, zero_div]
  have hM : ((t * u * t⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix r c =
      diagonal (fun a => t (r a) (r a)) * (u : Matrix (Fin m) (Fin m) ℝ).submatrix r c *
        diagonal (fun b => (t (c b) (c b))⁻¹) := by
    ext a b
    rw [mul_diagonal, diagonal_mul, submatrix_apply, submatrix_apply, conj_apply_of_isDiag ht,
      div_eq_mul_inv]
  rw [hM, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun a _ => ?_) (hu.2.2 k r c hr hc hW)
  have h := div_pos (hs (r a) (c a)) (mul_self_pos.2 (apply_self_ne_zero_of_isDiag ht (c a)))
  rwa [mul_div_mul_right _ _ (apply_self_ne_zero_of_isDiag ht (c a)), div_eq_mul_inv] at h

end GarsideBaxter.HigherTeichmuller
