/-
Minors of totally positive triangular matrices and a criterion for total positivity.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.InsertNth
import Mathlib.Tactic.LinearCombination

/-!
# Total positivity through minors on consecutive columns

All minors of a totally positive upper triangular matrix are non-negative, and the product of two
such matrices is one again.  A square matrix all of whose minors on consecutive columns are
positive is totally positive (Fekete's criterion), by the three-term relation between the maximal
minors of a matrix with one column more than rows.

## Main results

* `GarsideBaxter.IsTotallyPositiveUpperTriangular.mul`: the product.
* `GarsideBaxter.det_three_term`: the three-term relation.
* `GarsideBaxter.isTotallyPositive_of_consecutive`: Fekete's criterion.
-/

open Matrix

namespace GarsideBaxter.IsTotallyPositiveUpperTriangular

variable {n : Type*} [LinearOrder n] {A B : Matrix n n ℝ}

/-- A minor of a totally positive upper triangular matrix is not negative. -/
theorem minor_nonneg (hA : A.IsTotallyPositiveUpperTriangular) {k : ℕ} {r c : Fin k → n}
    (hr : StrictMono r) (hc : StrictMono c) : 0 ≤ (A.submatrix r c).det := by
  by_cases h : (A.submatrix r c).det = 0
  · exact h.ge
  · exact (hA.2 k r c hr hc ⟨A, hA.1, h⟩).le

/-- A minor of a totally positive upper triangular matrix is positive if each of its rows is
bounded by the column in the same place. -/
theorem minor_pos (hA : A.IsTotallyPositiveUpperTriangular) {k : ℕ} {r c : Fin k → n}
    (hr : StrictMono r) (hc : StrictMono c) (hrc : ∀ i, r i ≤ c i) :
    0 < (A.submatrix r c).det := by
  classical
  refine hA.2 k r c hr hc ⟨Matrix.of fun a b => if ∃ i, r i = a ∧ c i = b then 1 else 0,
    fun a b hba => if_neg ?_, ?_⟩
  · rintro ⟨i, rfl, rfl⟩
    exact (hrc i).not_gt hba
  · rw [show (Matrix.of fun a b => if ∃ i, r i = a ∧ c i = b then (1 : ℝ) else 0).submatrix r c
      = 1 from ?_, det_one]
    · exact one_ne_zero
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa using ⟨i, rfl, rfl⟩
    · simp only [submatrix_apply, of_apply, one_apply_ne hij, ite_eq_right_iff, one_ne_zero,
        imp_false, not_exists, not_and]
      exact fun l hl hl' => hij ((hr.injective hl).symm.trans (hc.injective hl'))

/-- The product of two totally positive upper triangular matrices is one. -/
theorem mul [Fintype n] (hA : A.IsTotallyPositiveUpperTriangular)
    (hB : B.IsTotallyPositiveUpperTriangular) : (A * B).IsTotallyPositiveUpperTriangular := by
  refine ⟨hA.1.mul hB.1, fun k r c hr hc hW => ?_⟩
  rw [det_submatrix_mul_eq_sum_orderEmbedding]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (minor_nonneg hA hr s.strictMono)
    (minor_nonneg hB s.strictMono hc)) ⟨OrderEmbedding.ofStrictMono r hr, Finset.mem_univ _,
    mul_pos (minor_pos hA hr hr fun _ => le_rfl) (hB.2 k r c hr hc hW)⟩

end GarsideBaxter.IsTotallyPositiveUpperTriangular

namespace GarsideBaxter

section ThreeTerm

variable {R : Type*} [CommRing R]

/-- The signed maximal minors of a matrix with one column more than rows are orthogonal to each
of its rows. -/
theorem sum_neg_one_pow_mul_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) R) (i : Fin n) :
    ∑ l : Fin (n + 1), (-1) ^ (l : ℕ) * A i l * (A.submatrix id l.succAbove).det = 0 := by
  have h := det_succ_row_zero (Matrix.of (Fin.cons (A i) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
  have h0 : (Matrix.of (Fin.cons (A i) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det = 0 :=
    det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by
      change Fin.cons (α := fun _ => Fin (n + 1) → R) (A i) A 0 =
        Fin.cons (α := fun _ => Fin (n + 1) → R) (A i) A i.succ
      exact (Fin.cons_zero _ _).trans
        (Fin.cons_succ (α := fun _ => Fin (n + 1) → R) _ _ i).symm)
  rw [h0] at h
  refine (h.trans (Finset.sum_congr rfl fun l _ => ?_)).symm
  simp only [of_apply]
  rfl

/-- Moving one column of a square matrix to the front multiplies the determinant by a sign. -/
theorem det_submatrix_cons_succAbove {k : ℕ} {n : Type*} (A : Matrix (Fin (k + 1)) n R)
    (f : Fin (k + 1) → n) (i : Fin (k + 1)) :
    (A.submatrix id (Fin.cons (f i) (f ∘ i.succAbove))).det =
      (-1) ^ (i : ℕ) * (A.submatrix id f).det := by
  rw [show f ∘ i.succAbove = i.removeNth f from rfl,
    Fin.cons_removeNth_eq_comp_cycleRange_symm,
    show A.submatrix id (f ∘ i.cycleRange.symm) =
      (A.submatrix id f).submatrix id i.cycleRange.symm from rfl, det_permute',
    Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  push_cast
  ring

/-- **The three-term relation.**  For a matrix with one column more than rows, the first column,
an inner column `p` and the last one: the maximal minor missing `p` times the minor of the rows
but the first on the inner columns is a sum of the two other products of this kind. -/
theorem det_three_term {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 3)) R) (p : Fin (k + 1)) :
    (A.submatrix id p.castSucc.succ.succAbove).det *
        (A.submatrix Fin.succ fun l : Fin (k + 1) => l.castSucc.succ).det =
      (A.submatrix id Fin.succ).det *
          (A.submatrix Fin.succ
            (Fin.cons 0 fun l : Fin k => (p.succAbove l).castSucc.succ)).det +
        (A.submatrix id Fin.castSucc).det *
          (A.submatrix Fin.succ
            (Fin.snoc (fun l : Fin k => (p.succAbove l).castSucc.succ)
              (Fin.last (k + 2)))).det := by
  set g : Fin k → Fin (k + 3) := fun l => (p.succAbove l).castSucc.succ
  set W : Fin (k + 3) → R := fun l => (-1) ^ (l : ℕ) * (A.submatrix id l.succAbove).det
  set A' : Matrix (Fin (k + 1)) (Fin (k + 3)) R := A.submatrix Fin.succ id
  set φ : Fin (k + 3) → R := fun l => (A'.submatrix id (Fin.cons l g)).det
  have hker : ∀ i : Fin (k + 1), ∑ l, W l * A' i l = 0 := by
    intro i
    rw [← sum_neg_one_pow_mul_det_eq_zero A i.succ]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [W, A']
    ring
  have hsum : ∑ l, W l * φ l = 0 := by
    have hφ : ∀ l, φ l =
        ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * A' i l * (A'.submatrix i.succAbove g).det := by
      intro l
      simp only [φ]
      rw [det_succ_column _ 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_zero, add_zero, submatrix_apply, id_eq, Fin.cons_zero,
        submatrix_submatrix, Fin.succAbove_zero]
      rfl
    simp_rw [hφ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_congr rfl fun l _ => show
      W l * ((-1) ^ (i : ℕ) * A' i l * (A'.submatrix i.succAbove g).det) =
        (W l * A' i l) * ((-1) ^ (i : ℕ) * (A'.submatrix i.succAbove g).det) by ring,
      ← Finset.sum_mul, hker, zero_mul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Finset.sum_eq_single p (fun b _ hb => ?_) (by simp)] at hsum
  · have hp : φ p.castSucc.succ =
        (-1) ^ (p : ℕ) * (A'.submatrix id fun l : Fin (k + 1) => l.castSucc.succ).det :=
      det_submatrix_cons_succAbove A' (fun l => l.castSucc.succ) p
    have hl : φ (Fin.last (k + 1)).succ =
        (-1) ^ k * (A'.submatrix id (Fin.snoc g (Fin.last (k + 2)))).det := by
      have := det_submatrix_cons_succAbove A' (Fin.snoc g (Fin.last (k + 2))) (Fin.last k)
      simpa [φ, Function.comp_def, Fin.succAbove_last] using this
    rw [hp, hl] at hsum
    simp only [W, φ, A', Fin.val_zero, pow_zero, one_mul, Fin.succ_last, Fin.val_last,
      Fin.val_succ, Fin.val_castSucc, Nat.succ_eq_add_one, pow_succ,
      Fin.succAbove_zero, Fin.succAbove_last, submatrix_submatrix,
      Function.comp_id, Function.id_comp] at hsum
    have h2 : ∀ n : ℕ, ((-1 : R) ^ n) * ((-1) ^ n) = 1 := fun n => by
      rw [← mul_pow]
      simp
    linear_combination -hsum + (A.submatrix id Fin.castSucc).det *
        (A.submatrix Fin.succ (Fin.snoc g (Fin.last (k + 2)))).det * h2 k -
      (A.submatrix id p.castSucc.succ.succAbove).det *
        (A.submatrix Fin.succ fun l : Fin (k + 1) => l.castSucc.succ).det * h2 p
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
    refine mul_eq_zero_of_right _ (det_zero_of_column_eq (Fin.succ_ne_zero l).symm fun i => ?_)
    simp [g]

end ThreeTerm

/-- **Fekete's criterion**: a matrix whose minors on consecutive columns are positive is totally
positive. -/
theorem isTotallyPositive_of_consecutive {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ (k : ℕ) (r c : Fin k → Fin m) (a : ℕ), StrictMono r →
      (∀ i, (c i : ℕ) = a + i) → 0 < (A.submatrix r c).det) :
    A.IsTotallyPositive := by
  suffices ∀ (N k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      (∀ i j, (c j : ℕ) ≤ c i + N) → 0 < (A.submatrix r c).det from
    fun k r c hr hc => this m k r c hr hc fun i j => by omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro k r c hr hc hN
  match k, r, c, hr, hc, hN with
  | 0, r, c, _, _, _ => simp
  | k + 1, r, c, hr, hc, hN =>
    by_cases hcons : ∀ p : Fin k, (c p.succ : ℕ) = c p.castSucc + 1
    · refine h _ r c (c 0) hr fun i => ?_
      induction i using Fin.induction with
      | zero => simp
      | succ i hi => rw [hcons, hi, Fin.val_succ, Fin.val_castSucc, add_assoc]
    obtain ⟨p, hp⟩ := not_forall.1 hcons
    match k, r, c, hr, hc, hN, p, hp with
    | k + 1, r, c, hr, hc, hN, p, hp =>
    have hlt : (c p.castSucc : ℕ) < c p.succ := hc p.castSucc_lt_succ
    set j : Fin m := ⟨c p.castSucc + 1, by omega⟩
    set e : Fin (k + 3) → Fin m := p.castSucc.succ.insertNth j c
    have he : StrictMono e := Fin.strictMono_insertNth hc p j
      (by simp [j, Fin.lt_def]) (by simp [j, Fin.lt_def]; omega)
    have hce : e ∘ p.castSucc.succ.succAbove = c := funext fun i => by simp [e]
    have hspan : (e (Fin.last (k + 2)) : ℕ) ≤ e 0 + N := by
      have h0 : e 0 = c 0 := by
        rw [← hce]; simp
      have h1 : e (Fin.last (k + 2)) = c (Fin.last (k + 1)) := by
        rw [← hce]
        simp [Fin.succAbove_ne_last_last (show p.castSucc.succ ≠ Fin.last (k + 2) by
          simp [Fin.ext_iff]; omega)]
      rw [h0, h1]
      exact hN _ _
    have key : ∀ (l : ℕ) (f : Fin l → Fin (k + 3)) (r' : Fin l → Fin m), StrictMono f →
        StrictMono r' → (∀ i, f i ≠ 0) ∨ (∀ i, f i ≠ Fin.last (k + 2)) →
        0 < (A.submatrix r' (e ∘ f)).det := by
      intro l f r' hf hr' hend
      refine ih (N - 1) ?_ l r' (e ∘ f) hr' (he.comp hf) fun i i' => ?_
      · have := he (show (0 : Fin (k + 3)) < Fin.last (k + 2) by simp [Fin.lt_def])
        rw [Fin.lt_def] at this
        omega
      simp only [Function.comp_apply]
      rcases hend with hend | hend
      · have h1 := he (Fin.pos_iff_ne_zero.2 (hend i))
        have h2 := he.monotone (Fin.le_last (f i'))
        rw [Fin.lt_def] at h1
        rw [Fin.le_def] at h2
        omega
      · have h1 := he (Fin.lt_last_iff_ne_last.2 (hend i'))
        have h2 := he.monotone (Fin.zero_le (f i))
        rw [Fin.lt_def] at h1
        rw [Fin.le_def] at h2
        omega
    set g : Fin k → Fin (k + 3) := fun l => (p.succAbove l).castSucc.succ
    have hg : StrictMono g :=
      Fin.strictMono_succ.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove p))
    have hr1 : StrictMono (r ∘ Fin.succ) := hr.comp Fin.strictMono_succ
    have hmid := key _ (fun l : Fin (k + 1) => l.castSucc.succ) _
      (Fin.strictMono_succ.comp Fin.strictMono_castSucc) hr1 (.inl fun _ => Fin.succ_ne_zero _)
    have hfst := key _ Fin.succ r Fin.strictMono_succ hr (.inl fun _ => Fin.succ_ne_zero _)
    have hlst := key _ Fin.castSucc r Fin.strictMono_castSucc hr
      (.inr fun i => (Fin.castSucc_lt_last i).ne)
    have hlef := key _ (Fin.cons 0 g) _
      (Fin.strictMono_cons.2 ⟨fun _ => Fin.succ_pos _, hg⟩) hr1 (.inr fun i => by
        cases i using Fin.cases <;> simp [g, Fin.ext_iff]; omega)
    have hrgt := key _ (Fin.snoc g (Fin.last (k + 2))) _
      (by
        rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
        refine ⟨hg, fun i _ => ?_, fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩
        simp only [g, Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        omega) hr1 (.inl fun i => Fin.lastCases (by simp [Fin.ext_iff])
          (fun l => by simp only [g, Fin.snoc_castSucc]; exact Fin.succ_ne_zero _) i)
    have hid := det_three_term (A.submatrix r e) p
    simp only [submatrix_submatrix, Function.comp_id, hce] at hid
    have hpos := add_pos (mul_pos hfst hlef) (mul_pos hlst hrgt)
    rw [← hid] at hpos
    exact pos_of_mul_pos_left hpos hmid.le

end GarsideBaxter
