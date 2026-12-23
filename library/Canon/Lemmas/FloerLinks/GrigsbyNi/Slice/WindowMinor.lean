/-
The minor of the jump matrix of a grid diagram on its last columns and lowest rows.
-/
import Canon.Lemmas.Grid.StrandLabel
import Canon.Lemmas.Grid.StateSumDet
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The jump matrix on a window of columns

For a grid diagram of grid number `n + k` take the vertical lines from `n` on and the `k + 1`
lowest rows.  The determinant of the powers of `u` with exponents the positions of their points
is `(u - 1) ^ k` times the minor of the jump matrix on the last `k` columns and the lowest `k`
rows (`Grid.Diagram.det_pow_rankBefore_window`).  At `u = 1` the minor is a unit when every
component passes through one of the first `n` columns
(`Grid.Diagram.isUnit_det_windowMinor_one`).  It is, up to sign and a power of `u`, the
determinant of the difference of the identity of the rows met at both ends of the window and the
Burau matrix of the crossings in the window (`Grid.Diagram.exists_sign_det_sub_timeMat`).

## Main declarations

* `Grid.Diagram.windowMinor`, `Grid.Diagram.windowWord`.
* `Grid.Diagram.det_pow_rankBefore_window`, `Grid.Diagram.isUnit_det_windowMinor_one`,
  `Grid.Diagram.exists_sign_det_sub_timeMat`.
-/

open Finset Matrix Burau

namespace Grid.Diagram

variable {N n k : ℕ} (G : Diagram N) (hN : n + k = N) {R : Type*} [CommRing R]

/-- The column of the window with the given place. -/
def windowCol (i : Fin k) : Fin N := ⟨n + i, by omega⟩

/-- The row with the given place among the lowest `k`. -/
def windowRow (j : Fin k) : Fin N := ⟨j, by omega⟩

/-- The minor of the jump matrix on the last `k` columns and the lowest `k` rows. -/
def windowMinor (u : R) : Matrix (Fin k) (Fin k) R :=
  (G.jumpMatrix u).submatrix (windowCol hN) (windowRow hN)

/-- The powers of `u` at the points of the lines from `n` on and the lowest `k + 1` rows. -/
theorem det_pow_rankBefore_window (hn : 0 < n) (u : R) :
    (Matrix.of fun i j : Fin (k + 1) => u ^ G.rankBefore (n + i) ⟨j, by omega⟩).det =
      (u - 1) ^ k * (G.windowMinor hN u).det := by
  set Y : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    Fin.cases (1 : R) (fun j' : Fin k => G.strandVec u (n + i) (windowRow hN j')) j with hY
  have h1 : (Matrix.of fun i j : Fin (k + 1) => u ^ G.rankBefore (n + i) ⟨j, by omega⟩).det =
      (Matrix.of fun i j : Fin (k + 1) =>
        (Fin.cases (1 : R) (fun _ : Fin k => u - 1) j : R) * Y i j).det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, hY, Fin.cases_zero, mul_one]
      rw [rankBefore, Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
      exact fun r _ h => Nat.not_lt_zero r.val (Fin.lt_def.1 h)
    · simp only [Matrix.of_apply, hY, Fin.cases_succ, one_mul]
      have h := G.rankBefore_succ_row (n + i) (windowRow hN j) (by simp [windowRow]; omega)
      have e : (⟨(windowRow hN j : ℕ) + 1, by simp [windowRow]; omega⟩ : Fin N) =
          ⟨(j.succ : Fin (k + 1)), by omega⟩ := Fin.ext (by simp [windowRow])
      rw [e] at h
      have e' : (⟨(j.castSucc : Fin (k + 1)), by omega⟩ : Fin N) = windowRow hN j :=
        Fin.ext (by simp [windowRow])
      rw [h, e', strandVec]
      split_ifs
      · rw [pow_succ]; ring
      · rw [add_zero, mul_zero, zero_add]
  have h2 : Y.det = (Matrix.of fun i j : Fin (k + 1) =>
      (Fin.cases (Y 0 j) (fun i' : Fin k => Y i'.succ j - Y i'.castSucc j) i : R)).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, Fin.cases_zero]
    · simp only [Matrix.of_apply, Fin.cases_succ, one_mul, sub_add_cancel]
  rw [h1, Matrix.det_mul_row, Fin.prod_univ_succ, h2, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Matrix.of_apply, Fin.val_zero, pow_zero, hY, sub_self, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rfl

/-! ### The value at one -/

/-- The window minor at `u = 1` is a unit when the `X`s of the window fill the lowest rows and
every component passes through one of the first `n` columns. -/
theorem isUnit_det_windowMinor_one (hX : ∀ c : Fin N, n ≤ (c : ℕ) → (G.X c : ℕ) < k)
    (hreach : ∀ c, ∃ t : ℕ, ((G.next ^ t) c : ℕ) < n) :
    IsUnit (G.windowMinor hN (1 : ℤ)).det := by
  classical
  let ξ : Fin k ≃ Fin k := Equiv.ofBijective
    (fun i => ⟨G.X (windowCol hN i), hX _ (by simp [windowCol])⟩)
    ((Finite.injective_iff_bijective).1 fun i i' h => by
      have := G.X.injective (Fin.ext (Fin.mk.inj h) : G.X (windowCol hN i) = G.X (windowCol hN i'))
      exact Fin.ext (by simpa [windowCol, Fin.ext_iff] using this))
  let P : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i i' => if G.next (windowCol hN i) = windowCol hN i' then 1 else 0
  have hstep : ∀ i, G.next i = G.X.symm (G.O i) := fun i => rfl
  have hsub : (G.windowMinor hN (1 : ℤ)).submatrix id ξ = -(1 - P) := by
    ext i i'
    have hrow : windowRow hN (ξ i') = G.X (windowCol hN i') := Fin.ext rfl
    simp only [Matrix.submatrix_apply, id, windowMinor, hrow, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.one_apply, P, Matrix.of_apply, hstep, Equiv.symm_apply_eq, neg_sub,
      jumpMatrix, strandVec, one_pow]
    have hne : G.O (windowCol hN i) ≠ G.X (windowCol hN i) := G.O_ne_X _
    have hii : i = i' ↔ G.X (windowCol hN i') = G.X (windowCol hN i) := by
      rw [G.X.injective.eq_iff]
      simp [windowCol, Fin.ext_iff, eq_comm]
    rw [show ((windowCol hN i : Fin N) : ℕ) + 1 = ((windowCol hN i : Fin N) : ℕ) + 1 from rfl,
      rowsBefore_succ]
    simp only [hii, Finset.mem_insert, Finset.mem_erase, eq_comm (a := G.O (windowCol hN i))]
    by_cases h1 : G.X (windowCol hN i') = G.O (windowCol hN i)
    · simp [h1, hne, G.O_notMem_rowsBefore]
    · by_cases h2 : G.X (windowCol hN i') = G.X (windowCol hN i)
      · simp [h2, hne.symm, G.X_mem_rowsBefore]
      · simp [h1, h2]
  -- the step between the columns of the window is nilpotent
  choose T hT using fun i => hreach (windowCol hN i)
  have hpow : ∀ t i i', (P ^ t) i i' ≠ 0 →
      (∀ s ≤ t, n ≤ ((G.next ^ s) (windowCol hN i) : ℕ)) ∧
        (G.next ^ t) (windowCol hN i) = windowCol hN i' := by
    intro t
    induction t with
    | zero =>
      intro i i' h
      have hii : i = i' := by
        by_contra hne
        simp [hne] at h
      subst hii
      exact ⟨fun s hs => by simp [Nat.le_zero.1 hs, windowCol], rfl⟩
    | succ t ih =>
      intro i i' h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := ih i b (left_ne_zero_of_mul hb)
      have h3 : G.next (windowCol hN b) = windowCol hN i' := by
        by_contra hne
        simp [P, hne] at hb
      have h4 : (G.next ^ (t + 1)) (windowCol hN i) = windowCol hN i' := by
        rw [pow_succ', Equiv.Perm.mul_apply, h2, h3]
      refine ⟨fun s hs => ?_, h4⟩
      rcases Nat.lt_or_eq_of_le hs with hs | rfl
      · exact h1 s (Nat.lt_succ_iff.1 hs)
      · rw [h4]; simp [windowCol]
  have hnil : IsNilpotent P := by
    refine ⟨univ.sup T, Matrix.ext fun i i' => ?_⟩
    by_contra h
    exact absurd ((hpow _ i i' h).1 (T i) (le_sup (mem_univ i))) (not_le.2 (hT i))
  have hu : IsUnit ((G.windowMinor hN (1 : ℤ)).submatrix id ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hsub ▸ hnil.isUnit_one_sub.neg)
  rw [Matrix.det_permute'] at hu
  exact isUnit_of_mul_isUnit_right hu

/-! ### The Burau matrix of the window -/

/-- The word of the crossings made in the first `j` columns from the column `n` on. -/
def windowWord (n j : ℕ) : List (Fin (G.braidStrands - 1) × Bool) :=
  (((List.finRange N).drop n).take j).flatMap G.columnWord

include hN in
/-- The labels of the rows after `j` columns of the window. -/
theorem strandIncl_mulVec_timeMat_windowWord (u : Rˣ) {j : ℕ} (hj : j ≤ k)
    (v : Fin G.braidStrands → R) (r : Fin N) :
    (G.strandIncl R (n + j)).mulVec ((timeMat u (G.windowWord n j)).mulVec v) r =
      if r ∈ G.rowsBefore (n + j) then
        (Matrix.updateProd (fun j => G.jumpDiag R (n + j)) (fun j => G.jumpCol R (n + j))
          (fun j => G.jumpRow u (n + j)) j).mulVec ((G.strandIncl R n).mulVec v) r
      else 0 := by
  induction j generalizing r with
  | zero =>
    have h : G.windowWord n 0 = [] := rfl
    rw [h, timeMat_nil, Matrix.one_mulVec, Matrix.updateProd, Matrix.one_mulVec, add_zero]
    split_ifs with hr
    · rfl
    · exact G.strandIncl_mulVec_of_notMem hr v
  | succ j ih =>
    have hj' : n + j < N := by omega
    have hw : G.windowWord n (j + 1) = G.windowWord n j ++ G.columnWord ⟨n + j, hj'⟩ := by
      unfold windowWord
      have h : ((List.finRange N).drop n)[j]? = some ⟨n + j, hj'⟩ := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by simpa using hj'),
          List.getElem_finRange]
        rfl
      rw [List.take_add_one, List.flatMap_append, h]
      simp
    have h1 := G.strandIncl_mulVec_timeMat_mulVec u ⟨n + j, hj'⟩
      ((timeMat u (G.windowWord n j)).mulVec v) r
    have h2 : (G.strandIncl R (n + j)).mulVec ((timeMat u (G.windowWord n j)).mulVec v) =
        fun s => if s ∈ G.rowsBefore (n + j) then
          (Matrix.updateProd (fun j => G.jumpDiag R (n + j)) (fun j => G.jumpCol R (n + j))
            (fun j => G.jumpRow u (n + j)) j).mulVec ((G.strandIncl R n).mulVec v) s
        else 0 := funext fun s => ih (Nat.le_of_succ_le hj) s
    simp only at h1
    rw [hw, timeMat_append, ← Matrix.mulVec_mulVec, ← add_assoc, h1, h2]
    by_cases hr : r ∈ G.rowsBefore (n + j + 1)
    · rw [if_pos hr, if_pos hr]
      have h3 := G.jumpUpdate_mulVec_ite u ⟨n + j, hj'⟩
        ((Matrix.updateProd (fun j => G.jumpDiag R (n + j)) (fun j => G.jumpCol R (n + j))
          (fun j => G.jumpRow u (n + j)) j).mulVec ((G.strandIncl R n).mulVec v)) (r := r) hr
      simp only at h3
      rw [h3, Matrix.updateProd, ← Matrix.mulVec_mulVec]
    · rw [if_neg hr, if_neg hr]

include hN in
/-- The diagonal parts of some updates of the window, in the row of the `O` of a column. -/
theorem updateDiag_window_O {a b : ℕ} (hb : b ≤ k) (c : Fin N) :
    Matrix.updateDiag (fun j => G.jumpDiag R (n + j)) a b (G.O c) =
      if n + a ≤ (c : ℕ) ∧ (c : ℕ) < n + b then 0 else 1 := by
  rw [← G.updateDiag_jumpDiag_O (R := R) (a := n + a) (b := n + b) (by omega) c]
  unfold Matrix.updateDiag
  rw [add_comm n a, add_comm n b, ← Finset.prod_Ico_add' (fun j => G.jumpDiag R j (G.O c)) a b n]
  exact Finset.prod_congr rfl fun j _ => by rw [add_comm]

/-- Reading a row off the labels of the strands. -/
theorem mul_strandIncl_apply {ι : Type*} {c : ℕ} (hc : c ≤ N) (A : Matrix ι (Fin N) R) (a : ι)
    {r : Fin N} (hr : r ∈ G.rowsBefore c) :
    (A * G.strandIncl R c) a ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩ = A a r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp [strandIncl, hr]
  · intro s _ hs
    simp only [strandIncl, Matrix.of_apply]
    rw [if_neg, mul_zero]
    exact fun h => hs (G.eq_of_rankBefore_eq h.1 hr h.2)
  · exact fun h => absurd (mem_univ _) h

/-- The labels of the strands before the first column, by the rows. -/
theorem strandIncl_zero_apply (r : Fin N) (a : Fin G.braidStrands) :
    G.strandIncl R 0 r a = if r = G.strandRow a then 1 else 0 := by
  simp only [strandIncl, Matrix.of_apply]
  refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
  · exact G.eq_of_rankBefore_eq h.1 (G.strandRow_mem a) (h.2.trans (G.rankBefore_strandRow a).symm)
  · rintro rfl
    exact ⟨G.strandRow_mem a, G.rankBefore_strandRow a⟩

/-- The marks of a window are as in a cut braid: the highest rows are met before the first
column, not before the window, and the window has their `O`s; the lower rows met before the
first column are met before the window; the rows of the `O`s before the window are met there and
not before the first column. -/
structure IsCutWindow (n k : ℕ) : Prop where
  /-- The rows above the window. -/
  high : ∀ r : Fin N, k ≤ (r : ℕ) →
    r ∈ G.rowsBefore 0 ∧ r ∉ G.rowsBefore n ∧ n ≤ (G.O.symm r : ℕ)
  /-- The rows of the window. -/
  low : ∀ r : Fin N, (r : ℕ) < k → r ∈ G.rowsBefore 0 → r ∈ G.rowsBefore n
  /-- The columns before the window. -/
  start : ∀ c : Fin N, (c : ℕ) < n → G.O c ∈ G.rowsBefore n ∧ G.O c ∉ G.rowsBefore 0

include hN in
/-- **The window minor and the Burau matrix of the window.** -/
theorem exists_sign_det_sub_timeMat (h : G.IsCutWindow n k) (u : Rˣ) :
    ∃ ε : ℤˣ, ((G.strandIncl R 0).transpose * G.strandIncl R n -
        timeMat u (G.windowWord n k)).det = (ε : ℤ) •
      ((∏ i : Fin k, ((u⁻¹ : Rˣ) : R) ^
          G.rankBefore (windowCol hN i + 1) (G.O (windowCol hN i))) *
        (G.windowMinor hN (u : R)).det) := by
  classical
  set d := fun j => G.jumpDiag R (n + j) with hd
  set c := fun j => G.jumpCol R (n + j) with hc
  set f := fun j => G.jumpRow u (n + j) with hf
  set ι₀ := G.strandIncl R 0 with hι₀
  set ιn := G.strandIncl R n with hιn
  set Γ := Matrix.updateRead k d c f
  set Θ := Matrix.updateInit k d f
  set Λ := Matrix.updateLower k d c f
  set Ξ := Matrix.updateWrite k d c
  set Dn : Matrix (Fin N) (Fin N) R :=
    Matrix.diagonal fun r => if r ∈ G.rowsBefore n then 1 else 0
  have hnN : n ≤ N := by omega
  -- the Burau matrix of the window
  have hP : timeMat u (G.windowWord n k) = ι₀.transpose * Ξ * Γ * ιn := by
    have h0 := G.strandIncl_transpose_mul_strandIncl (R := R) (Nat.zero_le N)
    have hall : ι₀ * timeMat u (G.windowWord n k) =
        Matrix.diagonal (fun r => if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
          Matrix.updateProd d c f k * ιn := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
      funext r
      have h' := G.strandIncl_mulVec_timeMat_windowWord hN u le_rfl v r
      rw [hN, G.strandIncl_grid, G.rowsBefore_grid] at h'
      rw [← Matrix.mulVec_mulVec, h', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal]
      split_ifs <;> simp [hd, hc, hf, hιn]
    have hzero : ι₀.transpose * Matrix.diagonal (Matrix.updateDiag d 0 k) = 0 := by
      ext a r
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, hι₀, strandIncl_zero_apply]
      show _ = (0 : R)
      split_ifs with hr
      · obtain ⟨i, rfl⟩ := G.O.surjective r
        have hi : n ≤ (i : ℕ) := by
          by_contra hlt
          exact (h.start i (not_le.1 hlt)).2 (hr ▸ G.strandRow_mem a)
        rw [one_mul, hd, G.updateDiag_window_O hN le_rfl, if_pos ⟨hi, by omega⟩]
      · rw [zero_mul]
    calc timeMat u (G.windowWord n k) = ι₀.transpose * ι₀ * timeMat u (G.windowWord n k) := by
          rw [h0, Matrix.one_mul]
      _ = ι₀.transpose * ι₀ * ι₀.transpose * Matrix.updateProd d c f k * ιn := by
          rw [Matrix.mul_assoc, hall, ← G.strandIncl_mul_transpose (Nat.zero_le N)]
          simp only [hι₀, Matrix.mul_assoc]
      _ = _ := by
          rw [h0, Matrix.one_mul, Matrix.updateProd_eq, Matrix.mul_add, hzero, zero_add]
          simp only [Matrix.mul_assoc]; rfl
  -- the bordered matrix
  let Big := Matrix.fromBlocks (1 - Λ - Θ * Dn * Ξ) (Θ * ιn)
    (ι₀.transpose * (1 - Dn) * Ξ) (ι₀.transpose * ιn)
  have hBig : Big.det = (ι₀.transpose * ιn - timeMat u (G.windowWord n k)).det := by
    have hΓ : (1 - Λ) * Γ = Θ := by
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
      exact Matrix.updateRead_eq k d c f
    have h1 : Big = Matrix.fromBlocks (1 - Λ) 0 (ι₀.transpose * Ξ) 1 *
        Matrix.fromBlocks 1 (Γ * ιn) 0
          (ι₀.transpose * ιn - ι₀.transpose * Ξ * (Γ * ιn)) *
        Matrix.fromBlocks 1 0 (-(ιn.transpose * Ξ)) 1 := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, add_zero,
        zero_add, ← Matrix.mul_assoc (1 - Λ) Γ, hΓ, add_sub_cancel, Big, Matrix.mul_neg]
      have hDn : Dn = ιn * ιn.transpose := (G.strandIncl_mul_transpose hnN).symm
      rw [hDn, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, ← sub_eq_add_neg]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one_sub_updateLower,
      hP]
    simp [Matrix.mul_assoc]
  rw [← hBig]
  -- every row of the window among the columns
  let src : Fin k ⊕ Fin G.braidStrands → Fin N := Sum.elim (windowRow hN) G.strandRow
  have hmid : ∀ x, ¬ (n ≤ (G.O.symm (src x) : ℕ) ∧ (x.isLeft ∨ k ≤ (src x : ℕ))) →
      src x ∈ G.rowsBefore n := by
    rintro (j | a) hx
    · simp only [Sum.isLeft_inl, true_or, and_true, not_le] at hx
      simpa [src] using (h.start _ hx).1
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or, not_and, not_le] at hx
      refine h.low _ ?_ (G.strandRow_mem a)
      by_contra hk
      exact absurd (hx (h.high _ (not_lt.1 hk)).2.2) hk
  have hlt : ∀ x, n ≤ (G.O.symm (src x) : ℕ) → (G.O.symm (src x) : ℕ) - n < k := fun x hx => by
    have := (G.O.symm (src x)).isLt
    omega
  let π₀ : Fin k ⊕ Fin G.braidStrands → Fin k ⊕ Fin G.braidStrands := fun x =>
    if hx : n ≤ (G.O.symm (src x) : ℕ) ∧ (x.isLeft ∨ k ≤ (src x : ℕ)) then
      .inl ⟨(G.O.symm (src x) : ℕ) - n, hlt x hx.1⟩
    else .inr ⟨G.rankBefore n (src x), G.rankBefore_lt hnN (hmid x hx)⟩
  have hπ : Function.Injective π₀ := by
    intro x y hxy
    have hsrc : src x = src y := by
      simp only [π₀] at hxy
      split_ifs at hxy with hx hy hy
      · have := congrArg Fin.val (Sum.inl.inj hxy)
        exact G.O.symm.injective (Fin.ext (by simp only at this; omega))
      · exact G.eq_of_rankBefore_eq (hmid x hx) (hmid y hy)
          (congrArg Fin.val (Sum.inr.inj hxy))
    rcases x with j | a <;> rcases y with j' | a' <;> simp only [src, Sum.elim_inl,
      Sum.elim_inr] at hsrc
    · exact congrArg _ (Fin.ext (congrArg Fin.val hsrc :))
    · exfalso
      have hm := hsrc ▸ G.strandRow_mem a'
      have hc : n ≤ (G.O.symm (windowRow hN j) : ℕ) := by
        by_contra hlt'
        exact (h.start _ (not_le.1 hlt')).2 (by simpa using hm)
      have hk : ¬ k ≤ (G.strandRow a' : ℕ) := by rw [← hsrc]; simp [windowRow]
      simp [π₀, src, hc, hk] at hxy
    · exfalso
      have hm := hsrc.symm ▸ G.strandRow_mem a
      have hc : n ≤ (G.O.symm (windowRow hN j') : ℕ) := by
        by_contra hlt'
        exact (h.start _ (not_le.1 hlt')).2 (by simpa using hm)
      have hk : ¬ k ≤ (G.strandRow a : ℕ) := by rw [hsrc]; simp [windowRow]
      simp [π₀, src, hc, hk] at hxy
    · have := congrArg (G.rankBefore 0) hsrc
      rw [G.rankBefore_strandRow, G.rankBefore_strandRow] at this
      exact congrArg _ (Fin.ext this)
  let π : Equiv.Perm (Fin k ⊕ Fin G.braidStrands) :=
    Equiv.ofBijective π₀ (Finite.injective_iff_bijective.1 hπ)
  -- the columns written in the window
  have hΞ : ∀ (r : Fin N) (i : Fin k), Ξ r i = if r = G.O (windowCol hN i) then 1 else 0 := by
    intro r i
    show Matrix.updateDiag d (i + 1) k r * c i r = _
    have hi : n + (i : ℕ) < N := by omega
    simp only [hc, jumpCol, dif_pos hi]
    rw [show (⟨n + (i : ℕ), hi⟩ : Fin N) = windowCol hN i from rfl]
    by_cases hr : r = G.O (windowCol hN i)
    · rw [if_pos hr, hr, hd, G.updateDiag_window_O hN le_rfl,
        if_neg (by simp [windowCol])]
      exact one_mul 1
    · rw [if_neg hr, mul_zero]
  have hmulΞ : ∀ {ι : Type} (A : Matrix ι (Fin N) R) (a : ι) (i : Fin k),
      (A * Ξ) a i = A a (G.O (windowCol hN i)) := fun A a i => by
    simp [Matrix.mul_apply, hΞ]
  have hcol : ∀ x, ∀ hx : n ≤ (G.O.symm (src x) : ℕ),
      G.O (windowCol hN ⟨(G.O.symm (src x) : ℕ) - n, hlt x hx⟩) = src x := fun x hx => by
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by simp [windowCol]; omega)
  let s : Fin k → R := fun j => if n ≤ (G.O.symm (windowRow hN j) : ℕ) then 1 else -1
  let C : Matrix (Fin k) (Fin k) R := Matrix.of fun a j => ((u⁻¹ : Rˣ) : R) ^
      G.rankBefore (windowCol hN a + 1) (G.O (windowCol hN a)) *
        G.windowMinor hN (u : R) a j * s j
  -- the scaled jump rows
  have hrowC : ∀ (a : Fin k) (r : Fin N), f a r =
      (if r = G.O (windowCol hN a) then 1 else 0) - ((u⁻¹ : Rˣ) : R) ^
        G.rankBefore (windowCol hN a + 1) (G.O (windowCol hN a)) *
        G.jumpMatrix (u : R) (windowCol hN a) r := fun a r => by
    have ha : n + (a : ℕ) < N := by omega
    simp only [hf, jumpRow, dif_pos ha]
    rfl
  have hperm : Big.submatrix id π = Matrix.fromBlocks C
      (Big.submatrix Sum.inl (π ∘ Sum.inr)) 0 1 := by
    ext x y
    rcases x with a | a <;> rcases y with j | b
    · show Big (.inl a) (π₀ (.inl j)) = C a j
      simp only [C, Matrix.of_apply, s, windowMinor, Matrix.submatrix_apply]
      by_cases hj : n ≤ (G.O.symm (windowRow hN j) : ℕ)
      · rw [if_pos hj, show π₀ (.inl j) = .inl ⟨_, hlt (.inl j) hj⟩ from dif_pos ⟨hj, Or.inl rfl⟩]
        have hr := hcol (.inl j) hj
        simp only [src, Sum.elim_inl] at hr
        set i : Fin k := ⟨(G.O.symm (windowRow hN j) : ℕ) - n, hlt (.inl j) hj⟩
        show ((1 : Matrix (Fin k) (Fin k) R) - Λ - Θ * Dn * Ξ) a i = _
        rw [Matrix.sub_apply, Matrix.sub_apply, hmulΞ, Matrix.mul_diagonal, hr, mul_one]
        have hlow : Λ a i = if i < a then f a (windowRow hN j) else 0 := by
          show (if i < a then _ else 0) = _
          split_ifs with hia
          · rw [Finset.sum_eq_single (windowRow hN j)]
            · have hia' : (i : ℕ) < (a : ℕ) := hia
              rw [← hr, hd, G.updateDiag_window_O hN a.isLt.le, hc]
              simp [jumpCol, windowCol, show n + (i : ℕ) < N by omega]
            · intro t _ ht
              rw [← hr] at ht
              simp only [hc, jumpCol, dif_pos (show n + (i : ℕ) < N by omega)]
              rw [if_neg (by exact ht), mul_zero, mul_zero]
            · exact fun h => absurd (mem_univ _) h
          · rfl
        have hθ : Θ a (windowRow hN j) = f a (windowRow hN j) * if i < a then 0 else 1 := by
          show f a _ * Matrix.updateDiag d 0 a _ = _
          rw [← hr, hd, G.updateDiag_window_O hN a.isLt.le]
          congr 1
          simp only [windowCol, Fin.lt_def, i]
          refine if_congr ⟨fun h' => ?_, fun h' => ⟨?_, ?_⟩⟩ rfl rfl <;> omega
        rw [hlow, hθ, Matrix.one_apply]
        have hone : (if a = i then (1 : R) else 0) =
            if windowRow hN j = G.O (windowCol hN a) then 1 else 0 := by
          simp only [← hr, G.O.injective.eq_iff]
          simp [windowCol, Fin.ext_iff, eq_comm]
        rw [hone]
        have hf' := hrowC a (windowRow hN j)
        by_cases hia : i < a
        · simp only [hia, ↓reduceIte, mul_zero, zero_mul, sub_zero]
          linear_combination (-1 : R) * hf'
        · simp only [hia, ↓reduceIte, mul_one, sub_zero]
          by_cases hmem : windowRow hN j ∈ G.rowsBefore n
          · simp only [hmem, ↓reduceIte, mul_one]
            linear_combination (-1 : R) * hf'
          · have h0 : f a (windowRow hN j) = 0 := by
              refine G.jumpRow_of_notMem u ⟨n + a, by omega⟩ fun hm => hmem ?_
              refine h.low _ j.isLt (G.mem_rowsBefore_zero_of_le hm ?_)
              simp only [i, Fin.lt_def] at hia
              simp only
              omega
            simp only [hmem, ↓reduceIte, mul_zero, sub_zero]
            rw [h0] at hf'
            linear_combination (-1 : R) * hf'
      · have hm : windowRow hN j ∈ G.rowsBefore n := by
          simpa using (h.start _ (not_le.1 hj)).1
        rw [if_neg hj, show π₀ (.inl j) = .inr ⟨_, G.rankBefore_lt hnN hm⟩ from
          dif_neg fun h => hj h.1]
        show (Θ * ιn) a ⟨_, _⟩ = _
        rw [G.mul_strandIncl_apply hnN Θ a hm]
        show f a _ * Matrix.updateDiag d 0 a _ = _
        have hd1 : Matrix.updateDiag d 0 a (windowRow hN j) = 1 := by
          rw [← G.O.apply_symm_apply (windowRow hN j), hd, G.updateDiag_window_O hN a.isLt.le,
            if_neg]
          omega
        rw [hd1, hrowC, if_neg]
        · ring
        · intro e
          have := congrArg (fun x => (G.O.symm x : ℕ)) e
          simp [windowCol] at this
          omega
    · rfl
    · show Big (.inr a) (π₀ (.inl j)) = 0
      by_cases hj : n ≤ (G.O.symm (windowRow hN j) : ℕ)
      · rw [show π₀ (.inl j) = .inl ⟨_, hlt (.inl j) hj⟩ from dif_pos ⟨hj, Or.inl rfl⟩]
        have hr := hcol (.inl j) hj
        simp only [src, Sum.elim_inl] at hr
        show (ι₀.transpose * ((1 : Matrix (Fin N) (Fin N) R) - Dn) * Ξ) a _ = 0
        rw [hmulΞ, hcol (.inl j) hj, ← Matrix.diagonal_one, Matrix.diagonal_sub,
          Matrix.mul_diagonal, Matrix.transpose_apply, hι₀, strandIncl_zero_apply]
        simp only [src, Sum.elim_inl]
        by_cases e : windowRow hN j = G.strandRow a
        · have := h.low _ j.isLt (e ▸ G.strandRow_mem a)
          simp [this]
        · simp [e]
      · have hm : windowRow hN j ∈ G.rowsBefore n := by
          simpa using (h.start _ (not_le.1 hj)).1
        rw [show π₀ (.inl j) = .inr ⟨_, G.rankBefore_lt hnN hm⟩ from dif_neg fun h => hj h.1]
        show (ι₀.transpose * ιn) a ⟨_, _⟩ = 0
        rw [G.mul_strandIncl_apply hnN _ a hm, Matrix.transpose_apply, hι₀, strandIncl_zero_apply,
          if_neg]
        intro e
        exact (h.start _ (not_le.1 hj)).2 (by simpa [← e] using e ▸ G.strandRow_mem a)
    · show Big (.inr a) (π₀ (.inr b)) = (1 : Matrix _ _ R) a b
      have hab : (G.strandRow b = G.strandRow a) ↔ a = b := ⟨fun e => Fin.ext (by
        rw [← G.rankBefore_strandRow a, ← G.rankBefore_strandRow b, e]), fun e => e ▸ rfl⟩
      by_cases hb : n ≤ (G.O.symm (G.strandRow b) : ℕ) ∧ k ≤ (G.strandRow b : ℕ)
      · rw [show π₀ (.inr b) = .inl ⟨_, hlt (.inr b) hb.1⟩ from dif_pos ⟨hb.1, Or.inr hb.2⟩]
        have hr := hcol (.inr b) hb.1
        simp only [src, Sum.elim_inr] at hr
        show (ι₀.transpose * ((1 : Matrix (Fin N) (Fin N) R) - Dn) * Ξ) a _ = _
        rw [hmulΞ, hcol (.inr b) hb.1, ← Matrix.diagonal_one, Matrix.diagonal_sub,
          Matrix.mul_diagonal, Matrix.transpose_apply, hι₀, strandIncl_zero_apply]
        simp only [src, Sum.elim_inr]
        rw [Matrix.one_apply]
        simp [hab, (h.high _ hb.2).2.1]
      · have hm : G.strandRow b ∈ G.rowsBefore n := by
          simpa [src] using hmid (.inr b) (by simpa [src] using hb)
        rw [show π₀ (.inr b) = .inr ⟨_, G.rankBefore_lt hnN hm⟩ from
          dif_neg fun h' => hb ⟨h'.1, by simpa [src] using h'.2⟩]
        show (ι₀.transpose * ιn) a ⟨_, _⟩ = _
        rw [G.mul_strandIncl_apply hnN _ a hm, Matrix.transpose_apply, hι₀, strandIncl_zero_apply,
          Matrix.one_apply]
        simp [hab]
  have hdet : Big.det * ((Equiv.Perm.sign π : ℤˣ) : ℤ) = C.det := by
    have := congrArg Matrix.det hperm
    rw [Matrix.det_permute', Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at this
    rw [← this]
    ring
  have hC : C.det = (∏ i : Fin k, ((u⁻¹ : Rˣ) : R) ^
      G.rankBefore (windowCol hN i + 1) (G.O (windowCol hN i))) *
        (G.windowMinor hN (u : R)).det * ∏ j, s j := by
    have : C = Matrix.diagonal (fun a => ((u⁻¹ : Rˣ) : R) ^
        G.rankBefore (windowCol hN a + 1) (G.O (windowCol hN a))) * G.windowMinor hN (u : R) *
        Matrix.diagonal s := by
      ext a j
      simp [C, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  let σ : ℤˣ := ∏ j : Fin k, if n ≤ (G.O.symm (windowRow hN j) : ℕ) then 1 else -1
  have hσ : ∏ j, s j = ((σ : ℤ) : R) := by
    simp only [σ, s, Units.coe_prod, Int.cast_prod]
    exact prod_congr rfl fun j _ => by split_ifs <;> simp
  refine ⟨Equiv.Perm.sign π * σ, ?_⟩
  rw [zsmul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
    simp only [hs, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      one_mul, neg_mul] at hdet ⊢
  · rw [hdet, hC, hσ]
    ring
  · rw [← neg_neg Big.det, hdet, hC, hσ]
    ring

end Grid.Diagram
