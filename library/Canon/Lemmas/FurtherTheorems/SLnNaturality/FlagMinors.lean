/-
Minors of a quantum matrix in nested columns commute up to powers of the parameter.
-/
import Canon.Lemmas.QuantumMatrix.DetCentral
import Canon.Lemmas.QuantumMatrix.Reversal
import Mathlib.Data.Matrix.Basic

/-!
# Minors of a quantum matrix that quasi-commute

A quantum minor commutes with the entries in its rows and columns.  With an entry of one of its
columns and of a row above or below all its rows it commutes up to the parameter.  So two minors
commute up to a power of the parameter if the columns of one are columns of the other and the rows
of the other are consecutive, and the power only depends on the rows.

## Main results

* `FurtherTheorems.SLnNaturality.qdet_mul_of_lt`, `FurtherTheorems.SLnNaturality.qdet_mul_of_gt`: the
  entries above and below.
* `FurtherTheorems.SLnNaturality.exists_flagMinor_mul_flagMinor`: the minors.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Matrix QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {q : Rˣ}
  {X : Fin n → Fin n → B}

/-- Reversing rows and columns gives a quantum matrix for the inverse parameter. -/
theorem isQMatrix_rev (hX : IsQMatrix q X) : IsQMatrix q⁻¹ fun i j => X i.rev j.rev := by
  have inv : ∀ {a b : B}, a = (q : R) • b → b = ((q⁻¹ : Rˣ) : R) • a := fun h => by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  refine ⟨fun i k l hkl => inv (hX.row i.rev (Fin.rev_lt_rev.2 hkl)),
    fun i j k hij => inv (hX.col (Fin.rev_lt_rev.2 hij) k.rev),
    fun i j k l hij hkl => (hX.anti (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hkl)).symm,
    fun i j k l hij hkl => ?_⟩
  rw [hX.diag (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hkl), inv_inv,
    hX.anti (Fin.rev_lt_rev.2 hij) (Fin.rev_lt_rev.2 hkl), add_assoc, ← add_smul]
  simp

/-- **An entry above a minor** commutes with it up to the parameter: put the row of the entry on
top, and in front a column that is zero below this row. -/
theorem qdet_mul_of_lt (hX : IsQMatrix q X) {m : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) {a : Fin n} (ha : ∀ r, a < f r) (b : Fin m) :
    qdet q (fun i j => X (f i) (g j)) * X a (g b) =
      (q : R) • (X a (g b) * qdet q fun i j => X (f i) (g j)) := by
  let s : B →ₐ[R] Matrix (Fin 2) (Fin 2) B := scalarAlgHom (Fin 2) R
  let e : B → Matrix (Fin 2) (Fin 2) B := fun x => single 1 0 x
  let t : Matrix (Fin 2) (Fin 2) B := diagonal ![1, algebraMap R B ((q⁻¹ : Rˣ) : R)]
  have hse : ∀ x y, s x * e y = e (x * y) := fun x y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, e]
  have hes : ∀ x y, e x * s y = e (x * y) := fun x y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, e, Matrix.mul_apply]
  have hee : ∀ x y, e x * e y = 0 := fun x y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have hte : ∀ x, t * e x = ((q⁻¹ : Rˣ) : R) • e x := fun x => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, e, Algebra.smul_def]
  have het : ∀ x, e x * t = e x := fun x => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, e]
  have hts : ∀ x, t * s x = s x * t := fun x => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, s, Algebra.commutes]
  let Y : Fin (m + 1) → Fin (m + 1) → Matrix (Fin 2) (Fin 2) B :=
    Fin.cons (Fin.cons t fun j => e (X a (g j))) fun i => Fin.cons 0 fun j => s (X (f i) (g j))
  have e_smul : ∀ (r : R) x, e (r • x) = r • e x := fun r x => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have hY : IsQMatrix q Y := by
    refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
      fun i j k l hij hkl => ?_⟩
    · cases l using Fin.cases with
      | zero => exact absurd hkl (Fin.not_lt_zero _)
      | succ l =>
      cases i using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero =>
          simp only [Y, Fin.cons_zero, Fin.cons_succ, het, hte, smul_smul, Units.mul_inv, one_smul]
        | succ k => simp only [Y, Fin.cons_zero, Fin.cons_succ, hee, smul_zero]
      | succ i =>
        cases k using Fin.cases with
        | zero => simp only [Y, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, smul_zero]
        | succ k =>
          simp only [Y, Fin.cons_succ, ← map_mul, ← map_smul]
          rw [hX.row _ (hg (Fin.succ_lt_succ_iff.1 hkl))]
    · cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
      cases k using Fin.cases with
      | zero => simp only [Y, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, smul_zero]
      | succ k =>
      cases i using Fin.cases with
      | zero =>
        simp only [Y, Fin.cons_zero, Fin.cons_succ, hse, hes, ← e_smul]
        rw [hX.col (ha j)]
      | succ i =>
        simp only [Y, Fin.cons_succ, ← map_mul, ← map_smul]
        rw [hX.col (hf (Fin.succ_lt_succ_iff.1 hij))]
    · cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
      cases l using Fin.cases with
      | zero => exact absurd hkl (Fin.not_lt_zero _)
      | succ l =>
      cases k using Fin.cases with
      | zero => simp only [Y, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul]
      | succ k =>
      cases i using Fin.cases with
      | zero =>
        simp only [Y, Fin.cons_zero, Fin.cons_succ, hse, hes]
        rw [hX.anti (ha j) (hg (Fin.succ_lt_succ_iff.1 hkl))]
      | succ i =>
        simp only [Y, Fin.cons_succ, ← map_mul]
        rw [hX.anti (hf (Fin.succ_lt_succ_iff.1 hij)) (hg (Fin.succ_lt_succ_iff.1 hkl))]
    · cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
      cases l using Fin.cases with
      | zero => exact absurd hkl (Fin.not_lt_zero _)
      | succ l =>
      cases i using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero =>
          simp only [Y, Fin.cons_zero, Fin.cons_succ, hts, mul_zero, smul_zero, add_zero]
        | succ k =>
          simp only [Y, Fin.cons_zero, Fin.cons_succ, hse, hes, ← e_smul, ← single_add, e]
          rw [hX.diag (ha j) (hg (Fin.succ_lt_succ_iff.1 hkl))]
      | succ i =>
        cases k using Fin.cases with
        | zero =>
          simp only [Y, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, smul_zero, add_zero]
        | succ k =>
          simp only [Y, Fin.cons_succ, ← map_mul, ← map_smul, ← map_add]
          rw [hX.diag (hf (Fin.succ_lt_succ_iff.1 hij)) (hg (Fin.succ_lt_succ_iff.1 hkl))]
  have hdet : qdet q Y = t * s (qdet q fun i j => X (f i) (g j)) := by
    rw [qdet_succ_column_zero, Fin.sum_univ_succ, map_qdet s]
    simp [Y]
  have h := (hY.qdet_commute 0 b.succ).eq
  have hY0 : Y 0 b.succ = e (X a (g b)) := by simp only [Y, Fin.cons_zero, Fin.cons_succ]
  rw [hdet, hY0, mul_assoc, hse, ← mul_assoc, het, hte, hes] at h
  have h' := congrFun (congrFun h 1) 0
  simp only [e, Matrix.smul_apply, single_apply_same] at h'
  rw [← h', smul_smul, Units.mul_inv, one_smul]

/-- **An entry below a minor** commutes with it up to the inverse parameter. -/
theorem qdet_mul_of_gt (hX : IsQMatrix q X) {m : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) {a : Fin n} (ha : ∀ r, f r < a) (b : Fin m) :
    qdet q (fun i j => X (f i) (g j)) * X a (g b) =
      ((q⁻¹ : Rˣ) : R) • (X a (g b) * qdet q fun i j => X (f i) (g j)) := by
  have hrev : ∀ {h : Fin m → Fin n}, StrictMono h → StrictMono fun r : Fin m => (h r.rev).rev :=
    fun hh _ _ hrs => Fin.rev_lt_rev.2 (hh (Fin.rev_lt_rev.2 hrs))
  have h := qdet_mul_of_lt (isQMatrix_rev hX) (hrev hf) (hrev hg) (a := a.rev)
    (fun r => Fin.rev_lt_rev.2 (ha r.rev)) b.rev
  simp only [Fin.rev_rev] at h
  rwa [(hX.submatrix hf hg).qdet_rev] at h

/-- An element that commutes with the entries of a matrix up to a unit for each row does so with the
quantum determinant up to the product of these units. -/
theorem mul_qdet_of_forall {m : ℕ} {Z : Fin m → Fin m → B} {y : B} {c : Fin m → Rˣ}
    (h : ∀ i j, y * Z i j = (c i : R) • (Z i j * y)) :
    y * qdet q Z = ((∏ i, c i : Rˣ) : R) • (qdet q Z * y) := by
  have hl : ∀ {k : ℕ} (x : Fin k → B) (d : Fin k → Rˣ), (∀ i, y * x i = (d i : R) • (x i * y)) →
      y * (List.ofFn x).prod = ((∏ i, d i : Rˣ) : R) • ((List.ofFn x).prod * y) := by
    intro k
    induction k with
    | zero => intro x d _; simp
    | succ k ih =>
      intro x d hx
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hx 0, smul_mul_assoc, mul_assoc,
        ih _ (fun i => d i.succ) fun i => hx i.succ, mul_smul_comm, smul_smul, Fin.prod_univ_succ,
        Units.val_mul, mul_assoc]
  rw [qdet, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, hl _ (fun a => c (σ a)) fun a => h _ _, Equiv.prod_comp σ c, smul_mul_assoc,
    smul_comm]

/-- The minor of the `k` rows from the row `i` on and of the last `k` columns. -/
def flagMinor (q : Rˣ) (X : Matrix (Fin n) (Fin n) B) {i k : ℕ} (h : i + k ≤ n) : B :=
  qdet q fun r c : Fin k => X ⟨i + r, by omega⟩ ⟨n - k + c, by omega⟩

/-- **Two minors of consecutive rows and of the last columns** commute up to a power of the
parameter that does not depend on the matrix. -/
theorem exists_flagMinor_mul_flagMinor (q : Rˣ) {i k i' k' : ℕ} (h : i + k ≤ n)
    (h' : i' + k' ≤ n) : ∃ c : Rˣ, ∀ X : Matrix (Fin n) (Fin n) B, IsQMatrix q X →
      flagMinor q X h * flagMinor q X h' = (c : R) • (flagMinor q X h' * flagMinor q X h) := by
  wlog hk : k' ≤ k generalizing i k i' k'
  · obtain ⟨c, hc⟩ := this h' h (by omega)
    refine ⟨c⁻¹, fun X hX => ?_⟩
    rw [hc X hX, smul_smul, Units.inv_mul, one_smul]
  let s : Fin k' → Rˣ := fun r => if i' + r < i then q else if i' + r < i + k then 1 else q⁻¹
  refine ⟨∏ r, s r, fun X hX => mul_qdet_of_forall fun r c => ?_⟩
  have hf : StrictMono fun r : Fin k => (⟨i + r, by omega⟩ : Fin n) :=
    fun _ _ hrs => Nat.add_lt_add_left hrs _
  have hg : StrictMono fun c : Fin k => (⟨n - k + c, by omega⟩ : Fin n) :=
    fun _ _ hrs => Nat.add_lt_add_left hrs _
  have hc : (⟨n - k' + c, by omega⟩ : Fin n) =
      ⟨n - k + (⟨k - k' + c, by omega⟩ : Fin k), by dsimp only; omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hc]
  simp only [s]
  split_ifs with h1 h2
  · exact qdet_mul_of_lt hX hf hg (a := ⟨i' + r, by omega⟩)
      (fun t => Fin.mk_lt_mk.2 (by omega)) ⟨k - k' + c, by omega⟩
  · have he : (⟨i' + r, by omega⟩ : Fin n) =
        ⟨i + (⟨i' + r - i, by omega⟩ : Fin k), by dsimp only; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [he, Units.val_one, one_smul]
    exact ((hX.submatrix hf hg).qdet_commute ⟨i' + r - i, by omega⟩ ⟨k - k' + c, by omega⟩).eq
  · exact qdet_mul_of_gt hX hf hg (a := ⟨i' + r, by omega⟩)
      (fun t => Fin.mk_lt_mk.2 (by omega)) ⟨k - k' + c, by omega⟩

end FurtherTheorems.SLnNaturality
