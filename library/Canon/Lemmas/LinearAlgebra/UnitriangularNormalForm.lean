/-
A normal form of invertible matrices for upper unitriangular factors on both sides.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Normal forms for `N \ GL_n / N`

Let `N` be the group of upper unitriangular complex matrices.  The lowest non-zero entry `t` of
the first column of an invertible matrix, in row `r`, clears by factors in `N` the rest of the
column and of the row, and depends on the double coset alone.  Recursion to the minor gives a
normal form, reached by factors in `N` that are smooth on all matrices once the normal form is
given, and constant along every path `γ` with `γ' = γ X + Y γ` for strictly upper triangular `X`
and `Y`, however irregular these are.

* `Matrix.exists_unitriangular_normalForm`: the normal form.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace Matrix

variable {l m n o : ℕ}

/-- The matrix that picks the coordinates in the range of `f`. -/
def pickMatrix (f : Fin n → Fin m) : Matrix (Fin m) (Fin n) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ).submatrix id f

/-- Multiplying by a picking matrix on the right selects columns. -/
theorem mul_pickMatrix (A : Matrix (Fin l) (Fin m) ℂ) (f : Fin n → Fin m) :
    A * pickMatrix f = A.submatrix id f := by
  ext i j
  simp [pickMatrix, mul_apply, one_apply]

/-- Multiplying by the transpose of a picking matrix on the left selects rows. -/
theorem transpose_pickMatrix_mul (f : Fin n → Fin m) (A : Matrix (Fin m) (Fin l) ℂ) :
    (pickMatrix f)ᵀ * A = A.submatrix f id := by
  ext i j
  simp [pickMatrix, mul_apply, one_apply]

/-- A row in the range of the picked coordinates. -/
theorem pickMatrix_mul_apply_self {f : Fin n → Fin m} (hf : Function.Injective f)
    (A : Matrix (Fin n) (Fin l) ℂ) (a : Fin n) (j : Fin l) :
    (pickMatrix f * A) (f a) j = A a j := by
  simp [pickMatrix, mul_apply, one_apply, hf.eq_iff]

/-- A row outside the range of the picked coordinates. -/
theorem pickMatrix_mul_apply_eq_zero {f : Fin n → Fin m} {i : Fin m} (hi : ∀ a, i ≠ f a)
    (A : Matrix (Fin n) (Fin l) ℂ) (j : Fin l) : (pickMatrix f * A) i j = 0 := by
  simp [pickMatrix, mul_apply, hi]

/-- A column in the range of the picked coordinates. -/
theorem mul_transpose_pickMatrix_apply_self {f : Fin n → Fin m} (hf : Function.Injective f)
    (A : Matrix (Fin l) (Fin n) ℂ) (i : Fin l) (b : Fin n) :
    (A * (pickMatrix f)ᵀ) i (f b) = A i b := by
  simp [pickMatrix, mul_apply, one_apply, hf.eq_iff]

/-- A column outside the range of the picked coordinates. -/
theorem mul_transpose_pickMatrix_apply_eq_zero {f : Fin n → Fin m} {j : Fin m}
    (hj : ∀ b, j ≠ f b) (A : Matrix (Fin l) (Fin n) ℂ) (i : Fin l) :
    (A * (pickMatrix f)ᵀ) i j = 0 := by
  simp [pickMatrix, mul_apply, fun b => (hj b).symm]

/-- The picked coordinates of a picking matrix. -/
theorem transpose_pickMatrix_mul_self {f : Fin n → Fin m} (hf : Function.Injective f) :
    (pickMatrix f)ᵀ * pickMatrix f = 1 := by
  rw [mul_pickMatrix]
  ext i j
  simp [pickMatrix, one_apply, hf.eq_iff]

/-- A linear map `A ↦ S A T` composed with a smooth map is smooth. -/
theorem contDiff_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix (Fin l) (Fin m) ℂ) (T : Matrix (Fin n) (Fin o) ℂ)
    {f : E → Matrix (Fin m) (Fin n) ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => S * f x * T :=
  (((mulRightLinearMap (Fin l) ℂ T).comp (mulLeftLinearMap (Fin n) ℂ S)).restrictScalars
    ℝ).toContinuousLinearMap.contDiff.comp hf

/-- A linear map `A ↦ S A T` composed with a curve. -/
theorem hasDerivWithinAt_mul_mul (S : Matrix (Fin l) (Fin m) ℂ) (T : Matrix (Fin n) (Fin o) ℂ)
    {γ : ℝ → Matrix (Fin m) (Fin n) ℂ} {D : Matrix (Fin m) (Fin n) ℂ} {s : Set ℝ} {u : ℝ}
    (h : HasDerivWithinAt γ D s u) :
    HasDerivWithinAt (fun v => S * γ v * T) (S * D * T) s u :=
  (((mulRightLinearMap (Fin l) ℂ T).comp (mulLeftLinearMap (Fin n) ℂ S)).restrictScalars
    ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u h

/-- An entry of a curve of matrices. -/
theorem hasDerivWithinAt_entry {γ : ℝ → Matrix (Fin m) (Fin n) ℂ} {D : Matrix (Fin m) (Fin n) ℂ}
    {s : Set ℝ} {u : ℝ} (h : HasDerivWithinAt γ D s u) (i : Fin m) (j : Fin n) :
    HasDerivWithinAt (fun v => γ v i j) (D i j) s u :=
  (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u h

/-- An upper triangular times a strictly upper triangular matrix is strictly upper triangular. -/
theorem upper_mul_strictUpper {A N : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, j < i → A i j = 0)
    (hN : ∀ i j, j ≤ i → N i j = 0) {i j : Fin n} (h : j ≤ i) : (A * N) i j = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hk | hk
  · rw [hA i k hk, zero_mul]
  · rw [hN k j (h.trans hk), mul_zero]

/-- A strictly upper triangular times an upper triangular matrix is strictly upper triangular. -/
theorem strictUpper_mul_upper {A N : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, j < i → A i j = 0)
    (hN : ∀ i j, j ≤ i → N i j = 0) {i j : Fin n} (h : j ≤ i) : (N * A) i j = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k i with hk | hk
  · rw [hN i k hk, zero_mul]
  · rw [hA k j (h.trans_lt hk), mul_zero]

/-- The part of the first column above the row `r`, divided by `t`, moved to the column `r`. -/
def columnPart (r : Fin (n + 1)) (t : ℂ) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  diagonal (fun i => if i < r then t⁻¹ else 0) * g * single 0 r 1

/-- The part of the row `r` right of the first column, divided by `t`, moved to the first row. -/
def rowPart (r : Fin (n + 1)) (t : ℂ) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  single 0 r 1 * g * diagonal (fun j => if j = 0 then 0 else t⁻¹)

variable (r : Fin (n + 1)) (t : ℂ) (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The entries of the column part. -/
theorem columnPart_apply (i j : Fin (n + 1)) :
    columnPart r t g i j = if j = r ∧ i < r then t⁻¹ * g i 0 else 0 := by
  rw [columnPart]
  rcases eq_or_ne j r with rfl | hj
  · rw [mul_single_apply_same, diagonal_mul]
    split_ifs <;> simp_all
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj]
    simp [hj]

/-- The entries of the row part. -/
theorem rowPart_apply (i j : Fin (n + 1)) :
    rowPart r t g i j = if i = 0 ∧ j ≠ 0 then t⁻¹ * g r j else 0 := by
  rw [rowPart, mul_diagonal]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [single_mul_apply_same]
    split_ifs <;> simp_all [mul_comm]
  · rw [single_mul_apply_of_ne _ _ _ _ _ hi]
    simp [hi]

/-- The column part is strictly upper triangular. -/
theorem columnPart_apply_eq_zero (i j : Fin (n + 1)) (h : j ≤ i) : columnPart r t g i j = 0 := by
  rw [columnPart_apply, if_neg]
  rintro ⟨rfl, hlt⟩
  exact absurd hlt h.not_gt

/-- The row part is strictly upper triangular. -/
theorem rowPart_apply_eq_zero (i j : Fin (n + 1)) (h : j ≤ i) : rowPart r t g i j = 0 := by
  rw [rowPart_apply, if_neg]
  rintro ⟨rfl, hj⟩
  exact hj (le_antisymm h (Fin.zero_le j))

/-- The column part has square zero. -/
theorem columnPart_mul_self : columnPart r t g * columnPart r t g = 0 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_zero, zero_apply]
  intro k _
  rcases eq_or_ne k r with rfl | hk
  · rw [columnPart_apply _ _ _ k j, if_neg fun h => lt_irrefl _ h.2, mul_zero]
  · rw [columnPart_apply _ _ _ i k, if_neg fun h => hk h.1, zero_mul]

/-- The row part has square zero. -/
theorem rowPart_mul_self : rowPart r t g * rowPart r t g = 0 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_zero, zero_apply]
  intro k _
  rcases eq_or_ne k 0 with rfl | hk
  · rw [rowPart_apply _ _ _ i 0, if_neg fun h => h.2 rfl, zero_mul]
  · rw [rowPart_apply _ _ _ k j, if_neg fun h => hk h.1, mul_zero]

/-- The matrix with first column and row `r` cleared. -/
def cleared : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 - columnPart r t g) * g * (1 - rowPart r t g)

/-- The minor that is left after clearing. -/
def clearedMinor : Matrix (Fin n) (Fin n) ℂ :=
  (pickMatrix r.succAbove)ᵀ * cleared r t g * pickMatrix Fin.succ

/-- The minor depends smoothly on the matrix. -/
theorem contDiff_clearedMinor : ContDiff ℝ ∞ (clearedMinor (n := n) r t) :=
  contDiff_mul_mul _ _ (((contDiff_const.sub (contDiff_mul_mul _ _ contDiff_id)).mul
    contDiff_id).mul (contDiff_const.sub (contDiff_mul_mul _ _ contDiff_id)))

variable {r t g}

/-- Clearing leaves `t` and the minor. -/
theorem cleared_eq (h0 : ∀ i, r < i → g i 0 = 0) (ht : g r 0 = t) (htne : t ≠ 0) :
    cleared r t g = t • single r 0 1 +
      pickMatrix r.succAbove * clearedMinor r t g * (pickMatrix Fin.succ)ᵀ := by
  have hcol : ∀ i, cleared r t g i 0 = if i = r then t else 0 := by
    intro i
    rw [cleared, mul_apply, Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
    · rw [sub_apply (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (rowPart r t g) 0 0,
        rowPart_apply_eq_zero r t g 0 0 le_rfl, one_apply_eq, sub_zero, mul_one, Matrix.sub_mul,
        Matrix.one_mul, sub_apply, mul_apply, Finset.sum_eq_single r (fun k _ hk => ?_) (by simp)]
      · rw [columnPart_apply, ht]
        rcases lt_trichotomy i r with hi | rfl | hi
        · simp [hi, hi.ne]
          field_simp
          ring
        · simp [ht]
        · simp [hi.not_gt, hi.ne', h0 i hi]
      · rw [columnPart_apply, if_neg fun h => hk h.1, zero_mul]
    · rw [sub_apply, one_apply_ne hk, rowPart_apply, if_neg fun h => hk h.1, sub_zero, mul_zero]
  have hrow : ∀ j, j ≠ 0 → cleared r t g r j = 0 := by
    intro j hj
    have hL : ∀ k, ((1 - columnPart r t g) * g) r k = g r k := by
      intro k
      rw [Matrix.sub_mul, Matrix.one_mul, sub_apply, mul_apply, Finset.sum_eq_zero, sub_zero]
      intro k' _
      rw [columnPart_apply, if_neg fun h => lt_irrefl _ h.2, zero_mul]
    rw [cleared, mul_apply]
    simp only [hL, sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [one_apply_ne hk, mul_zero]) (by simp),
      Finset.sum_eq_single 0 (fun k _ hk => by
        rw [rowPart_apply, if_neg fun h => hk h.1, mul_zero]) (by simp),
      one_apply_eq, rowPart_apply, if_pos ⟨rfl, hj⟩, ht]
    field_simp
    ring
  ext i j
  rw [clearedMinor, transpose_pickMatrix_mul, mul_pickMatrix, add_apply, smul_apply]
  induction j using Fin.cases with
  | zero =>
    rw [mul_transpose_pickMatrix_apply_eq_zero fun b => (Fin.succ_ne_zero b).symm, add_zero, hcol]
    rcases eq_or_ne i r with rfl | hi
    · simp
    · simp [hi, hi.symm]
  | succ b =>
    rw [mul_transpose_pickMatrix_apply_self (Fin.succ_injective n),
      single_apply_of_ne (h := fun hh => (Fin.succ_ne_zero b) hh.2.symm), smul_zero, zero_add]
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨a, rfl⟩
    · rw [pickMatrix_mul_apply_eq_zero fun a => (Fin.succAbove_ne i a).symm,
        hrow _ (Fin.succ_ne_zero b)]
    · rw [pickMatrix_mul_apply_self Fin.succAbove_right_injective]
      rfl

/-- **The normal form for upper unitriangular factors on both sides.** -/
theorem exists_unitriangular_normalForm (n : ℕ) :
    ∃ (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (P Q : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ C, ContDiff ℝ ∞ (P C) ∧ ContDiff ℝ ∞ (Q C)) ∧
      (∀ C g i j, j ≤ i → (P C g - 1) i j = 0 ∧ (Q C g - 1) i j = 0) ∧
      (∀ g, IsUnit g.det → P (Φ g) g * g * Q (Φ g) g = Φ g) ∧
      ∀ γ X Y : ℝ → Matrix (Fin n) (Fin n) ℂ,
        (∀ u ∈ Icc (0 : ℝ) 1, IsUnit (γ u).det ∧
          HasDerivWithinAt γ (γ u * X u + Y u * γ u) (Icc 0 1) u) →
        (∀ u i j, j ≤ i → X u i j = 0 ∧ Y u i j = 0) → Φ (γ 0) = Φ (γ 1) := by
  induction n with
  | zero =>
    exact ⟨id, fun _ _ => 1, fun _ _ => 1, fun _ => ⟨contDiff_const, contDiff_const⟩,
      fun _ _ i => i.elim0, fun _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨Φ', P', Q', hd, hu, hn, hc⟩ := ih
    classical
    have hpiv : ∀ v : Fin (n + 1) → ℂ, ∃ r, v ≠ 0 → v r ≠ 0 ∧ ∀ i, r < i → v i = 0 := by
      intro v
      by_cases hv : v = 0
      · exact ⟨0, fun h => absurd hv h⟩
      have hs : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
        exact ⟨i, by simpa using hi⟩
      refine ⟨(Finset.univ.filter fun i => v i ≠ 0).max' hs, fun _ => ⟨?_, fun i hi => ?_⟩⟩
      · simpa using (Finset.univ.filter fun i => v i ≠ 0).max'_mem hs
      · by_contra h
        exact hi.not_ge ((Finset.univ.filter fun i => v i ≠ 0).le_max' i (by simpa using h))
    choose piv hpiv using hpiv
    have piv_eq : ∀ (v : Fin (n + 1) → ℂ) r, v r ≠ 0 → (∀ i, r < i → v i = 0) → piv v = r := by
      intro v r hr h0
      obtain ⟨h1, h2⟩ := hpiv v fun h => hr (congrFun h r)
      exact le_antisymm (not_lt.1 fun h => h1 (h0 _ h)) (not_lt.1 fun h => hr (h2 _ h))
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Fin (n + 1) := fun C => piv fun i => C i 0
    let τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℂ := fun C => C (R C) 0
    let S : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin n) ℂ := fun r => pickMatrix r.succAbove
    let T : Matrix (Fin (n + 1)) (Fin n) ℂ := pickMatrix Fin.succ
    have hST : ∀ r, (S r)ᵀ * S r = 1 :=
      fun r => transpose_pickMatrix_mul_self Fin.succAbove_right_injective
    have hTT : Tᵀ * T = 1 := transpose_pickMatrix_mul_self (Fin.succ_injective n)
    have hSe : ∀ r, (S r)ᵀ * single r (0 : Fin (n + 1)) (1 : ℂ) = 0 := fun r => by
      change (pickMatrix r.succAbove)ᵀ * single r (0 : Fin (n + 1)) (1 : ℂ) = 0
      rw [transpose_pickMatrix_mul]
      ext a j
      simp [Ne.symm (Fin.succAbove_ne r a)]
    have heT : ∀ r : Fin (n + 1), single r (0 : Fin (n + 1)) (1 : ℂ) * T = 0 := fun r => by
      change single r (0 : Fin (n + 1)) (1 : ℂ) * pickMatrix Fin.succ = 0
      rw [mul_pickMatrix]
      ext i b
      simp [Ne.symm (Fin.succ_ne_zero b)]
    let Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun g => τ g • single (R g) 0 1 + S (R g) * Φ' (clearedMinor (R g) (τ g) g) * Tᵀ
    let C' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin n) (Fin n) ℂ :=
      fun C => (S (R C))ᵀ * C * T
    refine ⟨Φ,
      fun C g => (1 + S (R C) * (P' (C' C) (clearedMinor (R C) (τ C) g) - 1) * (S (R C))ᵀ) *
        (1 - columnPart (R C) (τ C) g),
      fun C g => (1 - rowPart (R C) (τ C) g) *
        (1 + T * (Q' (C' C) (clearedMinor (R C) (τ C) g) - 1) * Tᵀ),
      fun C => ⟨?_, ?_⟩, fun C g i j hij => ?_, fun g hg => ?_, fun γ X Y hγ hXY => ?_⟩
    · exact (contDiff_const.add (contDiff_mul_mul _ _ (((hd _).1.comp
        (contDiff_clearedMinor _ _)).sub contDiff_const))).mul
          (contDiff_const.sub (contDiff_mul_mul _ _ contDiff_id))
    · exact (contDiff_const.sub (contDiff_mul_mul _ _ contDiff_id)).mul
        (contDiff_const.add (contDiff_mul_mul _ _ (((hd _).2.comp
          (contDiff_clearedMinor _ _)).sub contDiff_const)))
    · have hemb : ∀ (f : Fin n → Fin (n + 1)), StrictMono f → ∀ N : Matrix (Fin n) (Fin n) ℂ,
          (∀ a b, b ≤ a → N a b = 0) → ∀ i j, j ≤ i →
            (pickMatrix f * N * (pickMatrix f)ᵀ) i j = 0 := by
        intro f hf N hN i j hij
        by_cases hj : ∃ b, j = f b
        · obtain ⟨b, rfl⟩ := hj
          rw [mul_transpose_pickMatrix_apply_self hf.injective]
          by_cases hi : ∃ a, i = f a
          · obtain ⟨a, rfl⟩ := hi
            rw [pickMatrix_mul_apply_self hf.injective, hN a b (hf.le_iff_le.1 hij)]
          · exact pickMatrix_mul_apply_eq_zero (fun a h => hi ⟨a, h⟩) _ _
        · exact mul_transpose_pickMatrix_apply_eq_zero (fun b h => hj ⟨b, h⟩) _ _
      have hone : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, (∀ a b, b ≤ a → N a b = 0) →
          ∀ a b, b < a → (1 - N) a b = 0 := fun N hN a b hab => by
        rw [sub_apply, one_apply_ne hab.ne', hN a b hab.le, sub_zero]
      have hL := columnPart_apply_eq_zero (R C) (τ C) g
      have hM := rowPart_apply_eq_zero (R C) (τ C) g
      have hA := hemb _ (Fin.strictMono_succAbove (R C)) _
        fun a b h => (hu (C' C) (clearedMinor (R C) (τ C) g) a b h).1
      have hB := hemb _ (Fin.strictMono_succ) _
        fun a b h => (hu (C' C) (clearedMinor (R C) (τ C) g) a b h).2
      constructor
      · rw [show ∀ A L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
            (1 + A) * (1 - L) - 1 = A * (1 - L) - L from fun A L => by noncomm_ring, sub_apply,
          hL i j hij, strictUpper_mul_upper (hone _ hL) hA hij, sub_zero]
      · rw [show ∀ A L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
            (1 - L) * (1 + A) - 1 = (1 - L) * A - L from fun A L => by noncomm_ring, sub_apply,
          hM i j hij, upper_mul_strictUpper (hone _ hM) hB hij, sub_zero]
    · have hv : (fun i => g i 0) ≠ 0 := fun h =>
        hg.ne_zero (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)
      obtain ⟨hr, h0⟩ := hpiv _ hv
      have e := cleared_eq (r := R g) (t := τ g) h0 rfl hr
      let m := clearedMinor (R g) (τ g) g
      have hm : IsUnit m.det := by
        obtain ⟨G, hG⟩ : ∃ G, G * cleared (R g) (τ g) g = 1 := by
          have h1 : IsUnit (cleared (R g) (τ g) g).det := by
            have hsq : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, N * N = 0 →
                IsUnit (1 - N).det := fun N hN =>
              isUnit_det_of_left_inverse (show (1 + N) * (1 - N) = 1 by
                rw [show (1 + N) * (1 - N) = 1 - N * N by noncomm_ring, hN, sub_zero])
            rw [cleared, det_mul, det_mul]
            exact ((hsq _ (columnPart_mul_self _ _ _)).mul hg).mul
              (hsq _ (rowPart_mul_self _ _ _))
          exact ⟨_, nonsing_inv_mul _ h1⟩
        refine isUnit_det_of_left_inverse (B := Tᵀ * G * S (R g)) ?_
        calc Tᵀ * G * S (R g) * m
            = Tᵀ * G * (cleared (R g) (τ g) g * T) := by
              rw [e, Matrix.add_mul, Matrix.smul_mul, heT, smul_zero, zero_add,
                Matrix.mul_assoc (S (R g) * m), hTT, Matrix.mul_one, Matrix.mul_assoc _ (S (R g))]
          _ = 1 := by
              rw [← Matrix.mul_assoc, Matrix.mul_assoc _ G, hG, Matrix.mul_one, hTT]
      have hΦcol : ∀ i, Φ g i 0 = if i = R g then τ g else 0 := fun i => by
        simp only [Φ, add_apply, smul_apply,
          show (S (R g) * Φ' (clearedMinor (R g) (τ g) g) * Tᵀ) i 0 = 0 from
            mul_transpose_pickMatrix_apply_eq_zero (fun b => (Fin.succ_ne_zero b).symm) _ _]
        rcases eq_or_ne i (R g) with rfl | hi
        · simp
        · simp [hi, hi.symm]
      have hR : R (Φ g) = R g := piv_eq _ _ (by rw [hΦcol, if_pos rfl]; exact hr)
        fun i hi => by rw [hΦcol, if_neg hi.ne']
      have hτ : τ (Φ g) = τ g := by
        change Φ g (R (Φ g)) 0 = _
        rw [hR, hΦcol, if_pos rfl]
      have hC : C' (Φ g) = Φ' m := by
        simp only [C', hR, Φ, Matrix.mul_add, Matrix.mul_smul, hSe, smul_zero, zero_add]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hST, Matrix.one_mul, Matrix.mul_assoc, hTT,
          Matrix.mul_one]
      simp only [hR, hτ, hC]
      let U := 1 + S (R g) * (P' (Φ' m) m - 1) * (S (R g))ᵀ
      let V := 1 + T * (Q' (Φ' m) m - 1) * Tᵀ
      change U * _ * g * ((1 - rowPart (R g) (τ g) g) * V) = _
      have hUS : U * S (R g) = S (R g) * P' (Φ' m) m := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ _ (S (R g)), hST, Matrix.mul_one,
          Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
      have hTV : Tᵀ * V = Q' (Φ' m) m * Tᵀ := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT,
          Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
      have hUe : U * single (R g) 0 1 = single (R g) 0 (1 : ℂ) := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ _ (single (R g) 0 (1 : ℂ)), hSe,
          Matrix.mul_zero, add_zero]
      have heV : single (R g) 0 (1 : ℂ) * V = single (R g) 0 (1 : ℂ) := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, heT,
          Matrix.zero_mul, Matrix.zero_mul, add_zero]
      calc U * (1 - columnPart (R g) (τ g) g) * g * ((1 - rowPart (R g) (τ g) g) * V)
          = U * cleared (R g) (τ g) g * V := by simp only [cleared, Matrix.mul_assoc]
        _ = τ g • single (R g) 0 1 + U * S (R g) * m * (Tᵀ * V) := by
              rw [e, show ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
                A * (τ g • single (R g) 0 1 + S (R g) * m * Tᵀ) * B =
                  τ g • (A * single (R g) 0 1 * B) + A * S (R g) * m * (Tᵀ * B) from fun A B => by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_assoc], hUe, heV]
        _ = τ g • single (R g) 0 1 + S (R g) * (P' (Φ' m) m * m * Q' (Φ' m) m) * Tᵀ := by
              rw [hUS, hTV]
              simp only [Matrix.mul_assoc]
        _ = Φ g := by rw [hn m hm]
    · -- the row and the entry of the first column are constant
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have hv0 : (fun i => γ 0 i 0) ≠ 0 := fun h =>
        (hγ 0 h01).1.ne_zero (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)
      obtain ⟨hr, h0⟩ := hpiv _ hv0
      set r := piv fun i => γ 0 i 0
      have hconst : ∀ i, (∀ k, i < k → ∀ u ∈ Icc (0 : ℝ) 1, γ u k 0 = 0) →
          ∀ u ∈ Icc (0 : ℝ) 1, γ u i 0 = γ 0 i 0 := by
        intro i hi
        have hd' : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun v => γ v i 0) 0 (Icc 0 1) u := by
          intro u hu'
          have h := hasDerivWithinAt_entry (hγ u hu').2 i 0
          rwa [add_apply, mul_apply, mul_apply, Finset.sum_eq_zero fun k _ => by
              rw [(hXY u k 0 (Fin.zero_le k)).1, mul_zero], Finset.sum_eq_zero fun k _ => by
              rcases le_or_gt k i with hk | hk
              · rw [(hXY u i k hk).2, zero_mul]
              · rw [hi k hk u hu', mul_zero], add_zero] at h
        intro u hu'
        refine constant_of_has_deriv_right_zero (fun v hv => (hd' v hv).continuousWithinAt)
          (fun v hv => ?_) u hu'
        exact (hd' v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hv)
      have habove : ∀ i, r < i → ∀ u ∈ Icc (0 : ℝ) 1, γ u i 0 = 0 := by
        intro i
        induction i using WellFoundedGT.induction with
        | _ i IH =>
          intro hi u hu'
          rw [hconst i (fun k hk => IH k hk (hi.trans hk)) u hu', h0 i hi]
      have ht : ∀ u ∈ Icc (0 : ℝ) 1, γ u r 0 = γ 0 r 0 := hconst r habove
      set t := γ 0 r 0 with htdef
      have hΦ : ∀ u ∈ Icc (0 : ℝ) 1,
          Φ (γ u) = t • single r 0 1 + S r * Φ' (clearedMinor r t (γ u)) * Tᵀ := by
        intro u hu'
        have hR : R (γ u) = r := piv_eq _ _ (by rw [ht u hu']; exact hr) fun i hi =>
          habove i hi u hu'
        have hτ : τ (γ u) = t := by
          change γ u (R (γ u)) 0 = t
          rw [hR, ht u hu']
        simp only [Φ, hR, hτ]
      rw [hΦ 0 h01, hΦ 1 (right_mem_Icc.2 zero_le_one)]
      -- the equation of the minor
      let L := fun u => columnPart r t (γ u)
      let M := fun u => rowPart r t (γ u)
      let D := fun u => γ u * X u + Y u * γ u
      let X₁ := fun u => (1 + M u) * (X u * (1 - M u) + -rowPart r t (D u))
      let Y₁ := fun u => (-columnPart r t (D u) + (1 - L u) * Y u) * (1 + L u)
      suffices h : Φ' (clearedMinor r t (γ 0)) = Φ' (clearedMinor r t (γ 1)) by rw [h]
      refine hc (fun u => clearedMinor r t (γ u)) (fun u => Tᵀ * X₁ u * T)
        (fun u => (S r)ᵀ * Y₁ u * S r) (fun u hu' => ?_) fun u a b hab => ?_
      · have e := cleared_eq (r := r) (t := t) (g := γ u) (fun i hi => habove i hi u hu')
          (ht u hu') hr
        let m := clearedMinor r t (γ u)
        have hsq : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, N * N = 0 →
            (1 + N) * (1 - N) = 1 ∧ (1 - N) * (1 + N) = 1 := fun N hN => by
          rw [show (1 + N) * (1 - N) = 1 - N * N by noncomm_ring,
            show (1 - N) * (1 + N) = 1 - N * N by noncomm_ring, hN, sub_zero]
          exact ⟨rfl, rfl⟩
        obtain ⟨hL1, hL2⟩ := hsq _ (columnPart_mul_self r t (γ u))
        obtain ⟨hM1, hM2⟩ := hsq _ (rowPart_mul_self r t (γ u))
        refine ⟨?_, ?_⟩
        · obtain ⟨G, hG⟩ : ∃ G, G * cleared r t (γ u) = 1 := by
            refine ⟨(1 + M u) * (γ u)⁻¹ * (1 + L u), ?_⟩
            simp only [cleared, M, L, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 + columnPart r t (γ u)), hL1, Matrix.one_mul,
              ← Matrix.mul_assoc (γ u)⁻¹, nonsing_inv_mul _ (hγ u hu').1, Matrix.one_mul, hM1]
          refine isUnit_det_of_left_inverse (B := Tᵀ * G * S r) ?_
          calc Tᵀ * G * S r * m
              = Tᵀ * G * (cleared r t (γ u) * T) := by
                rw [e, Matrix.add_mul, Matrix.smul_mul, heT, smul_zero, zero_add,
                  Matrix.mul_assoc (S r * m), hTT, Matrix.mul_one, Matrix.mul_assoc _ (S r)]
            _ = 1 := by
                rw [← Matrix.mul_assoc, Matrix.mul_assoc _ G, hG, Matrix.mul_one, hTT]
        have hD : HasDerivWithinAt (fun v => cleared r t (γ v))
            (cleared r t (γ u) * X₁ u + Y₁ u * cleared r t (γ u)) (Icc 0 1) u := by
          have h := ((((hasDerivWithinAt_const u (Icc (0 : ℝ) 1)
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).sub (hasDerivWithinAt_mul_mul
              (diagonal fun i => if i < r then t⁻¹ else 0) (single 0 r 1) (hγ u hu').2)).mul
              (hγ u hu').2).mul
            ((hasDerivWithinAt_const u (Icc (0 : ℝ) 1)
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).sub (hasDerivWithinAt_mul_mul
                (single 0 r 1) (diagonal fun j => if j = 0 then 0 else t⁻¹) (hγ u hu').2)))
          refine h.congr_deriv ?_
          change (((0 - columnPart r t (D u)) * γ u + (1 - L u) * D u) * (1 - M u)) +
            (1 - L u) * γ u * (0 - rowPart r t (D u)) = _
          have hX : cleared r t (γ u) * X₁ u =
              (1 - L u) * γ u * (X u * (1 - M u) + -rowPart r t (D u)) := by
            simp only [cleared, X₁, L, M, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 - rowPart r t (γ u)), hM2, Matrix.one_mul]
          have hY : Y₁ u * cleared r t (γ u) =
              (-columnPart r t (D u) + (1 - L u) * Y u) * (γ u * (1 - M u)) := by
            simp only [cleared, Y₁, L, M, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (1 + columnPart r t (γ u)), hL1, Matrix.one_mul]
          rw [hX, hY]
          simp only [D]
          noncomm_ring
        refine (hasDerivWithinAt_mul_mul _ _ hD).congr_deriv ?_
        have h1 : (S r)ᵀ * cleared r t (γ u) = m * Tᵀ := by
          rw [e, Matrix.mul_add, Matrix.mul_smul, hSe, smul_zero, zero_add, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, hST, Matrix.one_mul]
        have h2 : cleared r t (γ u) * T = S r * m := by
          rw [e, Matrix.add_mul, Matrix.smul_mul, heT, smul_zero, zero_add, Matrix.mul_assoc, hTT,
            Matrix.mul_one]
        rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (S r)ᵀ, h1,
          Matrix.mul_assoc (S r)ᵀ (Y₁ u * _), Matrix.mul_assoc (Y₁ u), h2]
        simp only [S, T, m, Matrix.mul_assoc]
      · have hone : ∀ {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ), (∀ a b, b ≤ a → N a b = 0) →
            (∀ a b, b < a → (1 - N) a b = 0) ∧ ∀ a b, b < a → (1 + N) a b = 0 :=
          fun N hN => ⟨fun a b h => by rw [sub_apply, one_apply_ne h.ne', hN a b h.le, sub_zero],
            fun a b h => by rw [add_apply, one_apply_ne h.ne', hN a b h.le, add_zero]⟩
        obtain ⟨hL1, hL2⟩ := hone (L u) (columnPart_apply_eq_zero _ _ _)
        obtain ⟨hM1, hM2⟩ := hone (M u) (rowPart_apply_eq_zero _ _ _)
        refine ⟨?_, ?_⟩
        · rw [transpose_pickMatrix_mul, mul_pickMatrix]
          refine upper_mul_strictUpper hM2 (fun i j h => ?_) (Fin.succ_le_succ_iff.2 hab)
          rw [add_apply, strictUpper_mul_upper hM1 (fun i j h => (hXY u i j h).1) h, neg_apply,
            rowPart_apply_eq_zero _ _ _ _ _ h, neg_zero, add_zero]
        · rw [transpose_pickMatrix_mul, mul_pickMatrix]
          refine strictUpper_mul_upper hL2 (fun i j h => ?_)
            ((Fin.strictMono_succAbove r).le_iff_le.2 hab)
          rw [add_apply, upper_mul_strictUpper hL1 (fun i j h => (hXY u i j h).2) h, neg_apply,
            columnPart_apply_eq_zero _ _ _ _ _ h, neg_zero, add_zero]

end Matrix

end
