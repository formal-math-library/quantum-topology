/-
Stacks of rows of heights.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.RowPictures

/-!
# Rows of heights in the whole plane

Heights on all bricks of the plane are a web, which is made of the pictures of neighbouring rows.

* `FoamCat.Sl2.rowsPicture`, `FoamCat.Sl2.rowsNodes`: the web given by heights, and its vertices.
* `FoamCat.Sl2.mem_addRow_of_le`, `FoamCat.Sl2.mem_addRow`: a further row.
-/

open Set Jordan Function

namespace FoamCat.Sl2

/-- The picture of the rows `W` of heights: the row number `N` is crossed by the line at the height
`2 * N`. -/
def rowsPicture (W : ℤ → ℤ → ℤ) : Set ℂ :=
  {z | ∃ N : ℤ, (⟨z.re, z.im - 2 * N⟩ : ℂ) ∈ rowPicture (W (N - 1)) (W N)}

variable {T T' : ℤ → ℤ} {z : ℂ}

/-- The upper ends of the picture of two rows. -/
theorem mem_rowPicture_of_gt (h : z.im ∈ Ioc (-1 / 2 : ℝ) 0) :
    z ∈ rowPicture T T' ↔ ∃ i : ℤ, z.re = i ∧ T' (i - 1) ≠ T' i := by
  constructor
  · rintro ⟨-, i, ⟨h₁, h₂ | h₂ | h₂⟩ | ⟨⟨h₁, -⟩, -⟩⟩
    · linarith [h₂.1, h.1]
    · linarith [h₂.2.1, h.1]
    · exact ⟨i, h₁, h₂.2⟩
    · linarith [h₁.2, h.1]
  · rintro ⟨i, h₁, h₂⟩
    exact ⟨⟨by linarith [h.1], h.2⟩, i, .inl ⟨h₁, .inr (.inr ⟨h.1.le, h₂⟩)⟩⟩

/-- The lower ends of the picture of two rows. -/
theorem mem_rowPicture_of_lt (h : z.im ∈ Ico (-2 : ℝ) (-3 / 2)) :
    z ∈ rowPicture T T' ↔ ∃ i : ℤ, z.re = i ∧ T (i - 1) ≠ T i := by
  constructor
  · rintro ⟨-, i, ⟨h₁, h₂ | h₂ | h₂⟩ | ⟨⟨h₁, -⟩, -⟩⟩
    · exact ⟨i, h₁, h₂.2⟩
    · linarith [h₂.1, h.2]
    · linarith [h₂.1, h.2]
    · linarith [h₁.1, h.2]
  · rintro ⟨i, h₁, h₂⟩
    exact ⟨⟨h.1, by linarith [h.2]⟩, i, .inl ⟨h₁, .inl ⟨h.2.le, h₂⟩⟩⟩

/-- The picture of a repeated row. -/
theorem mem_rowPicture_self : z ∈ rowPicture T T ↔
    z.im ∈ Icc (-2 : ℝ) 0 ∧ ∃ i : ℤ, z.re = i ∧ T (i - 1) ≠ T i := by
  refine and_congr_right fun h => exists_congr fun i => ?_
  simp only [ne_eq, not_true_eq_false, and_false, or_false, ← and_assoc, ← or_and_right]
  refine and_congr_left fun _ => and_iff_left ?_
  rcases le_total z.im (-3 / 2) with h' | h'
  · exact .inl h'
  · exact .inr ((le_total z.im (-1 / 2)).imp_left fun h => ⟨h', h⟩)

variable {W : ℤ → ℤ → ℤ}

/-- Between two rows one sees their picture. -/
theorem mem_rowsPicture_iff (N : ℤ) (h : z.im ∈ Icc (2 * N - 2 : ℝ) (2 * N)) :
    z ∈ rowsPicture W ↔ (⟨z.re, z.im - 2 * N⟩ : ℂ) ∈ rowPicture (W (N - 1)) (W N) := by
  refine ⟨fun ⟨M, hM⟩ => ?_, fun h => ⟨N, h⟩⟩
  have h₁ := hM.1
  simp only [mem_Icc] at h h₁
  have h₂ : M ≤ N + 1 := by
    have : (M : ℝ) ≤ N + 1 := by linarith
    exact_mod_cast this
  have h₃ : N ≤ M + 1 := by
    have : (N : ℝ) ≤ M + 1 := by linarith
    exact_mod_cast this
  obtain rfl | rfl | rfl : M = N + 1 ∨ M = N ∨ N = M + 1 := by omega
  · push_cast at h₁ hM
    rw [mem_rowPicture_of_lt (by constructor <;> simp only <;> linarith)] at hM
    rw [mem_rowPicture_of_gt (by constructor <;> simp only <;> linarith)]
    simpa using hM
  · exact hM
  · push_cast at h h₁ ⊢
    rw [mem_rowPicture_of_gt (by constructor <;> simp only <;> linarith)] at hM
    rw [mem_rowPicture_of_lt (by constructor <;> simp only <;> linarith)]
    simpa using hM

/-- Where the rows are constant the picture consists of uprights. -/
theorem mem_rowsPicture_of_const (h : ∀ N, 0 ≤ N → W N = T) (hz : -1 / 2 < z.im) :
    z ∈ rowsPicture W ↔ ∃ i : ℤ, z.re = i ∧ T (i - 1) ≠ T i := by
  have h₁ := Int.ceil_lt_add_one (z.im / 2)
  have h₂ := Int.le_ceil (z.im / 2)
  have h₃ : (-1 : ℤ) < ⌈z.im / 2⌉ := Int.lt_ceil.2 (by push_cast; linarith)
  rw [mem_rowsPicture_iff ⌈z.im / 2⌉ (by constructor <;> linarith), h ⌈z.im / 2⌉ (by omega)]
  rcases (show (0 : ℤ) ≤ ⌈z.im / 2⌉ by omega).eq_or_lt with h₄ | h₄
  · rw [← h₄] at h₂ ⊢
    push_cast at h₂
    refine mem_rowPicture_of_gt ?_
    simp only [Int.cast_zero, mem_Ioc]
    constructor <;> linarith
  · rw [h _ (by omega), mem_rowPicture_self]
    refine and_iff_right ?_
    simp only [mem_Icc]
    constructor <;> linarith

/-- The picture of a row that is repeated for ever. -/
theorem mem_rowsPicture_const :
    z ∈ rowsPicture (fun _ => T) ↔ ∃ i : ℤ, z.re = i ∧ T (i - 1) ≠ T i := by
  have h₁ := Int.ceil_lt_add_one (z.im / 2)
  have h₂ := Int.le_ceil (z.im / 2)
  rw [mem_rowsPicture_iff ⌈z.im / 2⌉ (by constructor <;> linarith), mem_rowPicture_self]
  refine and_iff_right ?_
  simp only [mem_Icc]
  constructor <;> linarith

/-- The vertices in the picture of rows of heights. -/
def rowsNodes (W : ℤ → ℤ → ℤ) : Set ℂ :=
  {z | ∃ N : ℤ, (⟨z.re, z.im - 2 * N⟩ : ℂ) ∈ rowNodes (W (N - 1)) (W N)}

/-- The vertices between two rows. -/
theorem mem_rowsNodes_iff (N : ℤ) (h : z.im ∈ Icc (2 * N - 2 : ℝ) (2 * N)) :
    z ∈ rowsNodes W ↔ (⟨z.re, z.im - 2 * N⟩ : ℂ) ∈ rowNodes (W (N - 1)) (W N) := by
  refine ⟨fun ⟨M, hM⟩ => ?_, fun h => ⟨N, h⟩⟩
  obtain rfl : M = N := by
    obtain ⟨i, -, ⟨hM, -⟩ | ⟨hM, -⟩⟩ := hM <;> simp only [mem_Icc] at h hM
    · have h₁ : (M : ℝ) < N + 1 := by linarith
      have h₂ : (N : ℝ) < M + 1 := by linarith
      exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h₁))
        (Int.lt_add_one_iff.1 (by exact_mod_cast h₂))
    · have h₁ : (M : ℝ) < N + 1 := by linarith
      have h₂ : (N : ℝ) < M + 1 := by linarith
      exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h₁))
        (Int.lt_add_one_iff.1 (by exact_mod_cast h₂))
  exact hM

/-- There are no vertices where a row is repeated. -/
theorem rowNodes_self : rowNodes T T = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ =>
  h.elim (fun h => h.2.2.2 rfl) fun h => h.2.2.2 rfl

/-- There are no vertices where the rows are constant. -/
theorem notMem_rowsNodes (h : ∀ N, 0 ≤ N → W N = T) (hz : -1 / 2 < z.im) : z ∉ rowsNodes W := by
  rintro ⟨N, hN⟩
  have h₀ : 0 < N := by
    obtain ⟨i, -, ⟨hN, -⟩ | ⟨hN, -⟩⟩ := hN <;> simp only at hN
    · have : (0 : ℝ) < N := by linarith
      exact_mod_cast this
    · have : (0 : ℝ) < N := by linarith
      exact_mod_cast this
  rw [h _ (by omega), h _ h₀.le, rowNodes_self] at hN
  exact hN

/-- A further row `T` above the rows `W`, which move down. -/
def addRow (W : ℤ → ℤ → ℤ) (T : ℤ → ℤ) (N : ℤ) : ℤ → ℤ := if N < 0 then W (N + 1) else T

/-- The old rows. -/
theorem addRow_of_neg {N : ℤ} (h : N < 0) : addRow W T N = W (N + 1) := if_pos h

/-- The new row is repeated. -/
theorem addRow_of_nonneg {N : ℤ} (h : 0 ≤ N) : addRow W T N = T := if_neg h.not_gt

/-- The picture of the old rows moves down. -/
theorem mem_addRow_of_le (hz : z.im ≤ -2) :
    (z ∈ rowsPicture (addRow W T') ↔ (⟨z.re, z.im + 2⟩ : ℂ) ∈ rowsPicture W) ∧
      (z ∈ rowsNodes (addRow W T') ↔ (⟨z.re, z.im + 2⟩ : ℂ) ∈ rowsNodes W) := by
  have h₁ := Int.ceil_lt_add_one (z.im / 2)
  have h₂ := Int.le_ceil (z.im / 2)
  have h₃ : ⌈z.im / 2⌉ < 0 := by
    have : ⌈z.im / 2⌉ ≤ -1 := Int.ceil_le.2 (by push_cast; linarith)
    omega
  have h₄ : z.im ∈ Icc (2 * ⌈z.im / 2⌉ - 2 : ℝ) (2 * ⌈z.im / 2⌉) := by constructor <;> linarith
  have h₅ : (⟨z.re, z.im + 2⟩ : ℂ).im ∈
      Icc (2 * (⌈z.im / 2⌉ + 1 : ℤ) - 2 : ℝ) (2 * (⌈z.im / 2⌉ + 1 : ℤ)) := by
    push_cast
    constructor <;> linarith
  rw [mem_rowsPicture_iff _ h₄, mem_rowsPicture_iff _ h₅, mem_rowsNodes_iff _ h₄,
    mem_rowsNodes_iff _ h₅, addRow_of_neg h₃, addRow_of_neg (by omega), sub_add_cancel,
    add_sub_cancel_right, show z.im + 2 - 2 * ((⌈z.im / 2⌉ + 1 : ℤ) : ℝ) = z.im - 2 * ⌈z.im / 2⌉ by
      push_cast; ring]
  exact ⟨.rfl, .rfl⟩

/-- The picture of the last old row and the new one. -/
theorem mem_addRow (h : ∀ N, 0 ≤ N → W N = T) (hz : z.im ∈ Icc (-2 : ℝ) 0) :
    (z ∈ rowsPicture (addRow W T') ↔ z ∈ rowPicture T T') ∧
      (z ∈ rowsNodes (addRow W T') ↔ z ∈ rowNodes T T') := by
  rw [mem_rowsPicture_iff 0 (by simpa using hz), mem_rowsNodes_iff 0 (by simpa using hz),
    addRow_of_neg (by omega), addRow_of_nonneg le_rfl, h _ (by omega)]
  simp

end FoamCat.Sl2
