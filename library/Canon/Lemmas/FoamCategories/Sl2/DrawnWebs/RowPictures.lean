/-
The pictures of two rows of heights of bricks.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Arcs

/-!
# The pictures of two rows of heights

Heights on the bricks of the plane are a web, whose edges run between bricks of different heights.
Here the bricks of a row are columns between uprights, and the bars between two rows go down from
the left to the right. If the height of one column changes from one row to the next, then a strand
turns around or moves by one column; if the heights of two neighbouring columns change, there is a
vertex.

* `FoamCat.Sl2.rowPicture`, `FoamCat.Sl2.rowNodes`: the web between two rows, and its vertices.
* `FoamCat.Sl2.rowPicture_update`, `FoamCat.Sl2.rowPicture_update_update`: one or two columns
  change.
-/

open Set Jordan Function

namespace FoamCat.Sl2

/-- The picture of two rows of heights, `T` below and `T'` above: the edges between bricks of
different heights. The row `T` is crossed by the line at the height `-2`, the row `T'` by the real
line. -/
def rowPicture (T T' : ℤ → ℤ) : Set ℂ :=
  {z | z.im ∈ Icc (-2 : ℝ) 0 ∧ ∃ i : ℤ,
    z.re = i ∧ (z.im ≤ -3 / 2 ∧ T (i - 1) ≠ T i ∨
        -3 / 2 ≤ z.im ∧ z.im ≤ -1 / 2 ∧ T' (i - 1) ≠ T i ∨ -1 / 2 ≤ z.im ∧ T' (i - 1) ≠ T' i) ∨
      z ∈ bar i ∧ T i ≠ T' i}

/-- The uprights at the integers in `U`. -/
def uprights (U : Set ℤ) : Set ℂ := {z | z.im ∈ Icc (-2 : ℝ) 0 ∧ ∃ i ∈ U, z.re = i}

/-- The points of an upright that ends on the real line. -/
theorem upright_zero {x y : ℝ} (hy : y ≤ 0) {z : ℂ} :
    z ∈ upright x 0 y ↔ z.re = x ∧ y ≤ z.im ∧ z.im ≤ 0 := by
  rw [upright, uIcc_of_ge hy]; rfl

/-- The points of an upright that begins at the height `-2`. -/
theorem upright_neg {x y : ℝ} (hy : -2 ≤ y) {z : ℂ} :
    z ∈ upright x (-2) y ↔ z.re = x ∧ -2 ≤ z.im ∧ z.im ≤ y := by
  rw [upright, uIcc_of_le hy]; rfl

/-- If the height of one column changes, then there is an arc between the uprights: it consists of
the bar of the column and of parts of the uprights beside it. -/
theorem rowPicture_update {T : ℤ → ℤ} {A t : ℤ} {u v : ℝ} (ht : t ≠ T A)
    (hu : T (A - 1) = T A ∧ u = 0 ∨ T (A - 1) = t ∧ u = -2)
    (hv : T (A + 1) = T A ∧ v = 0 ∨ T (A + 1) = t ∧ v = -2) :
    rowPicture T (update T A t) = uprights {i | i ≠ A ∧ i ≠ A + 1 ∧ T (i - 1) ≠ T i} ∪
      (upright A u (-1 / 2) ∪ (bar A ∪ upright (A + 1) (-3 / 2) v)) := by
  ext z
  have e₁ : z ∈ upright A u (-1 / 2) ↔ z.im ∈ Icc (-2 : ℝ) 0 ∧ z.re = A ∧
      (z.im ≤ -1 / 2 ∧ T (A - 1) ≠ T A ∨ -1 / 2 ≤ z.im ∧ T (A - 1) ≠ t) := by
    rcases hu with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [upright_zero (by norm_num)]
      simp only [h, ne_eq, not_true_eq_false, and_false, false_or, ht.symm, not_false_eq_true,
        and_true, mem_Icc]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨by linarith, h₃⟩, h₁, h₂⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂, h₃, h₁.2⟩
    · rw [upright_neg (by norm_num)]
      simp only [h, ne_eq, not_true_eq_false, and_false, or_false, ht, not_false_eq_true,
        and_true, mem_Icc]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨h₂, by linarith⟩, h₁, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂, h₁.1, h₃⟩
  have e₂ : z ∈ upright (A + 1) (-3 / 2) v ↔ z.im ∈ Icc (-2 : ℝ) 0 ∧ z.re = A + 1 ∧
      (z.im ≤ -3 / 2 ∧ T A ≠ T (A + 1) ∨ -3 / 2 ≤ z.im ∧ t ≠ T (A + 1)) := by
    rw [upright, uIcc_comm]
    change z ∈ upright _ _ _ ↔ _
    rcases hv with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [upright_zero (by norm_num)]
      simp only [h, ne_eq, not_true_eq_false, and_false, false_or, ht, not_false_eq_true,
        and_true, mem_Icc]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨by linarith, h₃⟩, h₁, h₂⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂, h₃, h₁.2⟩
    · rw [upright_neg (by norm_num)]
      simp only [h, ne_eq, not_true_eq_false, and_false, or_false, ht.symm, not_false_eq_true,
        and_true, mem_Icc]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨h₂, by linarith⟩, h₁, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂, h₁.1, h₃⟩
  have e₃ (i : ℤ) : T i ≠ update T A t i ↔ i = A := by
    rcases eq_or_ne i A with rfl | h
    · simp [ht.symm]
    · simp [h]
  have e₄ : update T A t A = t := update_self ..
  have e₅ : update T A t (A - 1) = T (A - 1) := update_of_ne (by omega) _ _
  have e₆ : update T A t (A + 1) = T (A + 1) := update_of_ne (by omega) _ _
  have hbar : z ∈ bar A → z.im ∈ Icc (-2 : ℝ) 0 := fun h =>
    ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  rw [mem_union, mem_union, mem_union, e₁, e₂]
  constructor
  · rintro ⟨h, i, ⟨hi, h'⟩ | ⟨h', hi⟩⟩
    · rcases eq_or_ne i A with rfl | h₁
      · rw [e₄, e₅] at h'
        refine .inr (.inl ⟨h, hi, ?_⟩)
        rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | h₁
        exacts [.inl ⟨by linarith, h₂⟩, .inl ⟨h₂, h₃⟩, .inr h₁]
      rcases eq_or_ne i (A + 1) with rfl | h₂
      · rw [add_sub_cancel_right, e₄, e₆] at h'
        refine .inr (.inr (.inr ⟨h, by push_cast at hi; exact hi, ?_⟩))
        rcases h' with h₁ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
        exacts [.inl h₁, .inr ⟨h₁, h₃⟩, .inr ⟨by linarith, h₂⟩]
      · rw [update_of_ne (show i - 1 ≠ A by omega), update_of_ne h₁] at h'
        exact .inl ⟨h, i, ⟨h₁, h₂, by tauto⟩, hi⟩
    · obtain rfl := (e₃ i).1 hi
      exact .inr (.inr (.inl h'))
  · rintro (⟨h, i, ⟨h₁, h₂, h₃⟩, hi⟩ | ⟨h, hi, h'⟩ | h | ⟨h, hi, h'⟩)
    · refine ⟨h, i, .inl ⟨hi, ?_⟩⟩
      rw [update_of_ne (show i - 1 ≠ A by omega), update_of_ne h₁]
      rcases le_total z.im (-3 / 2) with h₄ | h₄
      · exact .inl ⟨h₄, h₃⟩
      rcases le_total z.im (-1 / 2) with h₅ | h₅
      exacts [.inr (.inl ⟨h₄, h₅, h₃⟩), .inr (.inr ⟨h₅, h₃⟩)]
    · refine ⟨h, A, .inl ⟨hi, ?_⟩⟩
      rw [e₄, e₅]
      rcases h' with ⟨h₁, h₂⟩ | h₁
      · rcases le_total z.im (-3 / 2) with h₄ | h₄
        exacts [.inl ⟨h₄, h₂⟩, .inr (.inl ⟨h₄, h₁, h₂⟩)]
      · exact .inr (.inr h₁)
    · exact ⟨hbar h, A, .inr ⟨h, (e₃ A).2 rfl⟩⟩
    · refine ⟨h, A + 1, .inl ⟨by push_cast; exact hi, ?_⟩⟩
      rw [add_sub_cancel_right, e₄, e₆]
      rcases h' with h₁ | ⟨h₁, h₂⟩
      · exact .inl h₁
      · rcases le_total z.im (-1 / 2) with h₄ | h₄
        exacts [.inr (.inl ⟨h₁, h₄, h₂⟩), .inr (.inr ⟨h₄, h₂⟩)]

/-- If the heights of two neighbouring columns change, where all heights were the same, then there
is a star with three legs between the uprights. -/
theorem rowPicture_update_update {T : ℤ → ℤ} {A t t' : ℤ} (ht : t ≠ T A) (ht' : t' ≠ T A)
    (htt : t ≠ t') (h₀ : T (A - 1) = T A) (h₁ : T (A + 1) = T A) (h₂ : T (A + 2) = T A) :
    rowPicture T (update (update T A t) (A + 1) t') =
      uprights {i | i ≠ A ∧ i ≠ A + 1 ∧ i ≠ A + 2 ∧ T (i - 1) ≠ T i} ∪
        ((upright A 0 (-1 / 2) ∪ (bar A ∪ upright (A + 1) (-3 / 2) (-1 / 2))) ∪
          upright (A + 1) (-1 / 2) 0 ∪ (bar (A + 1) ∪ upright (A + 2) (-3 / 2) 0)) := by
  set T' := update (update T A t) (A + 1) t' with hT'
  have e₀ : T' A = t := by simp [hT']
  have e₁ : T' (A + 1) = t' := by simp [hT']
  have e₂ {i : ℤ} (h : i ≠ A) (h' : i ≠ A + 1) : T' i = T i := by simp [hT', h, h']
  ext z
  have k₁ : z ∈ upright A 0 (-1 / 2) ↔ z.re = A ∧ -1 / 2 ≤ z.im ∧ z.im ≤ 0 :=
    upright_zero (by norm_num)
  have k₂ : z ∈ upright (A + 1) (-3 / 2) (-1 / 2) ↔
      z.re = A + 1 ∧ -3 / 2 ≤ z.im ∧ z.im ≤ -1 / 2 := by
    rw [upright, uIcc_of_le (by norm_num)]; rfl
  have k₃ {x : ℝ} : z ∈ upright x (-3 / 2) 0 ↔ z.re = x ∧ -3 / 2 ≤ z.im ∧ z.im ≤ 0 := by
    rw [upright, uIcc_of_le (by norm_num)]; rfl
  have k₄ : z ∈ upright (A + 1) (-1 / 2) 0 ↔ z.re = A + 1 ∧ -1 / 2 ≤ z.im ∧ z.im ≤ 0 := by
    rw [upright, uIcc_of_le (by norm_num)]; rfl
  have hbar {x : ℝ} : z ∈ bar x → z.im ∈ Icc (-2 : ℝ) 0 :=
    fun h => ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  simp only [mem_union, k₁, k₂, k₃, k₄]
  constructor
  · rintro ⟨h, i, ⟨hi, h'⟩ | ⟨h', hi⟩⟩
    · by_cases hA : i = A
      · subst hA
        rw [e₀, e₂ (by omega) (by omega), h₀] at h'
        have : -1 / 2 ≤ z.im := by tauto
        exact .inr (.inl (.inl (.inl ⟨hi, this, h.2⟩)))
      by_cases hA₁ : i = A + 1
      · subst hA₁
        rw [add_sub_cancel_right, e₀, e₁, h₁] at h'
        push_cast at hi
        rcases le_total z.im (-1 / 2) with h₃ | h₃
        · have : -3 / 2 ≤ z.im := by
            rcases h' with h' | h' | h'
            exacts [absurd rfl h'.2, h'.1, by linarith [h'.1]]
          exact .inr (.inl (.inl (.inr (.inr ⟨hi, this, h₃⟩))))
        · exact .inr (.inl (.inr ⟨hi, h₃, h.2⟩))
      by_cases hA₂ : i = A + 2
      · subst hA₂
        rw [show A + 2 - 1 = A + 1 by ring, e₁, e₂ (by omega) (by omega), h₁, h₂] at h'
        push_cast at hi
        have : -3 / 2 ≤ z.im := by
          rcases h' with h' | h' | h'
          exacts [absurd rfl h'.2, h'.1, by linarith [h'.1]]
        exact .inr (.inr (.inr ⟨hi, this, h.2⟩))
      · rw [e₂ (by omega) (by omega), e₂ hA hA₁] at h'
        exact .inl ⟨h, i, ⟨hA, hA₁, hA₂, by tauto⟩, hi⟩
    · by_cases hA : i = A
      · subst hA
        exact .inr (.inl (.inl (.inr (.inl h'))))
      by_cases hA₁ : i = A + 1
      · subst hA₁
        push_cast at h'
        exact .inr (.inr (.inl h'))
      · exact absurd (e₂ hA hA₁).symm hi
  · rintro (⟨h, i, ⟨h₃, h₄, h₅, h₆⟩, hi⟩ | ((⟨hi, h₃, h₄⟩ | h | ⟨hi, h₃, h₄⟩) | ⟨hi, h₃, h₄⟩) |
      h | ⟨hi, h₃, h₄⟩)
    · refine ⟨h, i, .inl ⟨hi, ?_⟩⟩
      rw [e₂ (by omega) (by omega), e₂ h₃ h₄]
      rcases le_total z.im (-3 / 2) with h₇ | h₇
      · exact .inl ⟨h₇, h₆⟩
      rcases le_total z.im (-1 / 2) with h₈ | h₈
      exacts [.inr (.inl ⟨h₇, h₈, h₆⟩), .inr (.inr ⟨h₈, h₆⟩)]
    · refine ⟨⟨by linarith, h₄⟩, A, .inl ⟨hi, .inr (.inr ⟨h₃, ?_⟩)⟩⟩
      rw [e₀, e₂ (by omega) (by omega), h₀]
      exact ht.symm
    · exact ⟨hbar h, A, .inr ⟨h, by rw [e₀]; exact ht.symm⟩⟩
    · refine ⟨⟨by linarith, by linarith⟩, A + 1,
        .inl ⟨by push_cast; exact hi, .inr (.inl ⟨h₃, h₄, ?_⟩)⟩⟩
      rw [add_sub_cancel_right, e₀, h₁]
      exact ht
    · refine ⟨⟨by linarith, h₄⟩, A + 1, .inl ⟨by push_cast; exact hi, .inr (.inr ⟨h₃, ?_⟩)⟩⟩
      rw [add_sub_cancel_right, e₀, e₁]
      exact htt
    · exact ⟨hbar h, A + 1, .inr ⟨by push_cast; exact h, by rw [e₁, h₁]; exact ht'.symm⟩⟩
    · refine ⟨⟨by linarith, h₄⟩, A + 2, .inl ⟨by push_cast; exact hi, ?_⟩⟩
      rw [show A + 2 - 1 = A + 1 by ring, e₁, e₂ (by omega) (by omega), h₂]
      rcases le_total z.im (-1 / 2) with h₅ | h₅
      exacts [.inr (.inl ⟨h₃, h₅, ht'⟩), .inr (.inr ⟨h₅, ht'⟩)]

/-- The vertices in the picture of two rows of heights: there three different heights meet. -/
def rowNodes (T T' : ℤ → ℤ) : Set ℂ := {z | ∃ i : ℤ, z.re = i ∧
  (z.im = -1 / 2 ∧ T' (i - 1) ≠ T' i ∧ T' (i - 1) ≠ T i ∧ T i ≠ T' i ∨
    z.im = -3 / 2 ∧ T (i - 1) ≠ T i ∧ T' (i - 1) ≠ T i ∧ T (i - 1) ≠ T' (i - 1))}

/-- There are no vertices if one column changes. -/
theorem rowNodes_update {T : ℤ → ℤ} {A t : ℤ} (hu : T (A - 1) = T A ∨ T (A - 1) = t)
    (hv : T (A + 1) = T A ∨ T (A + 1) = t) : rowNodes T (update T A t) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨i, -, ⟨-, h₁, h₂, h₃⟩ | ⟨-, h₁, h₂, h₃⟩⟩
  · obtain rfl : i = A := by
      by_contra h
      exact h₃ (update_of_ne h _ _).symm
    rw [update_of_ne (by omega), update_self] at h₁
    rw [update_of_ne (by omega)] at h₂
    exact hu.elim h₂ h₁
  · obtain rfl : i - 1 = A := by
      by_contra h
      exact h₃ (update_of_ne h _ _).symm
    rw [update_self] at h₂
    rw [sub_add_cancel] at hv
    exact hv.elim (fun h => h₁ h.symm) fun h => h₂ h.symm

/-- There is one vertex if two neighbouring columns change. -/
theorem rowNodes_update_update {T : ℤ → ℤ} {A t t' : ℤ} (ht : t ≠ T A) (ht' : t' ≠ T A)
    (htt : t ≠ t') (h₀ : T (A - 1) = T A) (h₁ : T (A + 1) = T A) (h₂ : T (A + 2) = T A) :
    rowNodes T (update (update T A t) (A + 1) t') = {⟨A + 1, -1 / 2⟩} := by
  set T' := update (update T A t) (A + 1) t' with hT'
  have e₀ : T' A = t := by simp [hT']
  have e₁ : T' (A + 1) = t' := by simp [hT']
  have e₂ {i : ℤ} (h : i ≠ A) (h' : i ≠ A + 1) : T' i = T i := by simp [hT', h, h']
  ext z
  constructor
  · rintro ⟨i, hi, ⟨hz, h₃, h₄, h₅⟩ | ⟨-, h₃, h₄, h₅⟩⟩
    · obtain rfl | rfl : i = A ∨ i = A + 1 := by
        by_contra! h
        exact h₅ (e₂ h.1 h.2).symm
      · rw [e₂ (by omega) (by omega)] at h₄
        exact absurd h₀ h₄
      · exact Complex.ext (by rw [hi]; push_cast; rfl) hz
    · obtain h | h : i - 1 = A ∨ i - 1 = A + 1 := by
        by_contra! h
        exact h₅ (e₂ h.1 h.2).symm
      · obtain rfl : i = A + 1 := by omega
        rw [add_sub_cancel_right] at h₃
        exact absurd h₁.symm h₃
      · obtain rfl : i = A + 2 := by omega
        rw [h] at h₃
        exact absurd (h₁.trans h₂.symm) h₃
  · rintro rfl
    refine ⟨A + 1, by push_cast; rfl, .inl ⟨rfl, ?_⟩⟩
    rw [add_sub_cancel_right, e₀, e₁, h₁]
    exact ⟨htt, ht, ht'.symm⟩

end FoamCat.Sl2
