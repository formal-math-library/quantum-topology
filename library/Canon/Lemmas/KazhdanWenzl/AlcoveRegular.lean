/-
Alcove paths are regular tableaux at a root of unity.
-/
import Canon.Lemmas.Hecke.Seminormal.PathElement
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# Alcove paths are regular at a root of unity

Let `t` be a unit of a field of order `l = n + K`. The contents of two different cells in the
first `n` rows that can be added to an alcove diagram for `n` rows and the level `K` differ by
less than `l`, so that their quantum integers at `t` are different. Hence the alcove paths, and
the alcove paths followed by one more step in the first `n` rows, are regular tableaux at `t`:
the denominators of their elements of the Hecke algebra do not vanish.

* `HeckeAlgebraB.ContentRep.mem_addContents_iff_isAddable`: the contents in
  `HeckeAlgebraB.ContentRep.addContents n μ` are those of the cells in the first `n` rows that
  can be added to `μ`.
* `HeckeAlgebraB.ContentRep.qnum_ne_zero_of_abs_lt`: the quantum integer `[d]` at a unit of
  order `l` does not vanish for `0 < |d| < l`.
* `HeckeAlgebraB.ContentRep.qnum_ne_of_mem_addContents`: separation of the quantum integers of
  the contents of the addable cells of an alcove diagram.
* `HeckeAlgebraB.ContentRep.isRegular_of_isAlcovePath`,
  `HeckeAlgebraB.ContentRep.isRegular_of_isAlcovePath_trunc`,
  `KazhdanWenzl.Alc.isRegular_pathStd`: regularity of the alcove paths.
-/

namespace YoungDiagram

variable {μ : YoungDiagram} {x y : ℕ × ℕ}

/-- A cell that can be added to a Young diagram gives a diagram that covers it. -/
theorem IsAddable.exists_covBy (hx : μ.IsAddable x) :
    ∃ ν : YoungDiagram, μ ⋖ ν ∧ ν.cells = insert x μ.cells := by
  refine ⟨μ.insertCell x hx.2.1 hx.2.2, covBy_iff.2 ⟨?_, ?_⟩, rfl⟩
  · exact cells_subset_iff.1 (Finset.subset_insert _ _)
  · change (insert x μ.cells).card = μ.cells.card + 1
    exact Finset.card_insert_of_notMem fun h => hx.1 ((mem_cells _).1 h)

/-- Two cells with the same content that can be added to a Young diagram are equal. -/
theorem IsAddable.eq_of_content_eq (hx : μ.IsAddable x) (hy : μ.IsAddable y)
    (h : (x.2 : ℤ) - x.1 = (y.2 : ℤ) - y.1) : x = y := by
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · have h1 := hx.content_sub hy hlt
    omega
  · exact hx.eq_of_fst_eq hy heq
  · have h1 := hy.content_sub hx hgt
    omega

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

variable {n K : ℕ} {μ : YoungDiagram}

/-- The contents of `addContents n μ` are the contents of the cells in the first `n` rows that
can be added to `μ`. -/
theorem mem_addContents_iff_isAddable {c : ℤ} :
    c ∈ addContents n μ ↔ ∃ x : ℕ × ℕ, μ.IsAddable x ∧ x.1 < n ∧ (x.2 : ℤ) - x.1 = c := by
  rw [mem_addContents]
  constructor
  · rintro ⟨i, hi, h0, hc⟩
    refine ⟨(i, μ.rowLen i), ⟨?_, ?_, ?_⟩, hi, hc⟩
    · rw [mem_iff_lt_rowLen]
      exact lt_irrefl _
    · rcases h0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (mem_iff_lt_rowLen.2 h0)
    · rcases Nat.eq_zero_or_pos (μ.rowLen i) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))
  · rintro ⟨x, hx, hxn, hc⟩
    refine ⟨x.1, hxn, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos x.1 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hx.rowLen_lt (by omega))
    · rw [← hx.snd_eq]
      exact hc

section Field

variable {k : Type*} [Field k] {t : kˣ} {l : ℕ}

/-- The quantum integer `[d]` at a unit of order `l` of a field does not vanish for
`0 < |d| < l`. -/
theorem qnum_ne_zero_of_abs_lt (hl : orderOf t = l) {d : ℤ} (hd0 : d ≠ 0) (hd : |d| < l) :
    qnum t d ≠ 0 := by
  intro h0
  have h1 := sub_one_mul_qnum t d
  rw [h0, mul_zero] at h1
  have h2 : t ^ d = 1 := Units.ext (by
    rw [Units.val_one]
    exact (sub_eq_zero.1 h1.symm))
  have h3 : (orderOf t : ℤ) ∣ d := orderOf_dvd_iff_zpow_eq_one.2 h2
  rw [hl] at h3
  exact hd0 (Int.eq_zero_of_abs_lt_dvd h3 hd)

/-- The quantum integers at a unit of order `l` of two different integers that differ by less
than `l` are different. -/
theorem qnum_sub_qnum_ne_zero (hl : orderOf t = l) {c c' : ℤ} (hne : c ≠ c')
    (hd : |c - c'| < l) : qnum t c - qnum t c' ≠ 0 := by
  rw [qnum_sub_qnum]
  exact mul_ne_zero (isUnit_zp t c').ne_zero (qnum_ne_zero_of_abs_lt hl (sub_ne_zero.2 hne) hd)

/-- Two different contents of cells in the first `n` rows that can be added to an alcove diagram
differ by less than `n + K`. -/
theorem abs_sub_lt_of_mem_addContents (h : IsAlcove n K μ) {c c' : ℤ}
    (hc : c ∈ addContents n μ) (hc' : c' ∈ addContents n μ) (hne : c ≠ c') :
    |c - c'| < ((n + K : ℕ) : ℤ) := by
  obtain ⟨x, hx, hxn, rfl⟩ := mem_addContents_iff_isAddable.1 hc
  obtain ⟨y, hy, hyn, rfl⟩ := mem_addContents_iff_isAddable.1 hc'
  have h1 := (h.abs_content_sub hx hy hxn hyn fun e => hne (by rw [e])).2
  push_cast
  omega

/-- At a unit of order `n + K` the quantum integers of the contents of the cells in the first
`n` rows that can be added to an alcove diagram are pairwise different. -/
theorem qnum_ne_of_mem_addContents (hl : orderOf t = n + K) (h : IsAlcove n K μ) {c c' : ℤ}
    (hc : c ∈ addContents n μ) (hc' : c' ∈ addContents n μ) (hne : c ≠ c') :
    qnum t c ≠ qnum t c' := fun e =>
  qnum_sub_qnum_ne_zero hl hne (abs_sub_lt_of_mem_addContents h hc hc' hne) (sub_eq_zero.2 e)

/-- At a unit of order `n + K` a standard tableau is regular when it is an alcove path up to its
last cell and its last cell lies in the first `n` rows: the last step may leave the alcove. -/
theorem isRegular_of_isAlcovePath_trunc (hl : orderOf t = n + K) :
    ∀ {m : ℕ} {T : Std (m + 1)}, T.trunc.IsAlcovePath n K → (T.box (Fin.last m)).1 < n →
      IsRegular t n T
  | 0, T, _, hrow => by
    refine ⟨trivial, mem_addContents_iff_isAddable.2 ⟨_, T.isAddable_box_last, hrow, rfl⟩, ?_⟩
    intro c' hc'
    rw [Finset.mem_erase] at hc'
    have hc := mem_addContents_iff_isAddable.2 ⟨_, T.isAddable_box_last, hrow, rfl⟩
    have hα : IsAlcove n K T.trunc.shape := Std.IsAlcovePath.isAlcove trivial
    exact isUnit_iff_ne_zero.2 (qnum_sub_qnum_ne_zero hl (Ne.symm hc'.1)
      (abs_sub_lt_of_mem_addContents hα hc hc'.2 (Ne.symm hc'.1)))
  | m + 1, T, hT, hrow => by
    have hrow' : (T.trunc.box (Fin.last m)).1 < n :=
      hT.1.fst_lt (Std.mem_shape.2 ⟨_, rfl⟩)
    refine ⟨isRegular_of_isAlcovePath_trunc hl hT.2 hrow',
      mem_addContents_iff_isAddable.2 ⟨_, T.isAddable_box_last, hrow, rfl⟩, ?_⟩
    intro c' hc'
    rw [Finset.mem_erase] at hc'
    have hc := mem_addContents_iff_isAddable.2 ⟨_, T.isAddable_box_last, hrow, rfl⟩
    exact isUnit_iff_ne_zero.2 (qnum_sub_qnum_ne_zero hl (Ne.symm hc'.1)
      (abs_sub_lt_of_mem_addContents hT.1 hc hc'.2 (Ne.symm hc'.1)))

/-- At a unit of order `n + K` the alcove paths for `n` rows and the level `K` are regular. -/
theorem isRegular_of_isAlcovePath (hl : orderOf t = n + K) :
    ∀ {m : ℕ} {T : Std m}, T.IsAlcovePath n K → IsRegular t n T
  | 0, _, _ => trivial
  | _ + 1, _, hT =>
    isRegular_of_isAlcovePath_trunc hl hT.2 (hT.1.fst_lt (Std.mem_shape.2 ⟨_, rfl⟩))

end Field

end ContentRep

end HeckeAlgebraB

namespace KazhdanWenzl

namespace Alc

open YoungDiagram HeckeAlgebraB.ContentRep

variable {k : Type*} [Field k] {t : kˣ} {n l : ℕ}

/-- At a unit of order `l ≥ n` the tableau of a path of alcove labels is regular. -/
theorem isRegular_pathStd (hl : orderOf t = l) (hnl : n ≤ l) {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (edge n l) m μ) : IsRegular t n (pathStd n l s) :=
  isRegular_of_isAlcovePath (by rw [hl]; omega) (isAlcovePath_pathStd s)

/-- At a unit of order `l ≥ n` the quantum integers of the contents of the cells in the first
`n` rows that can be added to the diagram of an alcove label are pairwise different. -/
theorem qnum_ne_of_mem_addContents (hl : orderOf t = l) (hnl : n ≤ l) {m : ℕ} (μ : Alc n l m)
    {c c' : ℤ} (hc : c ∈ addContents n μ.1.1) (hc' : c' ∈ addContents n μ.1.1) (hne : c ≠ c') :
    qnum t c ≠ qnum t c' :=
  HeckeAlgebraB.ContentRep.qnum_ne_of_mem_addContents (by rw [hl]; omega) μ.isAlcove hc hc' hne

end Alc

end KazhdanWenzl
