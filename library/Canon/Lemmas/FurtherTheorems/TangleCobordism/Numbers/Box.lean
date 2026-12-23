/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Rays

/-!
# The points of a tangle in the closed box

## Main results

* `FurtherTheorems.TangleCobordism.mem_carrier_diff_openBox`: only the end points lie outside the open
  box.
-/

open Set Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (openBox)

variable {k l : ℕ} {T : TangleB k l}

/-- The closed box of a tangle. -/
theorem mem_closure_openBox {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : ℝ × ℝ × ℝ} :
    p ∈ closure (openBox w h) ↔
      p.1 ∈ Icc 0 w ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.2 ∈ Icc 0 h := by
  have e : openBox w h = Ioo 0 w ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo 0 h := by
    ext p
    simp only [openBox, mem_ofPred_eq, mem_prod, mem_Ioo]
    tauto
  rw [e, closure_prod_eq, closure_prod_eq, closure_Ioo hw.ne, closure_Ioo hh.ne,
    closure_Ioo (by norm_num)]
  rfl

/-- The end points of the arcs lie in the closed box, but not in the open one. -/
theorem arc_mem_closure_diff_openBox (T : TangleB k l) (i : Fin k) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    T.arc i t ∈ closure (openBox T.width T.height) \ openBox T.width T.height := by
  have h1 : T.arc i t ∈ TangleB.endLines T.width T.height := by
    rcases ht with rfl | rfl
    exacts [T.arc_zero_mem i, T.arc_one_mem i]
  obtain ⟨h1, h2, h3, h4⟩ := h1
  refine ⟨(mem_closure_openBox T.width_pos T.height_pos).2 ⟨⟨h1.le, h2.le⟩, ?_, ?_⟩, ?_⟩
  · rw [h3]
    norm_num
  · have := T.height_pos.le
    rcases h4 with h4 | h4 <;> rw [h4] <;> simp [this]
  · rintro ⟨-, -, -, -, h5, h6⟩
    rcases h4 with h4 | h4 <;> rw [h4] at h5 h6
    exacts [lt_irrefl _ h5, lt_irrefl _ h6]

/-- The points of a tangle outside the open box are the end points of its arcs. -/
theorem mem_carrier_diff_openBox {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier \ openBox T.width T.height ↔ ∃ i, ∃ t ∈ ({0, 1} : Set ℝ), T.arc i t = p := by
  constructor
  · rintro ⟨hp | hp, hb⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨i, t, by_contra fun h => hb ?_, rfl⟩
      obtain ⟨h0, h1⟩ := not_or.1 h
      exact T.arc_mem_openBox i t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact absurd (T.circle_mem_openBox j t) hb
  · rintro ⟨i, t, ht, rfl⟩
    refine ⟨Or.inl (mem_iUnion.2 ⟨i, t, ?_, rfl⟩), (arc_mem_closure_diff_openBox T i ht).2⟩
    rcases ht with rfl | rfl <;> simp

end FurtherTheorems.TangleCobordism
