import Canon.Lemmas.FoamCategories.WebDrawing.Basic
import Canon.Lemmas.FoamCategories.WebDrawing.Ends

/-!
# Drawings of webs from the halves of their segments

The curves of a drawing can be given by halves, one for every end of a segment.

## Main results

* `FoamCat.MarkedWeb.joinHalves`: the curves.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} {W : MarkedWeb B col}

/-- The curve of a segment that consists of two halves, each run through from its end. -/
noncomputable def joinHalves (η : W.End → ℝ → ℂ) (s : B ⊕ W.Inner) (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then η (s, true) (2 * t) else η (s, false) (2 - 2 * t)

variable {η : W.End → ℝ → ℂ}

/-- The curve run through from one of its ends. -/
theorem fromEnd_joinHalves (h1 : ∀ e, η (W.flipEnd e) 1 = η e 1) (e : W.End) {t : ℝ}
    (ht : t ≤ 1 / 2) : W.fromEnd (joinHalves η) e t = η e (2 * t) := by
  obtain ⟨s, _ | _⟩ := e
  · rcases ht.eq_or_lt with rfl | ht
    · have := h1 (s, false)
      norm_num [fromEnd, joinHalves, flipEnd_apply] at this ⊢
      exact this
    · have h2 : ¬ 1 - t ≤ 1 / 2 := by linarith
      simp only [fromEnd, joinHalves, Bool.false_eq_true, if_false, if_neg h2]
      ring_nf
  · simp only [fromEnd, joinHalves, if_true, if_pos ht]

/-- The points of the curve lie on the halves. -/
theorem exists_joinHalves_eq (s : B ⊕ W.Inner) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ b, ∃ r ∈ Icc (0 : ℝ) 1, joinHalves η s t = η (s, b) r ∧ (t ∈ Ioo (0 : ℝ) 1 → 0 < r) ∧
      t = (if b then r / 2 else 1 - r / 2) := by
  unfold joinHalves
  split_ifs with h
  · exact ⟨true, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl, fun h => by linarith [h.1],
      by simp⟩
  · exact ⟨false, 2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, rfl, fun h => by linarith [h.2],
      by simp; ring⟩

/-- The curves are continuous. -/
theorem continuousOn_joinHalves (h1 : ∀ e, η (W.flipEnd e) 1 = η e 1)
    (hη : ∀ e, ContinuousOn (η e) (Icc 0 1)) (s : B ⊕ W.Inner) :
    ContinuousOn (joinHalves η s) (Icc 0 1) := by
  unfold joinHalves
  refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
  · have h2 : t = 1 / 2 := by
      have h3 : frontier {t : ℝ | t ≤ 1 / 2} = {1 / 2} := frontier_Iic
      have := ht.2
      rwa [h3] at this
    have := h1 (s, true)
    rw [h2]
    norm_num [flipEnd_apply] at this ⊢
    exact this.symm
  · refine (hη _).comp (by fun_prop) fun t ht => ?_
    have h2 : closure {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) := isClosed_Iic.closure_eq
    have h3 : t ≤ 1 / 2 := by
      have := ht.2
      rwa [h2] at this
    exact ⟨by linarith [ht.1.1], by linarith⟩
  · refine (hη _).comp (by fun_prop) fun t ht => ?_
    have h2 : closure {t : ℝ | ¬ t ≤ 1 / 2} = Ici (1 / 2) := by
      simp only [not_le]
      exact closure_Ioi _
    have h3 : 1 / 2 ≤ t := by
      have := ht.2
      rwa [h2] at this
    exact ⟨by linarith [ht.1.2], by linarith⟩

/-- The curves have no crossings if the halves have none. -/
theorem eq_of_joinHalves_eq
    (h : ∀ e e', ∀ r ∈ Ioc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, η e r = η e' r' →
      r' = r ∧ (e' = e ∨ e' = W.flipEnd e ∧ r = 1)) {s s' : B ⊕ W.Inner} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (heq : joinHalves η s t = joinHalves η s' t') : s' = s ∧ t' = t := by
  obtain ⟨b, r, hr, h1, h2, h3⟩ := exists_joinHalves_eq (η := η) s t (Ioo_subset_Icc_self ht)
  obtain ⟨b', r', hr', h1', -, h3'⟩ := exists_joinHalves_eq (η := η) s' t' ht'
  rw [h1, h1'] at heq
  obtain ⟨rfl, h4 | ⟨h4, rfl⟩⟩ := h _ _ r ⟨h2 ht, hr.2⟩ r' hr' heq
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h4
    exact ⟨rfl, h3'.trans h3.symm⟩
  · obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
    refine ⟨h5, ?_⟩
    rw [h3, h3']
    split_ifs <;> norm_num

end FoamCat.MarkedWeb
