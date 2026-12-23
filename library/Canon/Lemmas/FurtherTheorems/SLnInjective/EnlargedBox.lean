/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.TensorIsotopy
import Canon.Lemmas.Tangle.WordExamples

/-!
# Framed tangles without upper ends in larger boxes

A framed tangle all of whose ends are on the bottom line may be read in a larger box.  This does
not change its class.

## Main definitions and results

* `FurtherTheorems.SLnInjective.enlarge`: the framed tangle in the larger box.
* `FurtherTheorems.SLnInjective.freeEndIsotopic_enlarge`: it is isotopic to the given one.
-/

open Set Filter Topology TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c : ℕ}

/-- A tangle with the empty word at the top has no ends there. -/
theorem not_isTopEnd {T : TangleB a c} (h : T.topWord = []) (e : Fin a × Bool) :
    ¬ T.IsTopEnd e := fun he => by
  classical
  have h1 := T.length_faceWord true
  rw [show T.faceWord true = [] from h, List.length_nil] at h1
  exact (Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h1.symm)) e (by simpa using he)

/-- The heights of a tangle without ends at the top are below a smaller height. -/
theorem exists_height_margin {T : TangleB a c} (h : T.topWord = []) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T.height ∧ ∀ p ∈ T.carrier, p.2.2 ≤ T.height - δ := by
  have hmem : ∀ p ∈ T.carrier, p.2.2 < T.height := by
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine lt_of_le_of_ne (T.arc_snd_snd_mem_Icc i ht).2 fun he => ?_
      have ht' : t = 0 ∨ t = 1 := by
        by_contra hc
        rw [not_or] at hc
        obtain ⟨-, -, -, -, -, h6⟩ := T.arc_mem_openBox i t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩
        exact h6.ne he
      rcases ht' with rfl | rfl
      exacts [not_isTopEnd h (i, false) he, not_isTopEnd h (i, true) he]
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact (T.circle_mem_openBox j t).2.2.2.2.2
  rcases T.carrier.eq_empty_or_nonempty with he | hne
  · exact ⟨T.height, T.height_pos, le_rfl, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
  · obtain ⟨p₁, hp₁, hmax⟩ := T.isCompact_carrier.exists_isMaxOn hne
      (f := fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop)
    refine ⟨min (T.height - p₁.2.2) T.height, lt_min (sub_pos.2 (hmem p₁ hp₁)) T.height_pos,
      min_le_right _ _, fun p hp => ?_⟩
    have h1 : p.2.2 ≤ p₁.2.2 := hmax hp
    have h2 := min_le_left (T.height - p₁.2.2) T.height
    linarith

/-- The same curves with the same framing, read in a larger box.  There are no ends at the top. -/
def enlarge (T : FramedTangleB a c) (hT : T.topWord = []) {w h : ℝ} (hw : T.width ≤ w)
    (hh : T.height ≤ h) : FramedTangleB a c :=
  { T with
    width := w
    height := h
    width_pos := T.width_pos.trans_le hw
    height_pos := T.height_pos.trans_le hh
    arc_mem_openBox := fun i t ht => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.arc_mem_openBox i t ht
      exact ⟨h1, h2.trans_le hw, h3, h4, h5, h6.trans_le hh⟩
    circle_mem_openBox := fun j t => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T.circle_mem_openBox j t
      exact ⟨h1, h2.trans_le hw, h3, h4, h5, h6.trans_le hh⟩
    arc_zero_mem := fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := T.arc_zero_mem i
      exact ⟨h1, h2.trans_le hw, h3, Or.inl (h4.resolve_right (not_isTopEnd hT (i, false)))⟩
    arc_one_mem := fun i => by
      obtain ⟨h1, h2, h3, h4⟩ := T.arc_one_mem i
      exact ⟨h1, h2.trans_le hw, h3, Or.inl (h4.resolve_right (not_isTopEnd hT (i, true)))⟩ }

/-- There is a stretching of the line from `0` that carries `w` to a larger number and is the
identity below a smaller number. -/
theorem exists_stretch {w w' δ : ℝ} (hw : w ≤ w') (hδ : 0 < δ) (hδw : δ ≤ w) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f w = w' ∧
      ∀ x ≤ w - δ, f x = x ∧ deriv f x = 1 := by
  obtain ⟨f, hf, hfa, hfb⟩ := IsIncrDiffeo.exists_glue isIncrDiffeo_id
    (isIncrDiffeo_add_const (w' - w)) (a := w - δ / 2) (b := w - δ / 4) (by linarith)
    (show w - δ / 2 < w - δ / 4 + (w' - w) by linarith)
  refine ⟨f, hf, hfa 0 (by linarith), (hfb w (by linarith)).trans (by ring), fun x hx =>
    ⟨hfa x (by linarith), ?_⟩⟩
  have h : f =ᶠ[𝓝 x] id := by
    filter_upwards [Iio_mem_nhds (show x < w - δ / 2 by linarith)] with y hy using hfa y hy.le
  rw [h.deriv_eq, deriv_id]

/-- **A larger box does not change the class of a framed tangle without ends at the top.** -/
theorem freeEndIsotopic_enlarge (T : FramedTangleB a c) (hT : T.topWord = []) {w h : ℝ}
    (hw : T.width ≤ w) (hh : T.height ≤ h) : T.FreeEndIsotopic (enlarge T hT hw hh) := by
  obtain ⟨δ, hδ, hδw, hx⟩ := T.toTangleB.exists_margin
  obtain ⟨δ', hδ', hδh, hz⟩ := exists_height_margin hT
  obtain ⟨f, hf, hf0, hfw, hfx⟩ := exists_stretch hw hδ hδw
  obtain ⟨g, hg, hg0, hgh, hgz⟩ := exists_stretch hh hδ' hδh
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ T.carrier := fun i t ht =>
    Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hcirc : ∀ j t, T.circle j t ∈ T.carrier := fun j t =>
    Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  have h1 : ∀ p ∈ T.carrier, (f p.1, p.2.1, g p.2.2) = p := fun p hp =>
    Prod.ext (hfx _ (hx p hp).2).1 (Prod.ext rfl (hgz _ (hz p hp)).1)
  have h2 : ∀ p ∈ T.carrier, ∀ v : ℝ × ℝ × ℝ,
      (deriv f p.1 * v.1, v.2.1, deriv g p.2.2 * v.2.2) = v := fun p hp v => by
    rw [(hfx _ (hx p hp).2).2, (hgz _ (hz p hp)).2, one_mul, one_mul]
  refine FramedTangleB.IsotopicB.freeEndIsotopic ⟨T.rescale f g hf hg hf0 hg0,
    T.isRescaling_rescale hf hg hf0 hg0, FramedTangleB.IsReparam.fixedEndIsotopic ?_⟩
  exact FramedTangleB.isReparam_of_eqOn hfw hgh (fun i t ht => (h1 _ (harc i t ht)).symm)
    (fun j t => (h1 _ (hcirc j t)).symm) (fun i t ht => (h2 _ (harc i t ht) _).symm)
    fun j t => (h2 _ (hcirc j t) _).symm

end FurtherTheorems.SLnInjective
