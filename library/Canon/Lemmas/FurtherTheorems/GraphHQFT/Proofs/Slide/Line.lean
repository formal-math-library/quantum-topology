/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.Exterior.BodyFrontier

/-!
# Motions of the long sides of a box along its lines

A function gives every point of the long sides of a box a new height on its line.  On every line it
is increasing and fixes the ends.  Then the long sides move, with their points on the lines, to
these heights.

## Main definitions

* `FurtherTheorems.GraphHQFT.lineMotion`: the motion.

## Main results

* `FurtherTheorems.GraphHQFT.bijective_lineMotion`: it is bijective at all times.
-/

open Function Set
open HQFTExterior (arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

theorem isCompact_arcOuter : IsCompact arcOuter := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact box).inter_right ?_
  refine (isClosed_eq (f := fun p : ℝ × ℝ × ℝ => p.1) (by fun_prop) continuous_const).union
    ((isClosed_eq (f := fun p : ℝ × ℝ × ℝ => p.1) (by fun_prop) continuous_const).union
      ((isClosed_eq (f := fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop) continuous_const).union
        (isClosed_eq (f := fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop) continuous_const)))

instance : CompactSpace arcOuter :=
  isCompact_iff_compactSpace.1 isCompact_arcOuter

/-- The height of a point of the long sides. -/
def outerHeight (p : arcOuter) : I :=
  ⟨p.1.2.1, p.2.1.2.1⟩

theorem continuous_outerHeight : Continuous outerHeight := by
  unfold outerHeight
  fun_prop

/-- The point of the same line at another height. -/
def atHeight (p : arcOuter) (t : I) : arcOuter :=
  ⟨(p.1.1, t, p.1.2.2), ⟨p.2.1.1, t.2, p.2.1.2.2⟩, p.2.2⟩

theorem continuous_atHeight : Continuous fun z : arcOuter × I => atHeight z.1 z.2 := by
  unfold atHeight
  fun_prop

theorem atHeight_outerHeight (p : arcOuter) : atHeight p (outerHeight p) = p :=
  rfl

/-- A height between two heights. -/
def mixHeight (l a b : I) : I :=
  ⟨(1 - l) * a + l * b, convex_Icc (0 : ℝ) 1 a.2 b.2 (sub_nonneg.2 l.2.2) l.2.1 (by ring)⟩

theorem continuous_mixHeight : Continuous fun z : I × I × I => mixHeight z.1 z.2.1 z.2.2 := by
  unfold mixHeight
  fun_prop

variable (θ : C(arcOuter, I))

/-- **The motion of the long sides** of a box to the given heights on their lines. -/
def lineMotion : C(I × arcOuter, arcOuter) :=
  ⟨fun z => atHeight z.2 (mixHeight z.1 (outerHeight z.2) (θ z.2)),
    continuous_atHeight.comp (continuous_snd.prodMk (continuous_mixHeight.comp
      (continuous_fst.prodMk ((continuous_outerHeight.comp continuous_snd).prodMk
        (θ.continuous.comp continuous_snd)))))⟩

theorem lineMotion_apply (l : I) (p : arcOuter) :
    lineMotion θ (l, p) = atHeight p (mixHeight l (outerHeight p) (θ p)) :=
  rfl

theorem lineMotion_zero (p : arcOuter) : lineMotion θ (0, p) = p := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  simp [lineMotion_apply, atHeight, mixHeight, outerHeight]

theorem lineMotion_one (p : arcOuter) : lineMotion θ (1, p) = atHeight p (θ p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  simp [lineMotion_apply, atHeight, mixHeight]

/-- Points that keep their height do not move. -/
theorem lineMotion_eq_self (l : I) {p : arcOuter} (h : θ p = outerHeight p) :
    lineMotion θ (l, p) = p := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [lineMotion_apply, atHeight, mixHeight, h, outerHeight]
  ring

variable {θ} (h₀ : ∀ p, θ (atHeight p 0) = 0) (h₁ : ∀ p, θ (atHeight p 1) = 1)
  (hθ : ∀ p, StrictMono fun t => θ (atHeight p t))

include h₀ h₁ hθ

/-- **The motion is bijective at all times.** -/
theorem bijective_lineMotion (l : I) : Bijective fun p => lineMotion θ (l, p) := by
  have hm : ∀ p, StrictMono fun t => mixHeight l t (θ (atHeight p t)) := fun p a b hab => by
    show (1 - l : ℝ) * a + l * θ (atHeight p a) < (1 - l : ℝ) * b + l * θ (atHeight p b)
    have h := hθ p hab
    have hab : (a : ℝ) < b := hab
    have h : (θ (atHeight p a) : ℝ) < θ (atHeight p b) := h
    rcases l.2.1.eq_or_lt with hl | hl
    · rw [← hl]
      linarith
    · have := mul_lt_mul_of_pos_left h hl
      have := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 l.2.2)
      linarith
  have hc : ∀ p, Continuous fun t => mixHeight l t (θ (atHeight p t)) := fun p =>
    continuous_mixHeight.comp (continuous_const.prodMk (continuous_id.prodMk
      (θ.continuous.comp (continuous_atHeight.comp (continuous_const.prodMk continuous_id)))))
  constructor
  · intro p q h
    have h := congrArg Subtype.val h
    simp only [lineMotion_apply, atHeight, Prod.mk.injEq] at h
    have e : ∀ t, atHeight p t = atHeight q t := fun t =>
      Subtype.ext (Prod.ext h.1 (Prod.ext rfl h.2.2))
    have key : outerHeight p = outerHeight q := (hm p).injective (Subtype.ext (by
      rw [atHeight_outerHeight, e, atHeight_outerHeight]
      exact h.2.1))
    rw [← atHeight_outerHeight p, key, e, atHeight_outerHeight]
  · intro p
    have e₀ : mixHeight l 0 (θ (atHeight p 0)) = 0 := by
      rw [h₀]
      exact Subtype.ext (by simp [mixHeight])
    have e₁ : mixHeight l 1 (θ (atHeight p 1)) = 1 := by
      rw [h₁]
      exact Subtype.ext (by simp [mixHeight])
    obtain ⟨t, ht⟩ : outerHeight p ∈ range fun t => mixHeight l t (θ (atHeight p t)) :=
      mem_range_of_exists_le_of_exists_ge (hc p) ⟨0, e₀.trans_le (outerHeight p).2.1⟩
        ⟨1, e₁.ge.trans' (outerHeight p).2.2⟩
    exact ⟨atHeight p t, congrArg (atHeight p) ht⟩

end FurtherTheorems.GraphHQFT

end
