/-
The edges of a straight triangle are the segments between the lowest points of the circles.
-/
import Canon.Lemmas.FurtherTheory.PantsTriangle.NormalForm
import Canon.Surface.GraphMarking.Triangle

/-!
# The straight triangle

An arc which is a segment is the segment between its ends.  So the standard pair of pants has just
one triangle whose edges are segments: the straight triangle, whose edges are the standard seams.

## Main results

* `FurtherTheory.isStraightTriangle_iff`.
* `FurtherTheory.isStraightTriangle_iff_isPantsTriangle`.
-/

open Set Surface.Planar

namespace FurtherTheory

variable {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)}

/-- An arc of the pair of pants which is a segment is the segment between its ends. -/
theorem PantsTriangle.eq_segment {A : Set ℂ} {p q r s : ℂ} (h : IsPantsArc A p q) (hpq : p ≠ q)
    (hA : A = segment ℝ r s) : A = segment ℝ p q := by
  have h' := isArc_of_isPantsArc h
  exact ((Jordan.isArc_segment hpq).eq_of_subset h' (hA ▸ (convex_segment r s).segment_subset
    (hA ▸ h'.left_mem) (hA ▸ h'.right_mem))).symm

/-- The edges of a triangle, if they are segments, are those between the lowest points of the
circles. -/
theorem isPantsTriangle_and_forall_iff :
    (IsPantsTriangle R a G D ∧ ∀ A ∈ G, ∃ p q : ℂ, A = segment ℝ p q) ↔
      R = 2 ∧ a = pantsHoles ∧ D = ∅ ∧ G = {segment ℝ leftPoint rightPoint,
        segment ℝ leftPoint outerPoint, segment ℝ rightPoint outerPoint} := by
  constructor
  · rintro ⟨⟨hR, ha, hD, A, B, C, hA, hB, hC, -, -, -, rfl⟩, h⟩
    refine ⟨hR, ha, hD, ?_⟩
    obtain ⟨_, _, h1⟩ := h A (by simp)
    obtain ⟨_, _, h2⟩ := h B (by simp)
    obtain ⟨_, _, h3⟩ := h C (by simp)
    rw [← PantsTriangle.eq_segment hA ?_ h1, ← PantsTriangle.eq_segment hB ?_ h2,
      ← PantsTriangle.eq_segment hC ?_ h3]
    all_goals
      intro e
      have := congrArg Complex.re e
      norm_num [leftPoint, rightPoint, outerPoint] at this
  · rintro ⟨hR, ha, hD, rfl⟩
    refine ⟨⟨hR, ha, hD, isPantsSeams_standardSeams⟩, ?_⟩
    rintro _ (rfl | rfl | rfl) <;> exact ⟨_, _, rfl⟩

/-- The edges of a straight triangle are the segments between the lowest points of the circles. -/
theorem isStraightTriangle_iff :
    IsStraightTriangle R a G D ↔ R = 2 ∧ a = pantsHoles ∧ D = ∅ ∧
      G = {segment ℝ leftPoint rightPoint, segment ℝ leftPoint outerPoint,
        segment ℝ rightPoint outerPoint} :=
  Iff.rfl

/-- The straight triangle is the triangle whose edges are segments. -/
theorem isStraightTriangle_iff_isPantsTriangle : IsStraightTriangle R a G D ↔
    IsPantsTriangle R a G D ∧ ∀ A ∈ G, ∃ p q : ℂ, A = segment ℝ p q :=
  isStraightTriangle_iff.trans isPantsTriangle_and_forall_iff.symm

/-- The straight triangle is a triangle. -/
theorem IsStraightTriangle.isPantsTriangle (h : IsStraightTriangle R a G D) :
    IsPantsTriangle R a G D :=
  (isStraightTriangle_iff_isPantsTriangle.1 h).1

/-- The straight triangle has no distinguished edge. -/
theorem IsStraightTriangle.distinguished_eq_empty (h : IsStraightTriangle R a G D) : D = ∅ :=
  (isStraightTriangle_iff.1 h).2.2.1

end FurtherTheory
