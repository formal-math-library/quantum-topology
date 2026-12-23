/-
The invariant curves of a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.FixedPoints
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The invariant curve of an interior side

The invariant curve of a side is an embedded sphere.  The same side with its triangles exchanged has
the same curve, run through in the other direction, and a point that the torus does not fix lies on
one curve only.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.injective_line`
* `GromovWitten.ToricTriangulation.InteriorSide.line_swap`
* `GromovWitten.ToricTriangulation.InteriorSide.eq_of_line_eq`
-/

open Function Set Canon.Models.RiemannSphereOnePoint
open scoped OnePoint

namespace GromovWitten.ToricTriangulation.InteriorSide

variable {X : ToricTriangulation} (e : X.InteriorSide) {e' : X.InteriorSide}

/-- The invariant curve is an embedded sphere. -/
theorem injective_line : Injective e.line := by
  have h (u : ℂ) : e.line u ≠ e.line ∞ := fun hu => by
    rcases e.line_mem_range_fixedPoint_iff.1 ⟨e.target.1, hu.symm⟩ with h | h
    · rw [h, line_zero, line_infty] at hu
      exact e.source_ne_target (injective_fixedPoint hu)
    · exact OnePoint.coe_ne_infty u h
  intro z w hzw
  induction z using OnePoint.rec with
  | infty =>
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd hzw.symm (h w)
  | coe z =>
    induction w using OnePoint.rec with
    | infty => exact absurd hzw (h z)
    | coe w =>
      exact congrArg _ (Pi.single_injective (M := fun _ => ℂ) _
        ((isOpenEmbedding_chartMap e.source.1).injective hzw))

/-- The side with its triangles exchanged has the same invariant curve, run through in the other
direction. -/
theorem line_swap (z : OnePoint ℂ) : e.swap.line (sphereInv z) = e.line z := by
  induction z using OnePoint.rec with
  | infty =>
    rw [sphereInv_infty, line_zero, line_infty]
    rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [sphereInv_zero, line_zero, line_infty]
      rfl
    · rw [sphereInv_coe_of_ne hz]
      exact (e.chartMap_single hz).symm

variable {e}

/-- Two sides between the same triangles are equal if their curves have a common point that is no
fixed point. -/
theorem eq_of_line_eq (h₁ : e.source.1 = e'.source.1) (h₂ : e.target.1 = e'.target.1)
    {z z' : OnePoint ℂ} (h : e.line z = e'.line z') (hz : e.line z ∉ range X.fixedPoint) :
    e = e' := by
  have key {e e' : X.InteriorSide} (h₁ : e.source.1 = e'.source.1) {z z' : OnePoint ℂ}
      (h : e.line z = e'.line z') (hz : e.line z ∉ range X.fixedPoint) : e.source = e'.source := by
    have hz' := h ▸ hz
    rw [line_mem_range_fixedPoint_iff, not_or] at hz hz'
    obtain ⟨u, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz.2
    obtain ⟨u', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz'.2
    have h₃ : X.chartMap e.source.1 (Pi.single (e.source.2 + 2) u) =
        X.chartMap e.source.1 (Pi.single (e'.source.2 + 2) u') := h.trans (by rw [h₁]; rfl)
    refine Prod.ext h₁ (add_right_cancel (b := (2 : Fin 3)) (by_contra fun hne => hz.1 ?_))
    have h₄ := congrFun ((isOpenEmbedding_chartMap e.source.1).injective h₃) (e.source.2 + 2)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h₄
    rw [h₄]
  refine Subtype.ext (Prod.ext (key h₁ h hz) (key (e := e.swap) (e' := e'.swap) h₂
    (z := sphereInv z) (z' := sphereInv z') ?_ ?_))
  · rw [line_swap, line_swap, h]
  · rwa [line_swap]

end GromovWitten.ToricTriangulation.InteriorSide
